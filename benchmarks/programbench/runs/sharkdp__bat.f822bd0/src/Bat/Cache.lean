import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Bat.Types
import Bat.Catalog
import Bat.Cli
namespace Bat.Cache
open LojitaCtx.Posix LojitaCtx.Io Bat.Types Bat.Cli Bat.Catalog

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

structure Request where
  source : String
  target : String
  clear : Bool := false
  blank : Bool := false

def join (dir path : String) :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ path else dir ++ "/" ++ path

def parseArgs (xs : List String) (source target : String) : Result Request := do
  if xs.isEmpty then throw { code := 2, err := cacheShort }
  let hint := "\n\nFor more information, try '--help'."
  let mut opts : Options := []
  let mut pending := ""
  for x in xs do
    if pending != "" && !x.startsWith "-" then
      opts := opts ++ [(pending,x)]
      pending := ""
    else
      let p := x.splitOn "="
      let k := match p.headD "" with
        | "-b" => "--build"
        | "-c" => "--clear"
        | s => s
      if k == "--help" then throw {out := cacheHelp}
      if k == "-h" then throw {out := cacheShort}
      if k == "--source" || k == "--target" then
        if p.length > 1 then opts := opts ++ [(k,String.intercalate "=" (p.drop 1))]
        else pending := k
      else if k == "-bc" || k == "-cb" then opts := opts ++ [("--build",""),("--clear","")]
      else if ["--build","--clear","--blank","--acknowledgements"].contains k then opts := opts ++ [(k,"")]
      else throw (bad ("unexpected argument '" ++ k ++ "' found\n\nUsage: executable cache [OPTIONS]" ++ hint))
  if pending != "" then throw (bad ("a value is required for '" ++ pending ++ " <dir>' but none was supplied" ++ hint))
  let build := has opts "--build"
  let clear := has opts "--clear"
  if build && clear then
    let first := (opts.filter (fun p => ["--build","--clear"].contains p.1)).head?.map Prod.fst
    let (x,y) := if first == some "--clear" then ("--clear","--build") else ("--build","--clear")
    throw (bad ("the argument '" ++ x ++ "' cannot be used with '" ++ y ++ "'\n\nUsage: executable cache " ++ x ++ hint))
  if !build && !clear then
    let extra := String.join (opts.map (fun (k,_) => " " ++ k ++ if k == "--source" || k == "--target" then " <dir>" else ""))
    throw (bad ("the following required arguments were not provided:\n  --build\n\nUsage: executable cache --build" ++ extra ++ hint))
  return {source := getOpt opts "--source" source, target := getOpt opts "--target" target, clear, blank := has opts "--blank"}

def clearFiles (r : Request) : FreeSys CoreCaps Reply := do
  let mut out := ""
  for (label,name) in [("theme set cache","themes.bin"),("syntax set cache","syntaxes.bin"),("metadata file","metadata.yaml")] do
    let path := bytes (join r.target name)
    let result ← FreeSys.call (PolyOp.mutate (.graph (.unlink none path false))).toSys hFs
    out := out ++ "Clearing " ++ label ++ " ... " ++ match result with
      | .ok _ => "okay\n"
      | .err .ENOENT => "skipped (not present)\n"
      | _ => "failed\n"
  return {out}

def infoText (time : Nat) :=
  "bat_version: 0.26.1\ncreation_time:\n  secs_since_epoch: " ++ toString (time/1000000000) ++
  "\n  nanos_since_epoch: " ++ toString (time%1000000000) ++ "\n"

def listAssets (dir ext : String) :=
  (FsLib.readDir hIo hFs (bytes dir)).map fun r =>
    match r with
    | .ok entries => (entries.map (fun (e : DirEntry) => str e.name)).filter (fun (name : String) => name.endsWith ext)
    | _ => []

-- Theme and grammar descriptors are small regular files. Never follow a
-- stream as a side effect of checking for optional cache entries.
def descriptor (path : String) : FreeSys CoreCaps (Option String) := do
  let p := bytes path
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs
    | return none
  if st.kind != .regular then return none
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none p {cloexec := true} 0)).toSys hFs
    | return none
  let data ← FreeSys.call (PolyOp.observe (.stream fd (min st.size 2097152) none)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  match data with
  | .ok ba => return some ((String.fromUTF8? ba).getD "")
  | _ => return none

def cacheTag := "BAT/0.26.1\n"

def load (dir : String) : FreeSys CoreCaps (Result Options) := do
  let mut os := []
  for (file,key) in [("themes.bin","theme-data"),("syntaxes.bin","syntax-data")] do
    if let some data ← descriptor (join dir file) then
      if !data.startsWith cacheTag then
        return .error (batError ("The binary caches for the user-customized syntaxes and themes in '" ++ dir ++ "' are not compatible with this version of bat (0.26.1). To solve this, either rebuild the cache (bat cache --build) or remove the custom syntaxes/themes (bat cache --clear).\nFor more information, see:\n\n  https://github.com/sharkdp/bat#adding-new-syntaxes--language-definitions"))
      os := (key,(data.drop cacheTag.length).toString) :: os
  if let some m ← descriptor (join dir "metadata.yaml") then
    if !m.contains "bat_version:" then
      return .error (batError ("Error while parsing metadata.yaml file: invalid type: string \"" ++ m.trimAscii.toString ++ "\", expected struct AssetsMetadata"))
  return .ok os

def yamlValue (rows : List String) (key fallback : String) :=
  match rows.find? (fun row => row.startsWith (key ++ ":")) with
  | some s => ((s.drop (key.length+1)).toString.trimAscii.toString.replace "\"" "").replace "'" ""
  | none => fallback

def syntaxLabel (file src : String) : Except String String := do
  if src.isEmpty then throw "The file must contain at least one YAML document"
  if !src.contains ':' then throw "Type mismatch"
  if !src.contains "contexts:" then throw "Missing mandatory key in YAML file: contexts"
  if !src.contains "scope:" then throw "Missing mandatory key in YAML file: scope"
  let rows := src.splitOn "\n"
  let name := yamlValue rows "name" (file.dropEnd 15).toString
  let exts := yamlValue rows "file_extensions" ""
  let exts := if exts.isEmpty then
    let items := ((rows.dropWhile (!·.startsWith "file_extensions:")).drop 1).takeWhile (fun l => l.trimAscii.toString.startsWith "- ")
    String.intercalate "," (items.map (fun l => (l.trimAscii.toString.drop 2).toString))
    else (((exts.replace "[" "").replace "]" "").replace " " "")
  return name ++ ":" ++ exts ++ "\n"

structure Records where
  themes : String := ""
  syntaxes : String := ""
  log : String := ""
  error : String := ""

def collect (r : Request) (ts ss : List String) : FreeSys CoreCaps Records := do
  let td := join r.source "themes"
  let sd := join r.source "syntaxes"
  let mut log := ""
  let mut tn := ""
  let mut sn := ""
  if ts.isEmpty then log := "No themes were found in '" ++ td ++ "', using the default set\n"
  for file in ts do
    let data := (← descriptor (join td file)).getD ""
    if !(data.contains "<plist" && data.contains "settings") then
      let reason := if data.contains "<plist" then "Invalid syntax theme" else "Invalid syntax theme settings"
      log := "Failed to load one or more themes from '" ++ td ++ "' (reason: '" ++ reason ++ "')\n"
      break
    tn := tn ++ (file.dropEnd 8).toString ++ "\n"
  if ss.isEmpty then log := log ++ "No syntaxes were found in '" ++ sd ++ "', using the default set.\n"
  for file in ss do
    let data := (← descriptor (join sd file)).getD ""
    match syntaxLabel file data with
    | .error e => return {log,error := join sd file ++ ": " ++ e}
    | .ok entry => sn := sn ++ entry
  return {log,themes := tn,syntaxes := sn}

-- Store the local registries in a versioned format, independent of the
-- serialization used by the upstream Rust highlighter.
def writeAssets (r : Request) (records : Records) :=
  let ts := (if r.blank then "" else themes) ++ records.themes
  let ls := (if r.blank then "Plain Text:txt\n" else languages) ++ records.syntaxes
  let log := records.log
  let tag := cacheTag
  let tf := join r.target "themes.bin"
  let sf := join r.target "syntaxes.bin"
  (FsLib.mkdirP hFs (bytes r.target)).bind fun _ =>
    (FsLib.writeFileTrunc hIo hFs (bytes tf) (bytes (tag ++ ts))).bind fun tr =>
    (FsLib.writeFileTrunc hIo hFs (bytes sf) (bytes (tag ++ ls))).bind fun sr =>
    (PosixMachine.ofFree (FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock)).bind fun clock =>
    let t := match clock with | .ok n => n | _ => 0
    (FsLib.writeFileTrunc hIo hFs (bytes (join r.target "metadata.yaml")) (bytes (infoText t))).map fun mr =>
      let msg := log ++ "Writing theme set to " ++ tf ++ " ... "
      match tr,sr,mr with
      | .ok _,.ok _,.ok _ =>
        {out := msg ++ "okay\nWriting syntax set to " ++ sf ++ " ... okay\nWriting metadata to folder " ++ r.target ++ " ... okay\n" : Reply}
      | _,_,_ => {batError ("Could not write cache to " ++ r.target) with out := msg ++ "failed\n"}

def build (r : Request) :=
  (listAssets (join r.source "themes") ".tmTheme").bind fun ts =>
    (listAssets (join r.source "syntaxes") ".sublime-syntax").bind fun ss =>
      (PosixMachine.ofFree (collect r ts ss)).bind fun recs =>
        if recs.error.isEmpty then writeAssets r recs
        else
          let m := writeAssets r recs
          {m with step := fun _ => pure (.inr {batError recs.error with out := recs.log})}

abbrev stateType {S A : Type} (_m : PosixMachine CoreCaps S A) := S
abbrev Progress := stateType (build { source := "", target := "" })

end Bat.Cache
