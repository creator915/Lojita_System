import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Seven.Types
import Seven.Match
import Seven.Cli
import Seven.Fs
import Seven.UpdatePolicy
import Seven.ArcBase
import Seven.Console
import Seven.Display
import Seven.Digests
import Seven.ExtractFs
namespace Seven.Update
open LojitaCtx.Posix Seven.Types Seven.Match Seven.Cli Seven.Fs Seven.ArcBase Seven.Console

def sizeVolumes (xs : List Nat) (size : Nat) : List (Nat × Nat) := Id.run do
  let last := max 1 (xs.getLast?.getD (max 1 size))
  let mut left := size
  let mut pos := 0
  let mut out := []
  for i in [:xs.length+(size/last)+1] do
    if left == 0 then break
    let n := min left (xs[i]?.getD last)
    out := (pos,n)::out
    left := left-n
    pos := pos+n
  return out.reverse

def dup? (xs : List Entry) : Option String := Id.run do
  let mut seen := none
  for e in sortNames xs do
    if seen == some e.name then return seen
    seen := some e.name
  return none

def methodOK (sw fmt : String) : Bool :=
  let s := sw.toLower
  if !s.startsWith "-m" then true else
  let p := (s.drop 2).toString
  let k := (p.splitOn "=").head!
  if p.startsWith "x" then (p.drop 1).isEmpty || ((p.drop 1).toString.replace "=" "").toNat?.isSome
  else if fmt == "hash" then ["m","mt","v","z","flags"].contains k
  else if fmt == "tar" then ["m","mt","tm","mtm","tc","ta","cp","cu","cl","gnu","pax","posix"].contains k || (p.startsWith "mt" && (p.drop 2).toString.toNat?.isSome)
  else ["0","1","2","3","m","mt","memuse","s","qs","hc","he","tc","tm","ta","tr","tf","tp","cu","cl","cp","em","d","fb","pass","mf","a","lc","lp","pb","eos","mtf","mem","rs","f","hc4","crc","dict","name","em","hcf","mtc","mtm","mta","o","b","c"].contains k || ["mt","s","d","fb","pass","b","0","1"].any (fun x => p.startsWith x && ((p.drop x.length).toString.toNat?).isSome)

def readEntry (fmt : String) (e : Entry) (si : Bool) := si || (match fmt with
  | "7z" => e.size > 0 && !e.isDir
  | "zip" => !e.isDir
  | _ => true)

def removable (es : List Entry) := (es.filter (!·.isDir)) ++ (es.filter (·.isDir)).reverse

def cleanInputs (es : List Entry) (dest : String) (o : Options) : M Unit := do
  let fd := defaultFd o
  if bb o > 0 then printTo fd "\n: Removing files after including to archive\n"
  for e in removable es do
    let p := (e.props.lookup "Disk Path").getD ""
    if p == "" || p == dest || (components p).contains ".." then continue
    let some d ← Seven.ExtractFs.openDir (parent p) false | continue
    let leaf := b (fileName p)
    let a ← FreeSys.call (PolyOp.getAttr (.stat (.atPath (some d) leaf false))).toSys hFs
    if let .ok st := a then
      let idOk := (e.props.lookup "_ino") == some (toString st.ino) && (e.props.lookup "_dev") == some (toString st.dev)
      if idOk && ((st.kind == .directory && e.isDir) || (st.kind == .regular && st.size == e.data.length && st.mtimeNs == e.mtimeNs) || (st.kind == .symlink && e.mode/4096==10 && st.mtimeNs==e.mtimeNs)) then
        if bb o > 0 then printTo fd ("Removing " ++ p ++ "\n")
        let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink (some d) leaf e.isDir))).toSys hFs
    close d
  printTo fd "\n"

def run (c : Codecs) (o : Options) : M UInt32 := do
  let mut o := o
  let fd := defaultFd o
  let pf ← Seven.Display.progFd o
  let mut fmt := format o
  let path := arcName o
  let so := o.has "-so"
  let vol := o.switches.filterMap fun s => if s.toLower.startsWith "-v" then volSize? (s.drop 2).toString else none
  if !["zip","7z","tar","gzip","xz","bzip2","hash"].contains fmt then return ← fatal o 2 (sysError notImpl)
  if o.arc == "" && (forced o).isEmpty then return ← fatal o 2 (genError "type of archive is not specified")
  if let some sfx := o.val? "-sfx" then
    printTo fd ("\nError:\ncannot find specified SFX module\n" ++ (if sfx == "" then "7zCon.sfx" else sfx) ++ "\n" ++ errnoText 2 ++ "\n")
    return ← fatal o 2 (sysError (errnoText 2))
  if so && !vol.isEmpty then return ← fatal o 2 (sysError "E_FAIL : Unspecified error")
  let stm := (o.val? "-si").isSome
  let fs := !so && vol.isEmpty && (← stat path).isSome
  let mut orig : Archive := {}
  let mut original : Bytes := []
  if fs then
    printTo fd ("Open archive: " ++ path ++ "\n")
    let .ok bs ← file path | return ← fatal o 2 (sysError (errnoText 1))
    let mut got := c.unpack path bs o
    if let .error msg := got then
      if msg == "Password is required for encrypted archive" && (o.val? "-p").isNone then
        let some o1 ← askPassword o | return ← fatal o 255 "\n\nBreak signaled\n"
        o := o1
        got := c.unpack path bs o1
    match got with
    | .error m =>
      printTo (errFd o) ("ERROR: " ++ path ++ "\n" ++ openErrorText path m o)
      return ← fatal o 2 (sysError (errnoText 1))
    | .ok ar =>
      orig := ar
      if ar.props.lookup "_headerEncrypted" == some "+" && (o.val? "-mhe").isNone then o := {o with switches:=o.switches ++ ["-mhe=on"]}
      fmt := ar.format.toLower
      original := bs
      if trailing ar then printTo fd ("\nWARNINGS:\n" ++ tailWarning ++ "\n\n")
      printTo fd (desc ar path ++ "\n")
      if trailing ar then
        printTo fd "\nError:\nThere is some data block after the end of the archive\n"
        return ← fatal o 2 (sysError notImpl)
  else if o.cmd == "rn" then return ← fatal o 2 (genError "can't find archive")
  let rr := Seven.UpdatePolicy.parseOutputs {o with arc:=path}
  let .ok outputs := rr | return ← fatal o 7 (cmdError "incorrect update switch command")
  if outputs.isEmpty then printTo fd "Everything is Ok\n"; return 0
  let paths := outputs.map fun x => if x.primary then path else arcName {o with arc:=x.path, switches:=o.switches ++ ["-t" ++ fmt]}
  if paths.eraseDups.length != paths.length then return ← fatal o 2 (sysError invalidArg)
  let mustScan := ["a","u"].contains o.cmd || (o.cmd == "rn" && o.names.isEmpty) || (o.cmd == "d" && outputs.any fun out =>
    match Seven.UpdatePolicy.parseMask .delete out.actionSpec with
    | .ok m => (m .r).val != .omit || [.x,.y,.z,.w].any (fun k => (m k).val != (m .q).val)
    | _ => false)
  let mut loc : Scan := {}
  if mustScan then
    if !stm then printTo fd "Scanning the drive:\n"
    if !stm then Seven.Display.pulse pf "  0M Scan "
    loc ← Seven.Digests.input o
    printTo (errFd o) (warningText loc)
    if !stm then printTo fd (tally loc.es ++ "\n\n")
  if !vol.isEmpty && (← stat path).isSome then
    printTo fd ("\nError:\nThe file already exists\n" ++ path ++ "\n" ++ errnoText 17 ++ "\n")
    return ← fatal o 2 (sysError (errnoText 17))
  for (out,dest) in outputs.zip paths do
    if !out.primary && (← stat dest false).isSome then
      printTo fd ("\nError:\nThe file already exists\n" ++ dest ++ "\n" ++ errnoText 17 ++ "\n")
      return ← fatal o 2 (sysError (errnoText 17))
  let mut incl : List Entry := []
  for (out,dest) in outputs.zip paths do
    let update := fs && out.primary
    let label := if so then "stdout" else dest
    printTo fd ((if update then "Updating archive: " else "Creating archive: ") ++ label ++ "\n\n")
    if !o.switches.all (methodOK · fmt) then return ← fatal o 2 (sysError invalidArg)
    if let some n := dup? loc.es then return ← fatal o 2 (genError ("Duplicate filename on disk:\n" ++ n ++ "\n" ++ n))
    let rcmd := o.cmd == "rn"
    let old := orig.entries
    let planned := if rcmd then .ok ({keep:=old} : Seven.UpdatePolicy.Plan) else Seven.UpdatePolicy.planWithAnti o fmt old loc.es out.actionSpec
    let .ok plan := planned | return ← fatal o 2 (sysError (match planned with | .error m => if m.startsWith "anti-items" then notImpl else m | _ => invalidArg))
    let add := sortNames plan.add
    let (antis,regular) := add.partition (fun e => e.props.lookup "Anti" == some "+")
    let mut keep := plan.keep
    let removed := plan.removed
    if update && !removed.isEmpty then printTo fd ("\nDelete data from archive: " ++ tally removed ++ "\n")
    if !keep.isEmpty then printTo fd ("Keep old data in archive: " ++ tally keep ++ "\n")
    printTo fd ("Add new data to archive: " ++ (if stm then "1 file" else tally regular) ++ "\n")
    if !antis.isEmpty then
      let d := dirs antis
      let n := antis.length-d
      printTo fd (String.intercalate ", " ((if d>0 then [plural d "anti-folder" "anti-folders"] else []) ++ (if n>0 then [plural n "anti-file" "anti-files"] else [])) ++ "\n")
    printTo fd "\n"
    let reads := regular.filter (fun e => readEntry fmt e stm)
    o := {o with arc:=dest}
    if o.has "-p" && ["7z","zip"].contains fmt then
      let some o1 ← askPassword o | return ← fatal o 255 "\n\nBreak signaled\n"
      o := o1
    if so && fmt == "7z" then return ← fatal o 2 (sysError notImpl)
    let same := fs && add.isEmpty && removed.isEmpty && (!rcmd || keep.all fun e => renamePath e.name o.names == e.name)
    if !same && keep.any (fun e => e.error != "" && e.props.lookup "Encrypted" == some "+") then
      if (o.val? "-p").isNone then
        let some o1 ← askPassword o | return ← fatal o 255 "\n\nBreak signaled\n"
        o := o1
      let .ok refreshed := c.unpack path original o | return ← fatal o 2 (sysError "Wrong password")
      keep := keep.map (fun e => (refreshed.entries.find? (fun n => n.name == e.name)).getD e)
    if !same then
      if let some e := keep.find? (fun e => !e.error.isEmpty) then return ← fatal o 2 (genError (e.error ++ " : " ++ e.name))
    let allFiles := sortNames ((if rcmd then keep.map fun e => {e with name:=renamePath e.name o.names} else keep) ++ add)
    Seven.Display.pulse pf "  0%"
    if bb o > 0 then
      let mut idx := 0
      for e in sortNames (reads ++ (if bb o >= 3 then keep else [])) do
        let prefixText := if old.any (fun f => f.name == e.name) then (if add.any (fun n => n.name == e.name) then "U " else "= ") else "+ "
        printTo fd (prefixText ++ (if e.name == "" then "[Content]" else e.name) ++ (if e.isDir then "/" else "") ++ "\n")
        if pf == fd then Seven.Display.pulse pf ("  0%" ++ (if idx>0 then " " ++ toString idx else ""))
        idx := idx+1
    let random ← if (o.val? "-p").isSome then entropy (32*(allFiles.length+2)) else pure (.ok [])
    let .ok random := random | return ← fatal o 2 (sysError "Entropy unavailable")
    let bs := if same then .ok original else c.pack fmt allFiles o random
    let .ok bs := bs | return ← fatal o 2 (sysError (match bs with | .error s => s | _ => invalidArg))
    let bs := if same then bs else original.take (((orig.props.lookup "Offset").bind String.toNat?).getD 0) ++ bs
    let splits := if vol.isEmpty then [] else sizeVolumes vol bs.length
    if so then
      if !(← output 1 bs) then return 2
    else if vol.isEmpty then
      if !(← save dest bs) then return ← fatal o 2 (sysError (errnoText 13))
      if o.has "-stl" && !allFiles.isEmpty then touch dest (allFiles.foldl (fun n e => max n e.mtimeNs) 0)
    else
      let mut i := 1
      let arr := bs.toArray
      for (p,n) in splits do
        let f := volumeName dest i
        if (← stat f).isSome then return ← fatal o 2 (sysError (errnoText 17))
        if !(← save f (arr.extract p (p+n)).toList) then return ← fatal o 2 (sysError (errnoText 13))
        i := i+1
    printTo fd ("\nFiles read from disk: " ++ toString reads.length ++ "\nArchive size: " ++ humanSize bs.length ++ "\n")
    if !vol.isEmpty then printTo fd ("Volumes: " ++ toString splits.length ++ "\n")
    incl := incl ++ regular
  if o.has "-sdel" && !stm && loc.warn.isEmpty && !so then
    let excluded := (path::paths).map normalize
    let xs := incl.foldr (fun a rest => if rest.any (fun b => b.name == a.name) then rest else a :: rest) ([] : List Entry)
    cleanInputs (xs.filter (fun e => !excluded.contains (normalize ((e.props.lookup "Disk Path").getD "")))) path o
  printTo (if fd == 0 && !loc.warn.isEmpty then errFd o else fd) (summary loc)
  return if loc.warn.isEmpty then 0 else 1

end Seven.Update
