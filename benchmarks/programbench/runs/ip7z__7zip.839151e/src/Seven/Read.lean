import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Seven.Types
import Seven.Match
import Seven.Cli
import Seven.Fs
import Seven.Console
import Seven.ArcBase
import Seven.ExtractFs
import Seven.ReadUI
import Seven.Digests
import Seven.Hash
import Seven.Display
namespace Seven.Read
open LojitaCtx.Posix Seven.Types Seven.Match Seven.Cli Seven.Fs Seven.Console Seven.ArcBase

def volumeParts (stem : String) (i budget : Nat) (acc : Array UInt8) : M (Bytes × Nat) := do
  match budget with
  | 0 => return (acc.toList,i-1)
  | k+1 =>
    let .ok bs ← file (volumeName stem i) | return (acc.toList,i-1)
    volumeParts stem (i+1) k (acc ++ bs.toArray)

structure Opened where
  ar : Archive
  header : String
  warning : String := ""
  packed : Nat := 0
  vols : Nat := 1

def openOne (c : Codecs) (e : Entry) (o : Options) : M (Except (String × String) Opened) := do
  let si := (o.val? "-si").isSome
  if si && !["gzip","xz","tar","bzip2","lzma","zstd"].contains (forced o) then return .error ("", notImpl)
  let name := e.name
  let mut nm := name
  let mut buf := e.data
  let mut volHead := ""
  let mut vols := 1
  if ext name == "001" && (forced o == "" || forced o == "split") then
    let stem := (name.dropEnd 4).toString
    let (whole,n) ← volumeParts stem 2 (2^22) buf.toArray
    let inner := fileName stem
    let ar : Archive := {format:="Split",size:=buf.length,props:=[("Volumes",toString n),("Total Physical Size",toString whole.length)],entries:=[{name:=inner,data:=whole,size:=whole.length}]}
    volHead := desc ar name
    if forced o == "split" || byExt (ext stem) == "" then return .ok {ar,header:=volHead,packed:=whole.length,vols:=n}
    volHead := volHead ++ "----\nPath = " ++ inner ++ "\nSize = " ++ toString whole.length ++ "\n"
    nm := inner
    buf := whole
    vols := n
  match c.unpack nm buf o with
  | .error msg => return .error (nm,msg)
  | .ok ar =>
    let t := chosenFmt o nm
    let warning := if forced o != "#" && t != "" && t != ar.format.toLower then "Cannot open the file as [" ++ t ++ "] archive" else ""
    let mut head := desc ar nm
    if si && ar.format == "tar" then head := "--\nPath = \nType = tar\nCode Page = UTF-8\nCharacteristics = ASCII\n"
    if si && ar.format == "xz" then head := "--\nPath = \nType = xz\n"
    if warning != "" then head := head.replace "\nType = " ("\nOpen WARNING: " ++ warning ++ "\nType = ")
    return .ok {ar, header:=volHead ++ head, warning,packed:=if si && ar.format == "tar" then ar.size-1024 else buf.length,vols}

def scanArgs (o : Options) : Options :=
  let ss := o.switches.filterMap fun s =>
    if s.toLower.startsWith "-ai" || s.toLower.startsWith "-ax" then some ("-" ++ (s.drop 2).toString)
    else if s.toLower.startsWith "-i" || s.toLower.startsWith "-x" then none else if s.toLower == "-r" || s.toLower == "-r0" then none else some s
  {o with switches:=ss,names:=if o.arc == "" then [] else [o.arc]}

structure Stats where
  totalAr : Nat := 0
  ok : Nat := 0
  badOpen : Nat := 0
  badAr : Nat := 0
  warnings : Nat := 0
  subErr : Nat := 0
  tailCount : Nat := 0
  vols : Nat := 0
  size : Nat := 0
  packed : Nat := 0
  tablePacked : Nat := 0
  dirCount : Nat := 0
  files : Nat := 0
  latest : Nat := 0
  hashEntries : List Entry := []
  deriving Inhabited

def processed (st : Stats) (es : List Entry) (list : Bool) (hashing : Bool) : Stats := Id.run do
  let mut st := st
  for e in es do
    let n := if list && e.props.lookup "Size" == some "" then 0 else e.size
    st := {st with size:=st.size+n, tablePacked:=st.tablePacked+e.packed.getD 0,
                   latest:=max st.latest e.mtimeNs, dirCount:=st.dirCount+(if e.isDir then 1 else 0),
                   files:=st.files+(if e.isDir then 0 else 1)}
  if hashing then st := {st with hashEntries:=st.hashEntries ++ es}
  return st

def isSolidPre (ar : Archive) (selected : List Entry) (e : Entry) : Bool :=
  if ar.props.lookup "Solid" != some "+" || e.method == "" then false else
  let block := e.props.lookup "Block"
  ((ar.entries.dropWhile (fun f => f.name != e.name)).drop 1).any fun other =>
    other.props.lookup "Block" == block && selected.any (fun x => x.name == other.name)

def run (c : Codecs) (o : Options) : M UInt32 := do
  let fd := defaultFd o
  let ef := errFd o
  let pf ← Seven.Display.progFd o
  let listing := o.cmd == "l"
  let lsfd := if listing then 1 else fd
  let bare := o.has "-ba"
  let si := (o.val? "-si").isSome
  let mut sources : List Entry := []
  if si then
    let buf ← stdin
    sources := [{name:="",data:=buf,size:=buf.length}]
  else
    if !bare then printTo fd scanArchive
    let a := scanArgs o
    if (wanted a).isEmpty then return ← fatal o 7 (cmdError "Cannot find archive")
    Seven.Display.pulse pf "  0M Scan"
    let loc ← scan a
    if let some (n,num) := loc.warn.head? then
      return ← fatal o 2 ("\nERROR: " ++ errnoText num ++ "\n" ++ n ++ "\n\n" ++ sysError (errnoText num))
    sources := sortNames ((loc.es.filter (!·.isDir)).map fun e => {e with name := (e.props.lookup "Disk Path").getD e.name})
    if sources.isEmpty then return ← fatal o 7 (cmdError "Cannot find archive")
    if !bare then printTo fd (tally loc.es ++ "\n")
  if !listing && (o.val? "-scrc").isSome && (Seven.Hash.selectMethods (Seven.Hash.switches o)).isNone then return ← fatal o 2 (sysError notImpl)
  let mut stats : Stats := {}
  let mut inputOpt := o
  for src in sources do
    let mut o := {inputOpt with arc:=src.name}
    if !listing || !bare then printTo lsfd ("\n" ++ (if listing then "Listing" else if o.cmd == "t" then "Testing" else "Extracting") ++ " archive: " ++ src.name ++ (if listing then "\n\n" else "\n"))
    stats := {stats with totalAr:=stats.totalAr+1}
    let mut opened ← openOne c src o
    if let .error (_,msg) := opened then
      if msg == "Password is required for encrypted archive" && (o.val? "-p").isNone then
        let some o1 ← askPassword o | do
          if !listing then printTo fd "\n"
          return ← fatal o 255 "\n\nBreak signaled\n"
        o := o1
        inputOpt := o1
        opened ← openOne c src o
    match opened with
    | .error (name,msg) =>
      stats := {stats with badOpen:=stats.badOpen+1}
      let stdFail := si && msg == notImpl
      let why := if stdFail then "Cannot open the file as archive\n\n" ++ notImpl ++ "\n" else openErrorText name msg o
      if listing then
        printTo ef ("\nERROR: " ++ src.name ++ " : " ++ (if stdFail then "opening : " ++ notImpl ++ "\n" else why ++ "\n"))
        if stdFail then printTo ef (sysError notImpl)
      else printTo ef ("ERROR: " ++ src.name ++ "\n" ++ why)
      continue
    | .ok op =>
      let ar := op.ar
      if op.warning != "" then
        stats := {stats with warnings:=stats.warnings+1}
        if !listing then printTo fd ("WARNING:\n" ++ src.name ++ "\n" ++ op.warning ++ "\nThe file is open as [" ++ ar.format ++ "] archive\n\n")
      if trailing ar then
        stats := {stats with warnings:=stats.warnings+(if op.warning.isEmpty then 1 else 0),tailCount:=stats.tailCount+1}
        if !listing then printTo fd ("\nWARNINGS:\n" ++ tailWarning ++ "\n\n")
      if !listing || !bare then printTo lsfd (op.header ++ "\n")
      let selected := ar.entries.filter fun e => selected o e.name
      if listing then
        printTo 1 (Seven.ReadUI.entriesText ar selected o)
        stats := processed stats selected true false
        stats := {stats with vols:=stats.vols+op.vols, packed:=stats.packed+op.packed}
        continue
      let mut chosen := selected
      if (o.val? "-p").isNone && selected.any (fun e => e.props.lookup "Encrypted" == some "+") then
        let some o1 ← askPassword o | do
          printTo fd "\n"
          return ← fatal o 255 "\n\nBreak signaled\n"
        inputOpt := o1
        match ← openOne c src o1 with
        | .ok res => chosen := res.ar.entries.filter fun e => Seven.Match.selected o1 e.name
        | .error (n,msg) =>
          printTo ef ("ERROR: " ++ src.name ++ "\n" ++ openErrorText n msg o1)
          stats := {stats with badOpen:=stats.badOpen+1}
          continue
      let mut countEntries := chosen
      let mut errors : List String := []
      if ar.format == "Hash" then
        if o.cmd != "t" then
          printTo ef ("ERROR: " ++ src.name ++ "\nCannot open the file as archive\n\n" ++ notImpl ++ "\n")
          stats := {stats with badOpen:=stats.badOpen+1}
          continue
        chosen ← Seven.Digests.manifestTest src.name chosen
        countEntries := chosen
      if !chosen.isEmpty then Seven.Display.pulse pf "  0%"
      if o.cmd == "t" then errors := chosen.filterMap fun e => if e.error == "" then none else some ("ERROR: " ++ e.error ++ " : " ++ e.name ++ "\n")
      else
        let res ← Seven.ExtractFs.extract chosen o
        if res.stopped then return ← fatal o 255 "\n\nBreak signaled\n"
        chosen := res.doneEntries
        countEntries := chosen
        errors := res.errors
      let mut prev := []
      let mut completed := 0
      let mut logged := 0
      for e in ar.entries do
        let verb := if chosen.any (fun x => x.name == e.name) then (if ar.format == "Hash" then "H " else if o.cmd == "t" then "T " else "- ") else
          (if isSolidPre ar selected e then ". " else "")
        if verb == ". " then prev := e::prev
        if (bb o > 0 || ar.format == "Hash") && verb != "" && (verb != ". " || bb o > 1) then
          printTo fd (verb ++ e.name ++ (if e.isDir then "/" else "") ++ "\n")
          if pf == fd then
            let pct := (100*completed)/(max 1 (totalSize selected))
            Seven.Display.pulse pf (Seven.Display.pad ' ' 3 (toString pct) ++ "%" ++ (if logged>0 then " " ++ toString logged else ""))
          logged := logged+1
          completed := completed+e.size
      countEntries := prev ++ countEntries
      stats := processed stats countEntries false ((o.val? "-scrc").isSome)
      stats := {stats with packed:=stats.packed+op.packed}
      if !errors.isEmpty then
        for m in errors do printTo ef m
        printTo fd ("\nSub items Errors: " ++ toString errors.length ++ "\n")
        stats := {stats with subErr:=stats.subErr+errors.length,badAr:=stats.badAr+1}
      else
        if selected.isEmpty then printTo fd "\nNo files to process\n"
        printTo fd "Everything is Ok\n"
        if op.warning.isEmpty && !trailing ar then stats := {stats with ok:=stats.ok+1}
  let st := stats
  if listing then
    if !bare then
      if st.totalAr > 1 && st.vols > 0 then
        if !o.has "-slt" then printTo 1 ("\n" ++ Seven.ReadUI.totalRow (if st.latest == 0 then "" else Seven.ExtractFs.dateStr st.latest) st.size st.tablePacked st.files st.dirCount)
        printTo 1 ("\nArchives: " ++ toString st.totalAr ++ "\nVolumes: " ++ toString st.vols ++ "\nTotal archives size: " ++ toString st.packed ++ "\n")
      if st.warnings > 0 then printTo 1 ("\nWarnings: " ++ toString st.warnings ++ "\n")
      if st.badOpen > 0 then printTo 1 ("\nErrors: " ++ toString st.badOpen ++ "\n")
  else
    printTo fd "\n"
    if st.totalAr > 1 then printTo fd ("Archives: " ++ toString st.totalAr ++ "\nOK archives: " ++ toString st.ok ++ "\n")
    if st.badOpen > 0 then printTo fd ("Can't open as archive: " ++ toString st.badOpen ++ "\n")
    if st.warnings > 0 then printTo fd ("Archives with Warnings: " ++ toString st.warnings ++ "\n")
    if st.tailCount > 0 then printTo fd ("\nWarnings: " ++ toString st.tailCount ++ "\n")
    if st.badAr > 0 then printTo fd ("Archives with Errors: " ++ toString st.badAr ++ "\n\nSub items Errors: " ++ toString st.subErr ++ "\n")
    else
      if st.dirCount > 0 then printTo fd ("Folders: " ++ toString st.dirCount ++ "\n")
      if st.dirCount > 0 || st.files != 1 then printTo fd ("Files: " ++ toString st.files ++ "\n")
      printTo fd ("Size:       " ++ toString st.size ++ "\nCompressed: " ++ toString st.packed ++ "\n")
      if (o.val? "-scrc").isSome then printTo fd (Seven.Digests.extractSums st.hashEntries o)
  return if st.badOpen+st.badAr>0 then 2 else 0

end Seven.Read
