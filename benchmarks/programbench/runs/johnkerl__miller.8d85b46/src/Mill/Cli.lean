import Mill.Types
import Mill.Manual
import Mill.Help
import Mill.Color
namespace Mill.Cli
open Mill.Types

structure Plan where
  input : Cmd := {}
  output : Cmd := {}
  cmds : List Cmd := []
  files : List String := []
  deriving Inhabited

def fmtLetters : Opts :=
  [("c","csv"),("t","tsv"),("j","json"),("l","jsonl"),("d","dkvp"),("n","nidx"),("p","pprint"),("x","xtab"),("m","markdown"),("y","yaml")]
def formats := ["csv","csvlite","tsv","tsvlite","pprint","xtab","nidx","dkvp","json","jsonl","asv","usv","yaml","markdown","dcf"]
def normFmt (s : String) := match s with
  | "md" => "markdown"
  | "asvlite" => "asv"
  | "usvlite" => "usv"
  | _ => s
def sepAlias (s : String) : String :=
  match s with
  | "ascii_esc" => "\x1b"
  | "ascii_etx" => "\x03"
  | "ascii_fs" => "\x1c"
  | "ascii_gs" => "\x1d"
  | "ascii_null" => "\x00"
  | "ascii_rs" => "\x1e"
  | "ascii_soh" => "\x01"
  | "ascii_stx" => "\x02"
  | "ascii_us" => "\x1f"
  | "asv_fs" => "\x1f"
  | "asv_rs" => "\x1e"
  | "colon" => ":"
  | "comma" => ","
  | "cr" => "\r"
  | "crcr" => "\r\r"
  | "crlf" => "\r\n"
  | "crlfcrlf" => "\r\n\r\n"
  | "equals" => "="
  | "lf" => "\n"
  | "lflf" => "\n\n"
  | "newline" => "\n"
  | "pipe" => "|"
  | "semicolon" => ";"
  | "slash" => "/"
  | "space" => " "
  | "tab" => "\t"
  | "usv_fs" => "␟"
  | "usv_rs" => "␞"
  | _ => s.replace "\\t" "\t" |>.replace "\\n" "\n" |>.replace "\\r" "\r" |>.replace "\\s" " "
def formatOpt (k : String) : Opts := Id.run do
  if ["-j","-c","-t"].contains k then return [("--io",(fmtLetters.lookup (k.drop 1).toString).getD "")]
  if !k.startsWith "--" then return []
  let a := (k.drop 2).toString
  if let [i,o] := a.splitOn "2" then
    if let some f := fmtLetters.lookup i then
      if let some g := fmtLetters.lookup o then return [("-i",f),("-o",g)]
  if formats.contains (normFmt a) then return [("--io",normFmt a)]
  let v := normFmt (a.drop 1).toString
  if formats.contains v && (a.startsWith "i" || a.startsWith "o") then return [("-" ++ (a.take 1).toString,v)]
  return []
def globalValues := ("--pass-comments-with --skip-comments-with --prepipe --prepipex --gen-field-name --gen-start --gen-stop --gen-step --io -i -o --flatsep --jflatsep --files --from --load --nr-progress-mod --ofmt --ofmte --ofmtf --ofmtg --records-per-batch --s-no-comment-strip --seed --tz -s --fail-color --help-color --key-color --pass-color --value-color --cpuprofile --traceprofile --fs --ifs --ifs-regex --ips --ips-regex --irs --ofs --ops --ors --ps --rs").splitOn " "
def canonical (k v : String) : Opts :=
  let fs := formatOpt k
  if !fs.isEmpty then fs else
  match k with
  | "-N" => [("--implicit-csv-header",""),("--headerless-csv-output","")]
  | "-p" => [("--io","nidx"),("--ifs"," "),("--ofs"," "),("--repifs","")]
  | "-T" => [("--io","nidx"),("--ifs","\t"),("--ofs","\t")]
  | "--hi" | "--implicit-tsv-header" | "--headerless-csv-input" => [("--implicit-csv-header","")]
  | "--ho" | "--headerless-tsv-output" => [("--headerless-csv-output","")]
  | "--ragged" | "--allow-ragged-tsv-input" => [("--allow-ragged-csv-input","")]
  | "--barred-output" => [("--barred","")]
  | "--jflatsep" => [("--flatsep",v)]
  | "--jl" => [("--jlistwrap","")]
  | "-A" => [("--infer-int-as-float","")]
  | "-S" => [("--infer-none","")]
  | "-O" => [("--infer-octal","")]
  | "-C" => [("--always-color","")]
  | "-M" => [("--no-color","")]
  | "--fs" | "--rs" | "--ps" => [("--i" ++ (k.drop 2).toString,sepAlias v),("--o" ++ (k.drop 2).toString,sepAlias v)]
  | "--ifs" | "--ips" | "--irs" | "--ofs" | "--ops" | "--ors" => [(k,sepAlias v)]
  | "--ofmte" | "--ofmtf" | "--ofmtg" => [("--ofmt","%." ++ v ++ (k.takeEnd 1).toString)]
  | _ => [(k,v)]

def resolve (opts : Opts) (isInput : Bool) (d := "dkvp") : Cmd :=
  let key := if isInput then "-i" else "-o"
  let name := opts.foldl (fun a (k,v) => if k == key || k == "--io" then normFmt v else a) d
  {name,opts}
def fail (err : String) : Result := {err,code := 1}
def errV (v msg : String) := failMsg ("mlr " ++ v ++ ": " ++ msg)
def status (s : String) : Result := {out := s}
def isGlobal (k : String) : Bool := (Mill.Manual.flags.lookup k).isSome || !(formatOpt k).isEmpty
def expandArg (s : String) : List String :=
  if s.startsWith "--" && s.contains "=" then
    let ps := s.splitOn "="
    [ps.headD s,String.intercalate "=" (ps.drop 1)]
  else if s.startsWith "-" && !s.startsWith "--" && s.length > 2 && !["-nf","-nr","-cr","-tr","-rt"].contains s &&
      (s.drop 1).toString.toList.all Char.isAlpha then
    (s.drop 1).toString.toList.map fun c => "-" ++ String.singleton c
  else [s]
def globals (args : List String) : Except Result (Opts × List String) := do
  let mut rest := args
  let mut opts := []
  for _ in [:args.length] do
    let k::r := rest | break
    if k == "--" then rest := r; break
    if !k.startsWith "-" then break
    if k == "--list-color-codes" then throw (status Mill.Color.codes)
    if k == "--list-color-names" then throw (status Mill.Color.names)
    if let some page := Help.lookupPage k then throw (status page)
    if ["--mfrom","--mload"].contains k then
      let files := r.takeWhile (· != "--")
      if files.length == r.length then throw (failMsg (Help.quote k ++ " must be terminated by \"--\"."))
      let opt := if k == "--mfrom" then "--from" else "--load"
      opts := opts ++ files.map (opt,·)
      rest := r.drop (files.length+1)
      continue
    if !isGlobal k then throw (failMsg ("option " ++ Help.quote k ++ " not recognized.\nPlease run \"mlr --help\" for usage information."))
    let value := globalValues.contains k
    if value && r.isEmpty then throw (failMsg ("option " ++ Help.quote k ++ " missing argument(s).\nPlease run \"mlr --help\" for detailed usage information."))
    if value && k.endsWith "-color" && (Mill.Color.style (r.headD "")).isNone then
      throw (failMsg (k ++ " argument unrecognized; got " ++ Help.quote (r.headD "") ++ "."))
    if k == "--nr-progress-mod" && ((r.headD "").toNat?.getD 0 == 0) then
      throw (failMsg (k ++ " argument must be a positive integer; got " ++ Help.quote (r.headD "") ++ "."))
    opts := opts ++ canonical k (if value then r.headD "" else "")
    rest := if value then r.drop 1 else r
  return (opts,rest)

-- Flags with arguments, followed by switches.
def options (v : String) : String × String :=
  match v with
  | "bar" => ("-f --lo --hi -w -c -x -b","--auto")
  | "bootstrap" => ("-n","")
  | "case" => ("-f","-k -v -u -l -s -t")
  | "cat" => ("-g -N","-n --filename --filenum")
  | "clean-whitespace" => ("","-k -v --keys-only --values-only")
  | "count" => ("-g -o","-n")
  | "count-distinct" | "uniq" => ("-g -f -x -o","-n -u -c -a")
  | "count-similar" => ("-g -o","")
  | "cut" => ("-f","-o -r -x --complement")
  | "decimate" => ("-g -n","-b -e")
  | "fill-down" => ("-f","-a --all --only-if-absent")
  | "fill-empty" => ("-v","-S")
  | "filter" | "put" => ("-f -e -s","-x -q -S -F -w -W -p -d -D -E -v -X")
  | "flatten" | "unflatten" | "sparsify" => ("-f -s","")
  | "format-values" => ("-i -f -s","-n")
  | "fraction" => ("-f -g","-p -c")
  | "gap" | "head" | "tail" => ("-n -g","")
  | "grep" => ("","-i -v -a")
  | "gsub" | "ssub" | "sub" => ("-f -r","-a")
  | "having-fields" => ("--at-least --which-are --at-most --all-matching --any-matching --none-matching -a -b -n","")
  | "histogram" => ("-f --lo --hi --nbins -o","--auto")
  | "json-parse" => ("-f","-k")
  | "json-stringify" => ("-f","--jvstack --no-jvstack")
  | "join" => ("-f -j -l -r --lk --left-keep-field-names --lp --rp","--np --ul --ur -s -u --sorted-input")
  | "least-frequent" | "most-frequent" => ("-f -n -o","-b")
  | "merge-fields" => ("-a -f -r -c -o","-i -k")
  | "nest" => ("-f -r --nested-fs --nested-ps --evar --ivar","--explode --implode --across-records --across-fields --values --pairs")
  | "rename" => ("","-r -g")
  | "reorder" => ("-f -b -a","-e -r")
  | "repeat" => ("-n -f","")
  | "reshape" => ("-i -o -r -s","")
  | "sample" => ("-g -k","")
  | "sec2gmt" => ("","-1 -2 -3 -4 -5 -6 -7 -8 -9 --millis --micros --nanos")
  | "seqgen" => ("-f --start --stop --step","")
  | "sort" => ("-f -r -c -cr -n -nf -nr -t -tr -rt","-b")
  | "sort-within-records" => ("","-r")
  | "split" => ("-n -m -g --prefix --suffix --folder -j","-a -v -e")
  | "stats1" => ("-a -f -g --fr --fx --gr --gx --grfx","-i -s -F")
  | "stats2" => ("-a -f -g","-s -v --fit")
  | "step" => ("-a -f -g -d -o","-F")
  | "summary" => ("-a -x","--all --transpose")
  | "surv" => ("-d -s","")
  | "tee" => ("","-a -p")
  | "template" => ("-f -t --fill-with","")
  | "top" => ("-f -g -n -o","-a --min -F")
  | "unspace" => ("-f","-k -v")
  | "unsparsify" => ("-f --fill-with","")
  | _ => ("","")
def positional (c : Cmd) : Nat :=
  match c.name with
  | "filter" | "put" => if c.has "-e" || c.has "-f" then 0 else 1
  | "grep" | "group-by" | "label" | "rename" | "sec2gmtdate" | "sec2gmt" | "tee" => 1
  | "gsub" | "ssub" | "sub" => 2
  | _ => 0
def validate (c : Cmd) : Except Result Unit := do
  let v := c.name
  let miss := c.args.isEmpty
  let err := errV v
  let has := c.has
  let any := fun (s : String) => (s.splitOn " ").any has
  let patterns := if v == "grep" then c.args else if v == "cut" && has "-r" then c.list "-f"
    else if v == "rename" && any "-r -g" then ((csvList (c.args.headD "")).zipIdx.filter (fun e => e.2%2 == 0)).map Prod.fst
    else []
  for pat in patterns do
    let problem := if pat.contains "[" && !pat.contains "]" then "missing closing ]"
      else if pat.contains "(" && !pat.contains ")" then "missing closing )"
      else if ["*","+","?"].contains pat then "missing argument to repetition operator" else ""
    if problem != "" then
      let msg := "error parsing regexp: " ++ problem ++ ": `" ++ pat ++ "`"
      if v == "cut" then throw (fail ("mlr cut: cannot compile regex [" ++ pat ++ "]\n"))
      if v == "grep" then throw (err ("invalid regex " ++ Help.quote pat ++ ": " ++ msg))
      throw (failMsg msg)
  match v with
  | "cut" | "bar" | "fraction" | "reorder" | "least-frequent" | "most-frequent" | "top" | "histogram" =>
    if !has "-f" then throw (err "-f field names required")
    if v == "top" && has "-a" && (c.list "-f").length > 1 then throw (err "-a (full records) incompatible with multiple -f fields")
    if v == "histogram" && !has "--auto" && c.opt "--lo" == c.opt "--hi" then throw (err "lo and hi must differ, or use --auto")
  | "case" => if !any "-u -l -s -t" then throw (fail "mlr case: case option must be specified using one of -u, -l, -s, -t\n")
  | "count-distinct" | "uniq" =>
    if !any "-g -f -a -x" then throw (err "-g or -x field names required")
    if has "-a" && any "-g -f -x" then throw (err "-a (uniqify entire records) is incompatible with -g/-x")
  | "count-similar" => if !has "-g" then throw (err "-g field names required")
  | "fill-down" => if !any "-f --all" then throw (err "-f field names or --all required")
  | "filter" | "put" => if miss && !any "-f -e" then throw (err "expression or -f/-e is required")
  | "gap" => if !any "-g -n" then throw (fail (Help.verb v))
  | "grep" => if miss then throw (err "pattern required")
  | "group-by" => if miss then throw (err "group-by field names required")
  | "gsub" | "ssub" | "sub" => if !any "-a -r -f" || c.args.length < 2 then throw (fail (Help.verb v))
  | "having-fields" => if c.opts.isEmpty then throw (err "-a, -b, -n, or --any-matching/--all-matching/--none-matching is required")
  | "join" =>
    if !has "-f" then throw (err "need left file name")
    if !has "-j" then throw (err "need output field names")
  | "label" | "sec2gmt" | "sec2gmtdate" => if miss then throw (err "field names required")
  | "merge-fields" | "stats1" | "stats2" =>
    if !has "-a" then throw (err "-a option is required")
    if !any "-f --fr --fx --grfx -c -r" then throw (err "-f option is required")
    if v == "merge-fields" && !any "-o -c" then throw (err "-o output field basename required")
    if v == "stats2" then
      if (c.list "-f").length % 2 != 0 then throw (err "argument to -f must have even number of fields")
      for a in c.list "-a" do
        if !["corr","cov","covx","r2","linreg-ols","linreg-pca","logireg"].contains a then
          throw (fail ("mlr stats2: accumulator " ++ Help.quote a ++ " not found\n"))
    if v == "stats1" then
      for a in c.list "-a" do
        if !("median count null_count distinct_count mode antimode sum mean mad var stddev meaneb skewness kurtosis min max minlen maxlen".splitOn " ").contains a && !(a.startsWith "p" && (readFloat (a.drop 1).toString).any (fun x => x >= 0 && x <= 100)) then
          throw (fail ("mlr stats1: accumulator " ++ Help.quote a ++ " not found\n"))
  | "nest" => if !any "-f -r" then throw (fail (Help.verb v ++ "mlr: mlr nest: -f or -r is required\n"))
  | "rename" =>
    if miss then throw (err "old1,new1,old2,new2,... required")
    if (csvList (c.args.headD "")).length % 2 == 1 then throw (err "names string must have even length")
  | "repeat" => if !any "-f -n" then throw (err "-n or -f is required")
  | "reshape" => if !any "-i -r -s" then throw (err "-i or -r is required for wide-to-long")
  | "sample" => if !has "-k" then throw (err "sample count must be non-negative")
  | "sort" => if !c.opts.any (·.1 != "-b") then throw (err "-f sort fields required")
  | "summary" =>
    for a in c.list "-a" ++ c.list "-x" do
      if !("field_type count null_count distinct_count mode sum mean stddev var skewness minlen maxlen min p25 median p75 max iqr lof lif uif uof".splitOn " ").contains a then
        throw (err ("summarizer " ++ Help.quote a ++ " not found"))
  | "step" =>
    if has "-o" && has "-d" && (c.list "-o").length != (c.list "-d").length then
      throw (fail "mlr step: If -d and -o are provided, their values must have the same length\n")
    for x in c.list "-d" do
      if (readFloat x).isNone then throw (fail ("mlr step: could not parse " ++ Help.quote x ++ " as floating-point EWMA coefficient.\n"))
    if !has "-f" || !has "-a" then throw (fail "mlr step: -a and -f are both required arguments\n")
    for a in c.list "-a" do
      if !("counter delta ewma from-first ratio rprod rsum shift shift_lag shift_lead".splitOn " ").contains a && !a.startsWith "slwin" then throw (err ("stepper " ++ Help.quote a ++ " not found"))
  | "template" => if !any "-f -t" then throw (err "-f or -t is required")
  | "surv" => if !has "-d" then throw (fail "mlr surv: -d option is required\n")
  | _ => pure ()

def scan (v : String) (args : List String) : Except Result (Cmd × List String) := do
  if v == "help" then throw (Help.help args)
  if (Help.verb v).isEmpty then throw (failMsg ("verb " ++ Help.quote v ++ " not found. Please use \"mlr -l\" for a list."))
  let (vals,sws) := options v
  let mut rest := args
  let mut opts := []
  for _ in [:args.length] do
    let k::r := rest | break
    if !k.startsWith "-" then break
    if k == "--" then rest := r; break
    if k == "-h" || k == "--help" then throw (status (Help.verb v))
    let (k,r) := if k.startsWith "-n" && k.length > 2 && (k.drop 2).toString.toNat?.isSome then ("-n",(k.drop 2).toString :: r) else (k,r)
    let takes := (vals.splitOn " ").contains k
    let global := !takes && !(sws.splitOn " ").contains k
    if global && !((["join","tee","split"].contains v) && isGlobal k) then throw (errV v ("option " ++ Help.quote k ++ " not recognized"))
    let b := takes || (global && globalValues.contains k)
    if b && r.isEmpty then throw (errV v ("option " ++ Help.quote k ++ " missing argument(s)"))
    let mut x := if b then r.headD "" else ""
    if k == "-n" && ["head","tail"].contains v && x.startsWith "-n" then x := (x.drop 2).toString
    if takes && ((k == "-n" && !["sort","having-fields"].contains v) || k == "--nbins" || k == "-k" || k == "-m" || k == "-w") then
      let some n := readInt x | throw (errV v ("could not scan flag " ++ Help.quote x ++ " argument " ++ Help.quote x ++ " as int"))
      x := toString n.natAbs
    opts := opts ++ if global then canonical k x else [(k,x)]
    rest := if b then r.drop 1 else r
  let c : Cmd := {name := v,opts}
  let n := positional c
  let c := {c with args := rest.take n}
  validate c
  return (c,rest.drop n)

def parse (args : List String) : Except Result Plan := do
  let (opts,start) ← globals (args.flatMap expandArg)
  let after := if start.head? == some "then" then start.drop 1 else start
  if !start.isEmpty && after.isEmpty then throw (failMsg "'then' must have a verb after it.")
  if after.isEmpty then throw (fail ("mlr: no verb supplied.\n" ++ Help.usage))
  let input := resolve opts true
  let output := resolve opts false
  let mut cmds := []
  let mut rest := after
  for _ in [:after.length] do
    let v::r := rest | throw (failMsg "'then' must have a verb after it.")
    let (c,fs) ← scan v r
    cmds := c::cmds
    rest := fs
    if rest.head? != some "then" then break
    rest := rest.drop 1
  if !formats.contains input.name then throw (failMsg ("unrecognized input format " ++ Help.quote input.name))
  if !formats.contains output.name then throw (failMsg ("output file format " ++ Help.quote output.name ++ " not found"))
  if input.name == "csv" && (input.opt "--ifs" ",").length != 1 then throw (failMsg "for CSV, IFS can only be a single character")
  if output.name == "csv" && (output.opt "--ofs" ",").length != 1 then throw (failMsg "for CSV, OFS can only be a single character")
  if input.name == "tsv" && input.opt "--ifs" "\t" != "\t" then throw (failMsg "for TSV, IFS cannot be altered")
  if output.name == "tsv" && output.opt "--ofs" "\t" != "\t" then throw (failMsg "for TSV, OFS cannot be altered")
  if ["csv","tsv"].contains input.name && !["\n","\r\n"].contains (input.opt "--irs" "\n") then
    throw (failMsg ("for " ++ input.name.toUpper ++ ", IRS cannot be altered; LF vs CR/LF is autodetected"))
  if ["csv","tsv"].contains output.name && !["\n","\r\n"].contains (output.opt "--ors" "\n") then throw (failMsg "for CSV, ORS cannot be altered")
  let files := (opts.filterMap fun (k,v) => if k == "--from" then some v else none) ++ rest
  if input.has "-I" && files.isEmpty then throw (failMsg "-I option (in-place operation) requires input files.")
  return {input,output,cmds := cmds.reverse,files}

-- Split a Miller argument file into tokens; single quotes delimit a whole
-- expression, leaving the double quotes of DSL literals untouched.
def scriptArgs (s : String) (strip : Bool) : List String := Id.run do
  let mut args := #[]
  let mut q := none
  let mut token := ""
  let mut comment := false
  for ch in (s ++ "\n").toList do
    if comment then
      if ch == '\n' then comment := false
    else if let some delim := q then
      if ch == delim then q := none else token := token.push ch
    else if ch == '#' && strip then comment := true
    else if (ch == '\'' || ch == '"') && token.isEmpty then q := some ch
    else if ch.isWhitespace then
      if token != "" then args := args.push token
      token := ""
    else token := token.push ch
  return args.toList

end Mill.Cli
