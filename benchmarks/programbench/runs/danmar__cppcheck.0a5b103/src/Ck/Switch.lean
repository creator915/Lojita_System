import Ck.Base
import Ck.World
namespace Ck.Switch
open Ck.Base Ck.World

def validStd (v : String) : Bool :=
  let name := if v.startsWith "gnu" then "c" ++ skip v 3 else v
  ["c89","c90","c9x","c99","c1x","c11","c17","c18","c2x","c23","c2y",
   "c++98","c++03","c++0x","c++11","c++1y","c++14","c++1z","c++17","c++2a","c++20",
   "c++2b","c++23","c++2c","c++26","iso9899:1990","iso9899:199409","iso9899:199x","iso9899:1999",
   "iso9899:2011","iso9899:2017","iso9899:2018"].contains name

def severities : List String :=
  ["warning","performance","style","portability","information","unusedFunction","missingInclude"]

def enable (k v : String) : Run Unit := do
  for s in v.splitOn "," do
    if s.isEmpty then
      fail ("--" ++ k ++ (if v.isEmpty then "" else "--enable") ++ " parameter is empty")
    if !severities.contains s && s != "all" then
      fail ("--" ++ k ++ " parameter with the unknown name '" ++ s ++ "'")
    let group := if s == "all" then severities else if s == "style" && k == "enable" then severities.take 4 else [s]
    update fun o => {o with enabled :=
      if k == "enable" then (o.enabled ++ group).eraseDups else o.enabled.filter fun e => !group.contains e}

def number (k v : String) : Run Int := do
  let arg := if k.length == 1 then "-" ++ k else "--" ++ k ++ "="
  let msg := "argument to '" ++ arg ++ "' is not valid - "
  let w := v.trimAsciiStart.toString
  let trim := if w.startsWith "+" then skip w 1 else w
  if w.startsWith "+-" then fail (msg ++ "not an integer.")
  let some n := trim.toInt? | fail (msg ++ "not an integer.")
  if k == "j" then
    if n.natAbs > 18446744073709551615 then fail (msg ++ "out of range (stoull).")
    if w.startsWith "-" then fail (msg ++ "needs to be positive.")
    if n > 4294967295 then fail (msg ++ "out of range (limits).")
    if n == 0 then fail "argument for '-j' must be greater than 0."
    if n > 1024 then fail "argument for '-j' is allowed to be 1024 at max."
  else
    if n < -9223372036854775808 || n > 9223372036854775807 then fail (msg ++ "out of range (stoll).")
    if n < -2147483648 || n > 2147483647 then fail (msg ++ "out of range (limits).")
    if k == "max-configs" && n ≤ 0 then fail "argument to '--max-configs=' must be greater than 0."
    if k == "report-progress" && n < 0 then fail "argument to '--report-progress=' needs to be a positive integer."
    if k == "xml-version" && n != 2 && n != 3 then fail "'--xml-version' can only be 2 or 3."
    if k == "max-ctu-depth" && n > 10 then
      logText "cppcheck: --max-ctu-depth is being capped at 10. This limitation will be removed in a future Cppcheck version.\n"
      return 10
  return n

def switches : List String := [
  "debug","debug-lookup","debug-normal","debug-simplified","debug-template","debug-warnings",
  "debug-valueflow","debug-ast","debug-clang-output","dump","emit-duplicates","exception-handling",
  "check-config","check-library","clang","clang-tidy","force","fsigned-char","funsigned-char",
  "inconclusive","inline-suppr","no-cppcheck-build-dir","quiet","relative-paths","report-progress",
  "safety","verbose","xml"]

def withValue : List String := [
  "addon","addon-python","checkers-report","check-level","clang","clang-tidy","config-exclude",
  "config-excludes-file","cppcheck-build-dir","disable","enable","error-exitcode","exception-handling",
  "executor","exitcode-suppressions","file-filter","file-list","include","includes-file","language",
  "library","max-configs","max-ctu-depth","max-template-recursion","output-file","output-format",
  "platform","plist-output","project","project-configuration","relative-paths","report-progress",
  "report-type","rule","rule-file","showtime","std","suppress","suppressions-list","suppress-xml",
  "template","template-location","xml-version"]

def validate (k v : String) : Run Unit := do
  let o ← options
  if (k == "output-format" && (o.has "xml" || o.has "xml-version")) ||
     ((k == "xml-version" || k == "xml") && o.has "output-format") then
    fail "'--output-format' and '--xml...' may not be used in conjunction."
  match k with
  | "enable" | "disable" => enable k v
  | "std" => unless validStd v do fail ("unknown --std value '" ++ v ++ "'")
  | "language" => unless v == "c" || v == "c++" do fail ("unknown language '" ++ v ++ "' enforced.")
  | "showtime" =>
    if v == "" then fail "no mode provided for --showtime"
    unless ["file","file-total","summary","top5_file","top5_summary","none"].contains v do
      fail ("unrecognized --showtime mode: '" ++ v ++ "'. Supported modes: file, file-total, summary, top5_file, top5_summary.")
  | "output-format" =>
    unless ["text","xml","xmlv2","xmlv3","sarif"].contains v do
      fail "argument to '--output-format=' must be 'text', 'sarif', 'xml' (deprecated), 'xmlv2' or 'xmlv3'."
  | "check-level" =>
    unless ["reduced","normal","exhaustive"].contains v do fail ("unknown '--check-level' value '" ++ v ++ "'.")
  | "report-type" =>
    unless ["normal","autosar","cert-c-2016","cert-cpp-2016","misra-c-2012","misra-c-2023","misra-c-2025",
            "misra-cpp-2008","misra-cpp-2023"].contains v do fail ("Unknown report type '" ++ v ++ "'")
  | "executor" =>
    unless ["auto","thread","process"].contains v do fail ("unknown executor: '" ++ v ++ "'.")
  | "exception-handling" =>
    unless ["stderr","stdout"].contains v do fail "invalid '--exception-handling' argument"
  | "rule" | "rule-file" =>
    fail ("Option --" ++ k ++ " cannot be used as Cppcheck has not been built with rules support.")
  | "cppcheck-build-dir" =>
    if v.isEmpty then fail "no path has been specified for --cppcheck-build-dir"
  | "plist-output" =>
    if !v.isEmpty && !(← isDir v) then fail ("plist folder does not exist: '" ++ v ++ "'.")
  | "project-configuration" =>
    if v.isEmpty then fail "--project-configuration parameter is empty."
    unless [".sln",".vcxproj"].any ((o.val "project").endsWith ·) do
      fail "--project-configuration has no effect - no Visual Studio project provided."
  | _ => pure ()

end Ck.Switch
