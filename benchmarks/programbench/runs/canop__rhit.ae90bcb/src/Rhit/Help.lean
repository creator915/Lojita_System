import Rhit.Types
import Rhit.Load
import Rhit.Report
namespace Rhit.Help
open Rhit.Types Rhit.Report

def fg (n : Nat) (s : String) := esc ++ "[38;5;" ++ toString n ++ "m" ++ s ++ esc ++ "[39m"
def title (s : String) (underline := false) :=
  esc ++ "[38;5;204m" ++ esc ++ "[1m" ++ (if underline then esc ++ "[4m" else "") ++ s ++ esc ++ "[0m"
def code (s : String) : Ink :=
  ⟨s,esc ++ "[48;5;235m" ++ esc ++ "[38;5;249m",esc ++ "[49m" ++ esc ++ "[39m",false⟩
def draw (x : Ink) := x.before ++ x.val ++ x.after
def rule (a mid z : String) (widths : List Nat) :=
  fg 239 a ++ String.intercalate (fg 239 mid) (widths.map (fun w => fg 239 (blanks w '─'))) ++ fg 239 z ++ "\n"
def marked (s : String) :=
  ((s.splitOn "\u0060").zipIdx).flatMap fun (v,i) =>
    if i % 2 == 1 then [code v] else words v

structure Line where
  size : Nat := 0
  body : String := ""
  deriving Inhabited

def cut (width : Nat) (toks : List Ink) : List Line := Id.run do
  let w := max 1 width
  let mut doneLines := []
  let mut line : Line := {}
  for t in toks do
    if t.val.isEmpty then continue
    for part in chunk w t.val do
      if part.length + line.size > w then
        doneLines := line :: doneLines
        line := {}
        if t.blank then continue
      line := ⟨line.size + part.length, line.body ++ draw {t with val := part}⟩
  return (line::doneLines).reverse

abbrev Desc := String × String × String × String

def options : List Desc := [
  ("","--help","","Print help information"),
  ("","--version","","Print the version"),
  ("","--color","color","Whether to have styles and colors"),
  ("","",""," Possible values: [\u0060auto\u0060, \u0060yes\u0060, \u0060no\u0060]"),
  ("","",""," Default: \u0060auto\u0060"),
  ("-k","--key","KEY","Key used in sorting and histogram, either \u0060hits\u0060 or \u0060bytes\u0060"),
  ("","",""," Default: \u0060hits\u0060"),
  ("-l","--length","LENGTH","Detail level, from \u00600\u0060 to \u00606\u0060, impacts the lengths of tables"),
  ("","",""," Default: \u00601\u0060"),
  ("-f","--fields","FIELDS","Comma separated list of hit fields to display. Use \u0060-f a\u0060 to get all fields. Use \u0060-f +i\u0060 to add ip. Available fields: \u0060date,time,method,status,ip,ref,path\u0060"),
  ("","",""," Default: \u0060date,status,ref,path\u0060"),
  ("-c","--changes","","Add tables with more popular and less popular entries (ip, referers and paths)"),
  ("-d","--date","DATE","Filter the dates on a precise day or in an inclusive range (eg: \u0060-d 12/24\u0060 or \u0060-d '2021/12/24-2022/01/21'\u0060)"),
  ("-i","--ip","IP","Ip address to filter by. May be negated with a \u0060!\u0060"),
  ("-m","--method","METHOD","HTTP method to filter by. Make it negative with a \u0060!\u0060. (eg: \u0060-m PUT\u0060 or \u0060-m !DELETE\u0060 or \u0060-m none\u0060 or \u0060-m other\u0060)"),
  ("-p","--path","PATH","Pattern for path filtering (eg: \u0060-p broot\u0060 or \u0060-p '^/\\d+'\u0060 or \u0060-p 'miaou | blog'\u0060)"),
  ("-r","--referer","REFERER","Referrer filter"),
  ("-s","--status","STATUS","Comma separated list of statuses or status ranges to filter by (eg: \u0060-s 514\u0060 or \u0060-s 4xx,5xx\u0060, or \u0060-s 310-340,400-450\u0060 or \u0060-s 5xx,!502\u0060)"),
  ("-t","--time","TIME","Filter the time of the day, in the logs' timezone (eg: \u0060-t '>19:30'\u0060 to get evening hits)"),
  ("-a","--all","","Show all paths, including resources"),
  ("","--no-name-check","","Try to open all files, whatever their names"),
  ("-o","--output","OUTPUT","Output: by default pretty summary tables but you can also output log lines as \u0060csv\u0060, \u0060json\u0060, or \u0060raw\u0060 (as they appear in the log files)"),
  ("","",""," Default: \u0060tables\u0060"),
  ("","--silent-load","","Don't print anything during load: no progress bar or file list")
]

def widths (w : Nat) : List Nat :=
  let short := 4 + min 1 (w-74)
  let long := 6 + min 9 (w-78)
  let val := 4 + min 3 (w-75)
  [short,long,val,min 149 (max 4 (w - short - long - val - 5))]

def padded (s : Line) (w : Nat) (center : Bool) : String :=
  let n := w-s.size
  let left := if center then n/2 else 0
  blanks left ++ s.body ++ blanks (n-left)

def row (ws : List Nat) (head : Bool) (d : Desc) := Id.run do
  let (sw,lw,vw,dw) := (ws[0]!,ws[1]!,ws[2]!,ws[3]!)
  let (a,b,c,e) := d
  let cols := [cut sw (words a),cut lw (words b),cut vw (words c),cut dw (marked e)]
  let mut out := ""
  for i in List.range (cols.foldl (fun n col => max n col.length) 0) do
    let cells := cols.zipIdx.map fun (col,k) => padded (col[i]?.getD {}) ws[k]! (k == 0 || k == 2 || (k == 1 && head))
    let sep := fg 239 "│"
    out := out ++ sep ++ String.intercalate sep cells ++ sep ++ "\n"
  return out

def render (w : Nat) (tty : Bool) : String := Id.run do
  let ws := widths w
  let bullet := fg 240 "•"
  let textLines := cut (max 1 (w-2)) ([code "FILES"] ++ words " : The log file or folder to analyze. It not provided, logs will be opened at their standard location")
  let intro := String.join (textLines.zipIdx.map fun (ln,i) => (if i == 0 then bullet ++ " " else "  ") ++ ln.body ++ "\n")
  let h := (if tty then esc ++ "]11;?\x07" ++ esc ++ "[5n" else "") ++ blanks ((w-10)/2) ++
    title "rhit" true ++ title " " true ++ title "2.0.4" true ++ "\n\n" ++
    wrap w ([{val := "Rhit", before := esc ++ "[38;5;204m" ++ esc ++ "[1m", after := esc ++ "[0m"}] ++ words " analyzes your nginx logs.") ++ "\n" ++
    wrap w (words "Complete documentation at " ++ [{val := "https://dystroy.org/rhit", before := esc ++ "[4m", after := esc ++ "[0m"}]) ++ "\n" ++
    wrap w ([{val := "Usage: ", before := esc ++ "[38;5;204m" ++ esc ++ "[1m", after := esc ++ "[0m"}] ++
      words " " ++ [code "rhit",code " [options]",code " [FILES]"]) ++ "\n" ++ intro ++ "\n" ++ title "Options:" ++ "\n"
  return h ++ rule "┌" "┬" "┐" ws ++ row ws true ("short","long","value","description") ++ rule "├" "┼" "┤" ws ++
    String.join (options.map (row ws false)) ++ rule "└" "┴" "┘" ws ++ "\n"

end Rhit.Help
