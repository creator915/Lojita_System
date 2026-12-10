import Pastel.Args
namespace Pastel.Panels
open Pastel.Args

def esc : String := "\x1b["

def copies (n : Nat) (s : String) : String := String.join (List.replicate n s)

def colorcheck : String :=
  let row (codes : List String) :=
    String.join (codes.map fun p => "  " ++ copies 8 (esc ++ "38;" ++ p ++ ";48;" ++ p ++ "m " ++ esc ++ "0m")) ++ "\n"
  let margin := copies 30 " " ++ "\n"
  let block codes := margin ++ copies 4 (row codes) ++ margin
  "\n8-bit mode:\n" ++ block ["5;52","5;23","5;17"] ++ "24-bit mode:\n" ++
    block ["2;73;39;50","2;16;51;30","2;29;54;90"] ++
    "If your terminal emulator supports 24-bit colors, you should see three square color panels in the lower row and the colors should look similar (but slightly different from) the colors in the top row panels.\nThe panels in the lower row should look like squares that are filled with a uniform color (no stripes or other artifacts).\n\nYou can also open https://github.com/sharkdp/pastel/blob/master/doc/colorcheck.md in a browser to compare how the output should look like.\n"

def spectrum : String := copies 52 " " ++ "\n" ++ copies 25 ("   " ++ copies 48 "▀" ++ " \n") ++ "\n"

def missingPicker : Output :=
  fatal "Could not find any external color picker tool. See 'pastel pick --help' for more information."

end Pastel.Panels
