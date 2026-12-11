import Delta.Types
import Delta.Style
import Delta.Manual
import Delta.Config
import Delta.Body
import Delta.Render
namespace Delta.Preview
open Delta.Types Delta.Style Delta.Body


def colorSample (c : Cfg) (name value bg : String) : String :=
  let (a,b) := if bg == "" then ("{{","}}") else ("{","}")
  let s := "export function " ++ name ++ "(): string " ++ a ++ " return \"" ++ value ++ "\" " ++ b
  highlighted c "example.ts" s {bg} ++ "\n"

def showColors (c : Cfg) : String := Id.run do
  let codes := (words xtermSwatches).toArray
  let mut i := 0
  let mut result := #[]
  for entry in words catalog do
    if let [name,hex] := entry.splitOn "#" then
      let x := codes[i]?.getD ""
      let bg := if x.startsWith "x" then (if c.rgb then (color true true ("#" ++ hex)).getD "" else "48;5;" ++ drop x 1) else x
      i := i+1
      result := result.push (colorSample c "color" "none" "" ++ colorSample c "hex" "none" "" ++
        colorSample c "color" name bg ++ colorSample c "hex" ("#" ++ hex) bg)
    else result := result.push ("\n\n" ++ esc ++ "1m" ++ entry ++ reset ++ "\n\n")
  return String.join result.toList

def examplePatch :=
  "diff --git a/example.rs b/example.rs\n--- a/example.rs\n+++ b/example.rs\n@@ -1,4 +1,4 @@\n" ++
  "-// Output the square of a number.\n-fn print_square(num: f64) {\n-    let result = f64::powf(num, 2.0);\n" ++
  "-    println!(\"The square of {:.2} is {:.2}.\", num, result);\n" ++
  "+// Output the cube of a number.\n+fn print_cube(num: f64) {\n+    let result = f64::powf(num, 3.0);\n" ++
  "+    println!(\"The cube of {:.2} is {:.2}.\", num, result);\n"

def syntaxThemes (c : Cfg) (input : String) : String := Id.run do
  let mut result := #[]
  let src := if input == "" then examplePatch else input
  for s in lines Manual.themes do
    let [mode,theme] := s.splitOn "\t" | continue
    if c.flag (if mode == "dark" then "light" else "dark") then continue
    let opts := c.opts.filter fun x => !["raw","side-by-side","diff-highlight","diff-so-fancy","color-only"].contains x.1
    let opts := (["zero","plus","minus","left","right"].map fun k => ("line-numbers-" ++ k ++ "-style","normal")) ++ opts
    let localCfg := {c with opts, theme, rgb := false, light := mode == "light", variableWidth := true, side := false}
    result := result.push ("\n\nSyntax theme: " ++ esc ++ "1m" ++ theme ++ reset ++ "\n\n" ++ Render.render localCfg src)
  return String.join result.toList
end Delta.Preview
