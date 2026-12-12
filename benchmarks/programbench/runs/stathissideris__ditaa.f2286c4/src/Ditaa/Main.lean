import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Ditaa.Types
import Ditaa.Arguments
import Ditaa.Input
import Ditaa.Geometry
import Ditaa.Svg
import Ditaa.Png
import Ditaa.Markup
namespace Ditaa.Main
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Ditaa.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def banner := "\nditaa version 0.11, Copyright (C) 2004--2017  Efstathios (Stathis) Sideris\n\nRunning with options:\n"

def dirPart (s : String) := String.ofList ((s.toList.reverse.dropWhile (· != '/')).reverse)

def extension (cfg : Config) := if cfg.svg then ".svg" else ".png"

def defaultName (cfg : Config) (cwd : String) (n : Nat) : String :=
  let dir := dirPart cfg.input
  let base := (cfg.input.drop dir.length).toString
  let stem := if base.contains '.' then String.intercalate "." (base.splitOn ".").dropLast else base
  let folder := if dir.isEmpty || dir.startsWith "/" then dir else cwd ++ "/" ++ dir
  folder ++ stem ++ (if n == 0 then "" else "_" ++ toString n) ++
    (if cfg.html then "_processed.html" else extension cfg)

def streamOut (cfg : Config) : Bool :=
  !cfg.html && (cfg.output == some "-" || (cfg.input == "-" && cfg.output.isNone))

def existsAt (path : String) : FreeSys CoreCaps Bool := do
  let .ok _ ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys hFs | return false
  return true

-- Actions carry buffered transfer progress across machine rounds. Each disk
-- transfer is a withFd session, including closure on short reads and errors.
inductive Action where
  | boot
  | choose (cfg : Config) (cwd : String) (n : Nat)
  | load (cfg : Config) (dest : String) (state : Option (Fd × ReadProgress))
  | stdin (cfg : Config) (dest : String) (state : ReadProgress)
  | send (state : WriteProgress)
  | save (path : String) (data : Bytes) (html : Bool) (state : Option (Fd × WriteProgress))
  | images (cfg : Config) (folder : String) (files : List (String × String))
  | image (cfg : Config) (folder name body : String)
  | done (code : UInt32)

def emit (fd : Fd) (data : Bytes) : Action := .send (.ready {fd, remaining := data})
def printOut (s : String) := emit 1 (bytes s)
def printErr (s : String) := emit 2 (bytes s)
def fail (msg : String) (rc : UInt32 := 1) : List Action := [printErr msg,.done rc]

def exception (msg : String) (frames : List String) (line : Nat) : String :=
  let pkg := "org.stathissideris.ascii2image."
  "Exception in thread \"main\" java.lang." ++ msg ++ "\n" ++
    join (frames.map fun f => "\tat " ++ (if f.startsWith "java." then "" else pkg) ++ f ++ "\n") ++
    "\tat " ++ pkg ++ "core.CommandLineConverter.main(CommandLineConverter.java:" ++ toString line ++ ")\n"

def badLines (tab : Bool) : String :=
  let cause := if tab then "ArithmeticException: / by zero" else "IndexOutOfBoundsException: toIndex = 1"
  let first := if tab then ["text.TextGrid.fixTabs(TextGrid.java:1619)","text.TextGrid.initialiseWithLines(TextGrid.java:1542)"]
    else ["java.base/java.util.AbstractList.subListRangeCheck(AbstractList.java:507)",
          "java.base/java.util.ArrayList.subList(ArrayList.java:1138)","text.TextGrid.initialiseWithLines(TextGrid.java:1540)"]
  exception cause (first ++ ["text.TextGrid.loadFrom(TextGrid.java:1518)"]) 233

def draw (cfg : Config) (dest content : String) : List Action := Id.run do
  let ls := Input.lines content
  if ls.isEmpty then return fail (badLines false)
  if cfg.tabs == 0 && ls.any (·.contains '\t') then return fail (badLines true)
  let g := Input.makeGrid cfg ls
  let silent := streamOut cfg
  let mut log := if cfg.debug then (if silent then "" else "Using grid:\n") ++ Input.gridText g else ""
  let d := Geometry.drawing cfg g
  if g.cw == 0 && d.paths.any (fun p => p.fill == "none" && !p.cmds.any (fun c => c.op == "z")) then
    let multiple := content.contains "--" || content.contains "==" || (ls.filter (·.contains '|')).length >= 2
    let trace := [if multiple then "graphics.Diagram.getCellFor(Diagram.java:983)" else "graphics.Diagram.getCellFor(Diagram.java:986)",
      "graphics.DiagramShape.getPossibleAnchorCell(DiagramShape.java:749)",
      "graphics.DiagramShape.connectEndToAnchors(DiagramShape.java:710)",
      "graphics.DiagramShape.connectEndsToAnchors(DiagramShape.java:690)"] ++
      (if multiple then ["graphics.CompositeDiagramShape.connectEndsToAnchors(CompositeDiagramShape.java:217)",
       "graphics.Diagram.<init>(Diagram.java:372)"] else ["graphics.Diagram.<init>(Diagram.java:357)"])
    return printOut log :: fail (exception (if multiple then "IllegalArgumentException: ShapePoint cannot be null" else "ArithmeticException: / by zero") trace 252)
  if g.ch < 2 && !d.labels.isEmpty then
    return printOut log :: fail (exception "NullPointerException"
      ["graphics.FontMeasurer.getWidthFor(FontMeasurer.java:72)","graphics.Diagram.<init>(Diagram.java:553)"] 252)
  if !silent && !cfg.html then log := log ++ "Rendering to file: " ++ dest ++ "\n"
  let w := g.width*g.cw
  let h := g.height*g.ch
  if cfg.svg && w == 0 && !d.paths.isEmpty then
    return printOut log :: fail (exception "ArithmeticException: / by zero"
      ["graphics.Diagram.getCellFor(Diagram.java:986)",
       "graphics.DiagramShape.makeIntoRenderPath(DiagramShape.java:437)",
       "graphics.SVGBuilder.renderRestOfShapes(SVGBuilder.java:183)",
       "graphics.SVGBuilder.render(SVGBuilder.java:95)",
       "graphics.SVGBuilder.build(SVGBuilder.java:39)",
       "graphics.SVGRenderer.renderToImage(SVGRenderer.java:14)"] 258)
  if !cfg.svg && (w == 0 || h == 0) then
    return printOut log :: fail (exception ("IllegalArgumentException: Width (" ++ toString w ++ ") and height (" ++ toString h ++ ") cannot be <= 0")
      ["java.desktop/java.awt.image.DirectColorModel.createCompatibleWritableRaster(DirectColorModel.java:1016)",
       "java.desktop/java.awt.image.BufferedImage.<init>(BufferedImage.java:324)",
       "graphics.BitmapRenderer.renderToImage(BitmapRenderer.java:112)"] 263)
  if !cfg.svg && w*h > 24000000 then return printOut log :: fail "Error: Image too large\n"
  let payload := if cfg.svg then bytes (Svg.render cfg d) else Png.render cfg d
  if silent then return [printOut log, emit 1 payload]
  return [printOut log, .save dest payload false none] ++ (if cfg.html then [] else [printOut "Done in 0sec\n"])

def loaded (cfg : Config) (dest : String) (data : Ret Bytes) : List Action := Id.run do
  let .ok content := data |
    if cfg.html then return fail ("Error: cannot read file " ++ cfg.input ++ "\n") 0
    else return fail ("Error: File " ++ cfg.input ++ " does not exist\n")
  let input := Input.decode cfg content
  if !cfg.html then return draw cfg dest input
  let log := "Converting HTML file (" ++ cfg.input ++ " -> " ++ dest ++ ")... "
  let pageSource := (input.replace "\r\n" "\n").replace "\r" "\n"
  let pageSource := if pageSource.endsWith "\n" then pageSource else pageSource ++ "\n"
  let (page,files) := Markup.convert pageSource (extension cfg)
  if files.isEmpty then
    return [printOut (log ++ "\nHTML document does not contain any <pre> tags with their class attribute set to \"textdiagram\". Nothing to do.\n")]
  return [printOut log,.save dest (bytes page) true none,printOut "done\nGenerating diagrams... \n",.images cfg (dirPart dest) files]

abbrev Jobs := List Action
abbrev Round := FreeSys CoreCaps (Sum Jobs UInt32)

def beginRun : FreeSys CoreCaps Jobs := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return [.done 1]
  match Arguments.parse (args.map str) with
  | .error r => return [printOut r.out,printErr r.err,.done r.code]
  | .ok cfg =>
    let wd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
    let cwd := match wd with | .ok b => str b | _ => "."
    let read := if cfg.html then "" else if cfg.input == "-" then "Reading standard input\n" else "Reading file: " ++ cfg.input ++ "\n"
    let log := if streamOut cfg then "" else banner ++ cfg.options ++ read
    return [printOut log,.choose cfg cwd 0]

def choose (cfg : Config) (cwd : String) (n : Nat) : FreeSys CoreCaps Jobs := do
  let name := cfg.output.getD (defaultName cfg cwd n)
  if !cfg.overwrite && !streamOut cfg && (cfg.html || cfg.output.isNone) then
    if ← existsAt name then
      if cfg.html then
        return [printOut ("Error: File " ++ name ++ " exists. If you would like to overwrite it, please use the --overwrite option.\n")]
      return [.choose cfg cwd (max 2 (n+1))]
  if cfg.input == "-" && !cfg.html then return [.stdin cfg name (.ready {fd := 0})]
  return [.load cfg name none]

def makeImages (cfg : Config) (dir : String) (fs : List (String × String)) : FreeSys CoreCaps Jobs := do
  let folder := dir ++ "images"
  let mut good := !dir.isEmpty
  if good && !(← existsAt folder) then
    let res ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (bytes folder) 0o755))).toSys hFs
    match res with
    | .ok _ => pure ()
    | _ => good := false
  if !good then return fail "Could not create directory images\n" 0
  return fs.map (fun (name,body) => Action.image cfg dir name body) ++ [printOut "\n...done\n"]

def step (jobs : Jobs) : Round := do
  let a :: tail := jobs | return .inr 0
  match a with
  | .boot => return .inl (← beginRun)
  | .choose cfg cwd n => return .inl (← choose cfg cwd n)
  | .load cfg path state =>
    match ← (FsLib.readFileAll hIo hFs (bytes cfg.input)).step state with
    | .inl next => return .inl (.load cfg path next :: tail)
    | .inr data => return .inl (loaded cfg path data ++ tail)
  | .stdin cfg path state =>
    match ← (readAll hIo {fd := 0}).step state with
    | .inl next => return .inl (.stdin cfg path next :: tail)
    | .inr (data,_) => return .inl (loaded cfg path data ++ tail)
  | .send state =>
    match ← (writeAll hIo {fd := 1,remaining := []}).step state with
    | .inl next => return .inl (.send next :: tail)
    | .inr _ => return .inl tail
  | .save path payload html state =>
    match ← (FsLib.writeFileTrunc hIo hFs (bytes path) payload).step state with
    | .inl next => return .inl (.save path payload html next :: tail)
    | .inr (.ok _) => return .inl tail
    | .inr _ =>
      if html then return .inl (fail ("Error while writing to file " ++ path ++ "\n") 0)
      return .inl (fail ("Error: Cannot write to file " ++ path ++ "\n"))
  | .images cfg dir fs => return .inl (← makeImages cfg dir fs)
  | .image cfg dir name body =>
    let path := dir ++ name
    if (name.drop 7).contains '/' then return .inl tail
    if !cfg.overwrite && (← existsAt path) then
      return .inl (printOut ("Error: Cannot overwrite file " ++ name ++ ", file already exists. Use the --overwrite option if you would like to allow file overwrite.\n") :: tail)
    return .inl (printOut ("\t" ++ path ++ "\n") :: draw cfg path body ++ tail)
  | .done rc => return .inr rc

def app : PosixMachine CoreCaps Jobs UInt32 := ⟨[.boot],step⟩

end Ditaa.Main
