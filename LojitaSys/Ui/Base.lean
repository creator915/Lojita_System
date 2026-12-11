import LojitaCtx.Posix.Types

namespace LojitaSys.Ui.Base

/-- Pixel coordinates measured from the top left of the viewport. -/
structure Point where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- Half-open integer rectangle; width or height zero paints no pixels. -/
structure Rect where
  origin : Point
  width : Nat
  height : Nat
  deriving DecidableEq, Repr

def Rect.covers (r : Rect) (p : Point) : Bool :=
  decide (r.origin.x ≤ p.x ∧ p.x < r.origin.x + r.width ∧
          r.origin.y ≤ p.y ∧ p.y < r.origin.y + r.height)

def Rect.separated (a b : Rect) : Prop :=
  a.origin.x + a.width ≤ b.origin.x ∨ b.origin.x + b.width ≤ a.origin.x ∨
  a.origin.y + a.height ≤ b.origin.y ∨ b.origin.y + b.height ≤ a.origin.y

structure UiNode where
  key : String
  bounds : Rect
  ink : UInt32
  deriving DecidableEq, Repr

/-- Frontmost node first. Hit testing walks from the front; compositing paints from the back. -/
abbrev Scene := List UiNode

def hitTest (s : Scene) (p : Point) := s.find? (fun n => n.bounds.covers p)

def paintAt (s : Scene) (p : Point) : Option UInt32 :=
  s.foldr (fun n below => if n.bounds.covers p then some n.ink else below) none

def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- Nonempty ASCII path components; no hidden files, escapes, dot-dot or shell syntax. -/
def safeRel (s : String) : Bool :=
  !s.startsWith "/" && !s.contains ':' && s.utf8ByteSize ≤ 4096 && !s.contains ".." &&
    (s.splitOn "/").all fun part =>
      !part.isEmpty && !part.startsWith "." && part.utf8ByteSize ≤ 255 && part.toList.all nameChar

def safeHtmlRel (s : String) := safeRel s && (s.endsWith ".html" || s.endsWith ".htm")

/-- Only path routes, not queries, authorities or percent-encoded path separators. -/
def safeRoute (s : String) : Bool :=
  s.isEmpty || (s.startsWith "/" && !s.contains "//" && !s.contains ".." &&
    s.toList.all (fun c => c == '/' || nameChar c))

private def hexChar (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def dataChars : List Char → Bool
  | [] => true
  | '%' :: a :: b :: cs => hexChar a && hexChar b && dataChars cs
  | c :: cs => (nameChar c || "/,:=+".toList.contains c) && dataChars cs

/-- The payload is opaque. Percent-encode HTML punctuation rather than accepting raw shell syntax. -/
def safePayload (s : String) : Bool := !s.contains ".." && dataChars s.toList

inductive LoopHost | ipv4 | localhost
  deriving DecidableEq, Repr

def LoopHost.base : LoopHost → String
  | .ipv4 => "http://127.0.0.1:"
  | .localhost => "http://localhost:"

/-- No constructor takes a raw authority or an absolute filesystem path. -/
inductive UiTargetUrl where
  | http (host : LoopHost) (port : { n : Nat // 0 < n ∧ n < 65536 })
      (route : { s : String // safeRoute s = true })
  | dataHtml (payload : { s : String // safePayload s = true })
  | scratchHtml (rel : { s : String // safeHtmlRel s = true })

def UiTargetUrl.spelling : UiTargetUrl → String
  | .http h port route => h.base ++ toString port.val ++ route.val
  | .dataHtml payload => "data:text/html," ++ payload.val
  | .scratchHtml rel => rel.val

private def parseHttp (host : LoopHost) (s : String) : Option UiTargetUrl := do
  let rest := (s.drop host.base.length).toString.toList
  let digits := rest.takeWhile Char.isDigit
  guard (!digits.isEmpty && digits.length ≤ 5)
  let route := String.ofList (rest.drop digits.length)
  let port ← (String.ofList digits).toNat?
  if hp : 0 < port ∧ port < 65536 then
    if hr : safeRoute route = true then some (.http host ⟨port, hp⟩ ⟨route, hr⟩)
    else none
  else none

private def parseTarget (s : String) : Option UiTargetUrl :=
  if s.startsWith LoopHost.ipv4.base then parseHttp .ipv4 s
  else if s.startsWith LoopHost.localhost.base then parseHttp .localhost s
  else if s.startsWith "data:text/html," then
    let payload := (s.drop "data:text/html,".length).toString
    if h : safePayload payload = true then some (.dataHtml ⟨payload, h⟩) else none
  else if h : safeHtmlRel s = true then some (.scratchHtml ⟨s, h⟩) else none

/-- Parse the entire spelling, including the port terminator, and require canonical re-encoding. -/
def UiTargetUrl.parse (s : String) : Option UiTargetUrl :=
  (parseTarget s).filter (fun t => t.spelling == s)

inductive UiProbeMode where
  | dom
  | domAndPng (rel : { s : String // safeRel s && s.endsWith ".png" })

inductive UiAssertion where
  | contains (needle : String)
  | excludes (needle : String)
  deriving Repr

def UiAssertion.holds (dom : String) : UiAssertion → Bool
  | .contains s => dom.contains s
  | .excludes s => !dom.contains s

structure UiProbeSpec where
  target : UiTargetUrl
  mode : UiProbeMode
  width : Nat
  height : Nat
  virtualTimeBudgetMs : Nat
  timeoutMs : Nat
  assertions : List UiAssertion

/-- Counts are over complete artifacts, never over the bounded preview. -/
structure UiProbeResult where
  exitCode : Nat
  domBytes : Nat
  pngBytes : Option Nat
  passed : Bool
  preview : String
  deriving Repr

end LojitaSys.Ui.Base
