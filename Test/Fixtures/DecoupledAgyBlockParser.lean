namespace Gen.BlockParser

structure Block where
  tag  : String
  body : String
  kids : List Block
  deriving Inhabited

def isBlank (s : String) : Bool := s.trimAscii.toString.isEmpty

def readOne (recur : List String → List Block) (line : String) (rest : List String) :
    Block × List String := Id.run do
  let t := line.trimAscii.toString
  if t.startsWith "# " then
    return ({ tag := "h1", body := (t.drop 2).toString, kids := [] }, rest)
  if t.startsWith "## " then
    return ({ tag := "h2", body := (t.drop 3).toString, kids := [] }, rest)
  if t.startsWith "### " then
    return ({ tag := "h3", body := (t.drop 4).toString, kids := [] }, rest)
  if t.startsWith "#### " then
    return ({ tag := "h4", body := (t.drop 5).toString, kids := [] }, rest)
  if t.startsWith "---" || t.startsWith "***" then
    return ({ tag := "hr", body := "", kids := [] }, rest)
  if t.startsWith "> " then
    let mut quoted : List String := [(t.drop 2).toString]
    let mut rem := rest
    while !rem.isEmpty do
      match rem with
      | [] => break
      | l :: ls =>
        let lt := l.trimAscii.toString
        if lt.startsWith "> " then
          quoted := quoted ++ [(lt.drop 2).toString]
          rem := ls
        else
          break
    let inner := recur (quoted.take rest.length)
    return ({ tag := "blockquote", body := "", kids := inner }, rem)
  if t.startsWith "- " || t.startsWith "* " then
    let mut items : List String := [(t.drop 2).toString]
    let mut rem := rest
    while !rem.isEmpty do
      match rem with
      | [] => break
      | l :: ls =>
        let lt := l.trimAscii.toString
        if lt.startsWith "- " || lt.startsWith "* " then
          items := items ++ [(lt.drop 2).toString]
          rem := ls
        else
          break
    let inner := recur (items.take rest.length)
    return ({ tag := "list", body := "", kids := inner }, rem)
  if t.startsWith "```" then
    let mut code : List String := []
    let mut rem := rest
    while !rem.isEmpty do
      match rem with
      | [] => break
      | l :: ls =>
        rem := ls
        if l.trimAscii.toString.startsWith "```" then break
        code := code ++ [l]
    return ({ tag := "code", body := String.intercalate "\n" code, kids := [] }, rem)
  let mut para : List String := [t]
  let mut rem := rest
  while !rem.isEmpty do
    match rem with
    | [] => break
    | l :: ls =>
      if isBlank l then
        rem := ls
        break
      para := para ++ [l.trimAscii.toString]
      rem := ls
  return ({ tag := "para", body := String.intercalate " " para, kids := [] }, rem)

def readBlocks : List String → List Block
  | [] => []
  | l :: ls =>
    if isBlank l then
      readBlocks ls
    else
      let (blk, rem) := readOne (fun sub =>
        if h : sub.length < ls.length + 1 then readBlocks sub else []) l ls
      if h : rem.length < ls.length + 1 then
        blk :: readBlocks rem
      else
        [blk]
termination_by xs => xs.length

def sampleBlocks : Nat :=
  (readBlocks ["# Title", "> quote", "- item1", "- item2", "para"]).length

def dupStr : Nat → String → String
  | 0, s => s
  | n + 1, s => dupStr n (s ++ s)

theorem huge_dupStr_pos : 0 < (dupStr 28 "a").length := by cbv

end Gen.BlockParser
