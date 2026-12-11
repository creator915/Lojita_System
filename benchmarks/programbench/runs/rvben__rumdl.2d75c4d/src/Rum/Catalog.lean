import Rum.Types
import Rum.Assets
namespace Rum.Catalog
open Rum.Types
structure Rule where
  code : String
  name : String
  alias : String
  summary : String
  category : String
  fixable : Bool
  deriving Inhabited

def rules : List Rule := [
    ⟨"MD001", "heading-increment", "", "Heading levels should only increment by one level at a time", "heading", true⟩,
    ⟨"MD003", "heading-style", "", "Heading style", "heading", true⟩,
    ⟨"MD004", "ul-style", "", "Use consistent style for unordered list markers", "list", true⟩,
    ⟨"MD005", "list-indent", "", "List indentation should be consistent", "list", true⟩,
    ⟨"MD007", "ul-indent", "", "Unordered list indentation", "list", true⟩,
    ⟨"MD009", "no-trailing-spaces", "", "Trailing spaces should be removed", "whitespace", true⟩,
    ⟨"MD010", "no-hard-tabs", "", "No tabs", "whitespace", true⟩,
    ⟨"MD011", "no-reversed-links", "", "Reversed link syntax", "other", true⟩,
    ⟨"MD012", "no-multiple-blanks", "", "Multiple consecutive blank lines", "other", true⟩,
    ⟨"MD013", "line-length", "", "Line length should not be excessive", "whitespace", true⟩,
    ⟨"MD014", "commands-show-output", "", "Commands in code blocks should show output", "other", true⟩,
    ⟨"MD018", "no-missing-space-atx", "", "No space after hash in heading", "heading", true⟩,
    ⟨"MD019", "no-multiple-space-atx", "", "Multiple spaces after hash in heading", "heading", true⟩,
    ⟨"MD020", "no-missing-space-closed-atx", "", "No space inside hashes on closed heading", "heading", true⟩,
    ⟨"MD021", "no-multiple-space-closed-atx", "", "Multiple spaces inside hashes on closed heading", "heading", true⟩,
    ⟨"MD022", "blanks-around-headings", "", "Headings should be surrounded by blank lines", "heading", true⟩,
    ⟨"MD023", "heading-start-left", "", "Headings must start at the beginning of the line", "heading", true⟩,
    ⟨"MD024", "no-duplicate-heading", "", "Multiple headings with the same content", "heading", true⟩,
    ⟨"MD025", "single-h1", "single-title", "Multiple top-level headings in the same document", "heading", true⟩,
    ⟨"MD026", "no-trailing-punctuation", "", "Trailing punctuation in heading", "other", true⟩,
    ⟨"MD027", "no-multiple-space-blockquote", "", "Multiple spaces after quote marker (>)", "other", true⟩,
    ⟨"MD028", "no-blanks-blockquote", "", "Blank line inside blockquote", "blockquote", true⟩,
    ⟨"MD029", "ol-prefix", "", "Ordered list marker value", "list", true⟩,
    ⟨"MD030", "list-marker-space", "", "Spaces after list markers should be consistent", "list", true⟩,
    ⟨"MD031", "blanks-around-fences", "", "Fenced code blocks should be surrounded by blank lines", "code-block", true⟩,
    ⟨"MD032", "blanks-around-lists", "", "Lists should be surrounded by blank lines", "list", true⟩,
    ⟨"MD033", "no-inline-html", "", "Inline HTML is not allowed", "html", false⟩,
    ⟨"MD034", "no-bare-urls", "", "No bare URLs - wrap URLs in angle brackets", "link", true⟩,
    ⟨"MD035", "hr-style", "", "Horizontal rule style", "other", true⟩,
    ⟨"MD036", "no-emphasis-as-heading", "", "Emphasis should not be used instead of a heading", "other", true⟩,
    ⟨"MD037", "no-space-in-emphasis", "", "Spaces inside emphasis markers", "emphasis", true⟩,
    ⟨"MD038", "no-space-in-code", "", "Spaces inside code span elements", "other", true⟩,
    ⟨"MD039", "no-space-in-links", "", "Spaces inside link text", "link", true⟩,
    ⟨"MD040", "fenced-code-language", "", "Code blocks should have a language specified", "code-block", true⟩,
    ⟨"MD041", "first-line-h1", "first-line-heading", "First line in file should be a top level heading", "other", true⟩,
    ⟨"MD042", "no-empty-links", "", "No empty links", "link", true⟩,
    ⟨"MD043", "required-headings", "", "Required heading structure", "heading", true⟩,
    ⟨"MD044", "proper-names", "", "Proper names should have the correct capitalization", "other", true⟩,
    ⟨"MD045", "no-alt-text", "", "Images should have alternate text (alt text)", "other", true⟩,
    ⟨"MD046", "code-block-style", "", "Code blocks should use a consistent style", "code-block", true⟩,
    ⟨"MD047", "single-trailing-newline", "", "Files should end with a single newline character", "other", true⟩,
    ⟨"MD048", "code-fence-style", "", "Code fence style should be consistent", "other", true⟩,
    ⟨"MD049", "emphasis-style", "", "Emphasis style should be consistent", "other", true⟩,
    ⟨"MD050", "strong-style", "", "Strong emphasis style should be consistent", "other", true⟩,
    ⟨"MD051", "link-fragments", "", "Link fragments should reference valid headings", "link", true⟩,
    ⟨"MD052", "reference-links-images", "", "Reference links and images should use a reference that exists", "other", true⟩,
    ⟨"MD053", "link-image-reference-definitions", "", "Link and image reference definitions should be needed", "other", true⟩,
    ⟨"MD054", "link-image-style", "", "Link and image style should be consistent", "other", false⟩,
    ⟨"MD055", "table-pipe-style", "", "Table pipe style should be consistent", "other", true⟩,
    ⟨"MD056", "table-column-count", "", "Table column count should be consistent", "other", true⟩,
    ⟨"MD057", "existing-relative-links", "", "Relative links should point to existing files", "link", true⟩,
    ⟨"MD058", "blanks-around-tables", "", "Tables should be surrounded by blank lines", "other", true⟩,
    ⟨"MD059", "descriptive-link-text", "", "Link text should be descriptive", "link", false⟩,
    ⟨"MD060", "table-cell-alignment", "table-format", "Table columns should be consistently aligned", "other", true⟩,
    ⟨"MD061", "forbidden-terms", "", "Forbidden terms", "other", true⟩,
    ⟨"MD062", "link-destination-whitespace", "", "Link destination should not have leading or trailing whitespace", "link", true⟩,
    ⟨"MD063", "heading-capitalization", "", "Heading capitalization", "other", true⟩,
    ⟨"MD064", "no-multiple-consecutive-spaces", "", "Multiple consecutive spaces", "whitespace", true⟩,
    ⟨"MD065", "blanks-around-horizontal-rules", "", "Horizontal rules should be surrounded by blank lines", "other", true⟩,
    ⟨"MD066", "footnote-validation", "", "Footnote validation", "other", true⟩,
    ⟨"MD067", "footnote-definition-order", "", "Footnote definitions should appear in order of first reference", "other", true⟩,
    ⟨"MD068", "empty-footnote-definition", "", "Footnote definitions should not be empty", "other", true⟩,
    ⟨"MD069", "no-duplicate-list-markers", "", "Duplicate list markers", "list", true⟩,
    ⟨"MD070", "nested-code-fence", "", "Nested code fence collision - use longer fence to avoid premature closure", "code-block", true⟩,
    ⟨"MD071", "blank-line-after-frontmatter", "", "Blank line after frontmatter", "whitespace", true⟩,
    ⟨"MD072", "frontmatter-key-sort", "", "Frontmatter keys should be sorted alphabetically", "front-matter", true⟩,
    ⟨"MD073", "toc-validation", "", "Table of Contents should match document headings", "other", true⟩]

def resolve (s : String) : String :=
  let s := s.toLower
  if s.startsWith "md" then s.toUpper
  else ((rules.find? fun r => r.name == s || r.alias == s).map (·.code)).getD s

def failure (s : String) : Result := { code := 2, err := s ++ "\n" }
def success (s : String) : Result := { out := s }

def url (r : Rule) := "https://rumdl.dev/" ++ r.code.toLower ++ "/"
def availability (r : Rule) := if r.fixable then "Fix is always available." else "Fix is not available."
def quote (s : String) := "\"" ++ (((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n") ++ "\""
def asJson (r : Rule) (multi : Bool) : String :=
  let nl := if multi then "\n" else ""
  let gap := if multi then " " else ""
  let pad := gap ++ gap
  let field := fun k v => pad ++ quote k ++ ":" ++ gap ++ v
  let aliases := if r.alias.isEmpty then "[]" else "[" ++ nl ++ pad ++ pad ++ quote r.alias ++ nl ++ pad ++ "]"
  "{" ++ nl ++ String.intercalate ("," ++ nl)
    [field "code" (quote r.code), field "name" (quote r.name), field "aliases" aliases,
     field "summary" (quote r.summary), field "category" (quote r.category),
     field "fix" (quote (availability r)), field "fix_availability" (quote (if r.fixable then "Always" else "None")),
     field "url" (quote (url r))] ++ nl ++ "}"

def title (r : Rule) := r.code ++ " - " ++ r.summary
def describe (r : Rule) (explain : Bool) :=
  title r ++ "\n\n" ++
  if explain then
    "Category: " ++ String.join ((r.category.splitOn "-").map String.capitalize) ++
    "\n\nThis rule helps maintain consistent Markdown formatting.\n\nFor more information, see the documentation at:\n  " ++ url r ++ "\n"
  else
    "Name: " ++ r.name ++ (if r.alias.isEmpty then "" else "\nAliases: " ++ r.alias) ++
    "\nCategory: " ++ r.category ++ "\nFix: " ++ availability r ++ "\nDocumentation: " ++ url r ++ "\n"

def run (opts : Options) (key : String) (explain : Bool) : Result := Id.run do
  if has opts "list-categories" then return success Assets.categories
  let cat := get opts "category"
  let fixable := has opts "fixable"
  let fmt := get opts "output-format"
  let cats := "blockquote, code-block, emphasis, front-matter, heading, html, link, list, other, whitespace"
  if !cat.isEmpty && !(csv cats).contains cat.toLower then
    return failure s!"Invalid category: '{cat}'\nValid categories: {cats}"
  let all := rules.filter fun r => key.isEmpty || key.toUpper == r.code
  if all.isEmpty then
    return failure <| if explain then s!"Error: Rule '{key}' not found.\n\nUse 'rumdl rule' to see all available rules." else s!"Rule '{key}' not found."
  let rs := all.filter fun r => (!fixable || r.fixable) && (cat.isEmpty || r.category == cat.toLower)
  let desc := String.intercalate ", " ((if fixable then ["fixable"] else []) ++ (if cat.isEmpty then [] else ["category=" ++ cat]))
  if rs.isEmpty && key.isEmpty then
    return failure s!"No rules match the specified filters: {desc}\nTry: rumdl rule --list-categories"
  if fmt == "json-lines" then return success (String.join (rs.map fun r => asJson r false ++ "\n"))
  if fmt == "json" then
    if !key.isEmpty && !rs.isEmpty then return success (asJson (rs.headD default) true ++ "\n")
    if rs.isEmpty then return success "[]\n"
    return success <| "[\n  " ++ String.intercalate ",\n  " (rs.map fun r => (asJson r true).replace "\n" "\n  ") ++ "\n]\n"
  if !key.isEmpty then return success (String.join (rs.map (describe · explain)))
  return success <| "Available rules" ++ (if desc.isEmpty then "" else " (" ++ desc ++ ")") ++ ":\n" ++
    String.join (rs.map fun r => "  " ++ title r ++ "\n") ++ s!"\nTotal: {rs.length} rules\n"

end Rum.Catalog
