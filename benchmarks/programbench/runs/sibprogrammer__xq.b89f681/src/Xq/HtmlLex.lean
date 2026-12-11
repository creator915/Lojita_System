import Std.Data.HashMap.Basic
import Xq.Types
namespace Xq.HtmlLex

open Xq.Types

-- All offsets index Unicode scalars of the unmodified input. Only cooked
-- fields run through newline conversion, ASCII folding or entity decoding.
private abbrev Input := Array Char

private def atC (a : Input) (i : Nat) : Char := a[i]?.getD (Char.ofNat 0)

private def slice (a : Input) (lo hi : Nat) : String :=
  String.ofList (a.extract lo hi).toList

private def space (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 12

private def upper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
private def letter (c : Char) : Bool := upper c || ('a' ≤ c && c ≤ 'z')
private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def alnum (c : Char) : Bool := letter c || digit c
private def lower (c : Char) : Char :=
  if upper c then Char.ofNat (c.toNat + 32) else c

private def whileAt (p : Char → Bool) (a : Input) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i => if p (atC a i) then whileAt p a f (i+1) else i

private def spanEnd (p : Char → Bool) (a : Input) (i : Nat) : Nat :=
  whileAt p a (a.size - i) i

private abbrev Entities := Std.HashMap String String

private def scalar (n : Nat) := String.singleton (Char.ofNat n)

-- Consecutive Unicode code points; an underscore is a skipped slot.
private def series (tbl : Entities) (base : Nat) (names : String) : Entities :=
  ((names.splitOn " ").foldl (fun (s : Entities × Nat) k =>
    ((if k == "_" then s.1 else s.1.insert k (scalar s.2)), s.2+1)) (tbl, base)).1

-- Only these historical names can be recognized without a semicolon.
private def legacy : Entities :=
  let lat := series {} 0xA0
    "nbsp iexcl cent pound curren yen brvbar sect uml copy ordf laquo not shy reg macr deg plusmn sup2 sup3 acute micro para middot cedil sup1 ordm raquo frac14 frac12 frac34 iquest Agrave Aacute Acirc Atilde Auml Aring AElig Ccedil Egrave Eacute Ecirc Euml Igrave Iacute Icirc Iuml ETH Ntilde Ograve Oacute Ocirc Otilde Ouml times Oslash Ugrave Uacute Ucirc Uuml Yacute THORN szlig agrave aacute acirc atilde auml aring aelig ccedil egrave eacute ecirc euml igrave iacute icirc iuml eth ntilde ograve oacute ocirc otilde ouml divide oslash ugrave uacute ucirc uuml yacute thorn yuml"
  [("gt", ">"), ("GT", ">"), ("lt", "<"), ("LT", "<"), ("quot", "\""),
   ("QUOT", "\""), ("amp", "&"), ("AMP", "&"), ("COPY", "©"), ("REG", "®")].foldl
    (fun m p => m.insert p.1 p.2) lat

-- A row is the expansion followed by one or more case-sensitive names.
private def addRows (tbl : Entities) (rows : String) : Entities :=
  (rows.splitOn "\n").foldl (fun acc row =>
    match row.splitOn " " with
    | val :: names => names.foldl (fun m k => m.insert k val) acc
    | [] => acc) tbl

private def mathLetters (tbl : Entities) (suffix : String) (big small : Nat) : Entities :=
  (List.range 26).foldl (fun acc i =>
    let m := acc.insert (scalar (65+i) ++ suffix) (scalar (big+i))
    m.insert (scalar (97+i) ++ suffix) (scalar (small+i))) tbl

private def named : Entities :=
  let m := series legacy 0x100 "Amacr amacr Abreve abreve Aogon aogon Cacute cacute Ccirc ccirc Cdot cdot Ccaron ccaron Dcaron dcaron Dstrok dstrok Emacr emacr _ _ Edot edot Eogon eogon Ecaron ecaron Gcirc gcirc Gbreve gbreve Gdot gdot Gcedil _ Hcirc hcirc Hstrok hstrok Itilde itilde Imacr imacr _ _ Iogon iogon Idot imath IJlig ijlig Jcirc jcirc Kcedil kcedil kgreen Lacute lacute Lcedil lcedil Lcaron lcaron Lmidot lmidot Lstrok lstrok Nacute nacute Ncedil ncedil Ncaron ncaron napos ENG eng Omacr omacr _ _ Odblac odblac OElig oelig Racute racute Rcedil rcedil Rcaron rcaron Sacute sacute Scirc scirc Scedil scedil Scaron scaron Tcedil tcedil Tcaron tcaron Tstrok tstrok Utilde utilde Umacr umacr Ubreve ubreve Uring uring Udblac udblac Uogon uogon Wcirc wcirc Ycirc ycirc Yuml Zacute zacute Zdot zdot Zcaron zcaron"
  let m := series m 0x391 "Alpha Beta Gamma Delta Epsilon Zeta Eta Theta Iota Kappa Lambda Mu Nu Xi Omicron Pi Rho _ Sigma Tau Upsilon Phi Chi Psi Omega"
  let m := series m 0x3b1 "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigmaf sigma tau upsilon phi chi psi omega"
  let m := series m 0x401 "IOcy DJcy GJcy Jukcy DScy Iukcy YIcy Jsercy LJcy NJcy TSHcy KJcy _ Ubrcy DZcy"
  let m := series m 0x410 "Acy Bcy Vcy Gcy Dcy IEcy ZHcy Zcy Icy Jcy Kcy Lcy Mcy Ncy Ocy Pcy Rcy Scy Tcy Ucy Fcy KHcy TScy CHcy SHcy SHCHcy HARDcy Ycy SOFTcy Ecy YUcy YAcy"
  let m := series m 0x430 "acy bcy vcy gcy dcy iecy zhcy zcy icy jcy kcy lcy mcy ncy ocy pcy rcy scy tcy ucy fcy khcy tscy chcy shcy shchcy hardcy ycy softcy ecy yucy yacy"
  let m := series m 0x451 "iocy djcy gjcy jukcy dscy iukcy yicy jsercy ljcy njcy tshcy kjcy _ ubrcy dzcy"
  let m := mathLetters m "fr" 0x1D504 0x1D51E
  let m := mathLetters m "opf" 0x1D538 0x1D552
  let m := mathLetters m "scr" 0x1D49C 0x1D4B6
  let m := (m.insert "Tab" "\t").insert "NewLine" "\n"
  ["' apos\n! excl\n# num\n$ dollar\n% percnt\n( lpar\n) rpar\n* ast midast\n+ plus\n, comma\n. period\n/ sol",
   ": colon\n; semi\n= equals\n? quest\n@ commat\n[ lsqb lbrack\n\\ bsol\n] rsqb rbrack\n^ Hat\n_ lowbar UnderBar\n` grave DiacriticalGrave\n{ lcub lbrace",
   "| vert VerticalLine verbar\n} rcub rbrace\n\u00a0 NonBreakingSpace\n¨ Dot DoubleDot die\n® circledR\n¯ OverBar strns\n± PlusMinus pm\n´ DiacriticalAcute\n· CenterDot centerdot\n¸ Cedilla\n½ half\nÅ angst",
   "ı inodot\nƒ fnof\nǵ gacute\nȷ jmath\nˆ circ\nˇ caron Hacek\n˘ breve Breve\n˙ dot DiacriticalDot\n˚ ring\n˛ ogon\n˜ tilde DiacriticalTilde\n˝ dblac DiacriticalDoubleAcute",
   "ς sigmav varsigma\nϑ thetasym thetav vartheta\nϒ upsih Upsi\nϕ phiv varphi straightphi\nϖ piv varpi\nϜ Gammad\nϝ gammad digamma\nϰ kappav varkappa\nϱ rhov varrho\nϵ epsiv varepsilon straightepsilon\n϶ bepsi backepsilon\n\u2002 ensp",
   "\u2003 emsp\n\u2004 emsp13\n\u2005 emsp14\n\u2007 numsp\n\u2008 puncsp\n\u2009 thinsp ThinSpace\n\u200a hairsp VeryThinSpace\n\u200b ZeroWidthSpace NegativeMediumSpace NegativeVeryThinSpace NegativeThinSpace NegativeThickSpace\n\u200c zwnj\n\u200d zwj\n\u200e lrm\n\u200f rlm",
   "‐ hyphen dash\n– ndash\n— mdash\n― horbar\n‖ Verbar Vert\n‘ lsquo OpenCurlyQuote\n’ rsquo rsquor CloseCurlyQuote\n‚ sbquo lsquor\n“ ldquo OpenCurlyDoubleQuote\n” rdquo rdquor CloseCurlyDoubleQuote\n„ bdquo ldquor\n† dagger",
   "‡ Dagger ddagger\n• bull bullet\n‥ nldr\n… hellip mldr\n‰ permil\n‱ pertenk\n′ prime\n″ Prime\n‴ tprime\n‵ bprime backprime\n‹ lsaquo\n› rsaquo",
   "‾ oline\n⁁ caret\n⁃ hybull\n⁄ frasl\n⁏ bsemi\n⁗ qprime\n\u205f MediumSpace\n\u205f\u200a ThickSpace\n\u2060 NoBreak\n\u2061 ApplyFunction af\n\u2062 InvisibleTimes it\n\u2063 InvisibleComma ic",
   "€ euro\n⃛ tdot TripleDot\n⃜ DotDot\nℂ Copf complexes\n℅ incare\nℊ gscr\nℋ Hscr HilbertSpace hamilt\nℌ Hfr Poincareplane\nℍ Hopf quaternions\nℎ planckh\nℏ hbar hslash plankv planck\nℐ Iscr imagline",
   "ℑ Ifr image Im imagpart\nℒ Lscr lagran Laplacetrf\nℓ ell\nℕ Nopf naturals\n№ numero\n℗ copysr\n℘ weierp wp\nℙ Popf primes\nℚ Qopf rationals\nℛ Rscr realine\nℜ Rfr real Re realpart\nℝ Ropf reals",
   "℞ rx\n™ trade TRADE\nℤ Zopf integers\n℧ mho\nℨ Zfr zeetrf\n℩ iiota\nℬ Bscr Bernoullis bernou\nℭ Cfr Cayleys\nℯ escr\nℰ Escr expectation\nℱ Fscr Fouriertrf\nℳ Mscr Mellintrf phmmat",
   "ℴ oscr orderof\nℵ alefsym aleph\nℶ beth\nℷ gimel\nℸ daleth\nⅅ DD CapitalDifferentialD\nⅆ dd DifferentialD\nⅇ ee exponentiale ExponentialE\nⅈ ii ImaginaryI\n⅓ frac13\n⅔ frac23\n⅕ frac15",
   "⅖ frac25\n⅗ frac35\n⅘ frac45\n⅙ frac16\n⅚ frac56\n⅛ frac18\n⅜ frac38\n⅝ frac58\n⅞ frac78\n← larr leftarrow LeftArrow slarr ShortLeftArrow\n↑ uarr uparrow UpArrow ShortUpArrow\n→ rarr rightarrow RightArrow srarr ShortRightArrow",
   "↓ darr downarrow DownArrow ShortDownArrow\n↔ harr leftrightarrow LeftRightArrow\n↕ varr updownarrow UpDownArrow\n↖ nwarr nwarrow UpperLeftArrow\n↗ nearr nearrow UpperRightArrow\n↘ searr searrow LowerRightArrow\n↙ swarr swarrow LowerLeftArrow\n↚ nlarr nleftarrow\n↛ nrarr nrightarrow\n↝ rarrw rightsquigarrow\n↞ Larr twoheadleftarrow\n↟ Uarr",
   "↠ Rarr twoheadrightarrow\n↡ Darr\n↢ larrtl leftarrowtail\n↣ rarrtl rightarrowtail\n↤ mapstoleft LeftTeeArrow\n↥ mapstoup UpTeeArrow\n↦ map mapsto RightTeeArrow\n↧ mapstodown DownTeeArrow\n↩ larrhk hookleftarrow\n↪ rarrhk hookrightarrow\n↫ larrlp looparrowleft\n↬ rarrlp looparrowright",
   "↭ harrw leftrightsquigarrow\n↮ nharr nleftrightarrow\n↰ lsh Lsh\n↱ rsh Rsh\n↲ ldsh\n↳ rdsh\n↵ crarr\n↶ cularr curvearrowleft\n↷ curarr curvearrowright\n↺ olarr circlearrowleft\n↻ orarr circlearrowright\n↼ lharu leftharpoonup LeftVector",
   "↽ lhard leftharpoondown DownLeftVector\n↾ uharr upharpoonright RightUpVector\n↿ uharl upharpoonleft LeftUpVector\n⇀ rharu rightharpoonup RightVector\n⇁ rhard rightharpoondown DownRightVector\n⇂ dharr downharpoonright RightDownVector\n⇃ dharl downharpoonleft LeftDownVector\n⇄ rlarr rightleftarrows RightArrowLeftArrow\n⇅ udarr UpArrowDownArrow\n⇆ lrarr leftrightarrows LeftArrowRightArrow\n⇇ llarr leftleftarrows\n⇈ uuarr upuparrows",
   "⇉ rrarr rightrightarrows\n⇊ ddarr downdownarrows\n⇋ lrhar leftrightharpoons ReverseEquilibrium\n⇌ rlhar rightleftharpoons Equilibrium\n⇍ nlArr nLeftarrow\n⇎ nhArr nLeftrightarrow\n⇏ nrArr nRightarrow\n⇐ lArr Leftarrow DoubleLeftArrow\n⇑ uArr Uparrow DoubleUpArrow\n⇒ rArr Rightarrow DoubleRightArrow Implies\n⇓ dArr Downarrow DoubleDownArrow\n⇔ hArr Leftrightarrow DoubleLeftRightArrow iff",
   "⇕ vArr Updownarrow DoubleUpDownArrow\n⇖ nwArr\n⇗ neArr\n⇘ seArr\n⇙ swArr\n⇚ lAarr Lleftarrow\n⇛ rAarr Rrightarrow\n⇝ zigrarr\n⇤ larrb LeftArrowBar\n⇥ rarrb RightArrowBar\n⇵ duarr DownArrowUpArrow\n⇽ loarr",
   "⇾ roarr\n⇿ hoarr\n∀ forall ForAll\n∁ comp complement\n∂ part PartialD\n∃ exist Exists\n∄ nexist nexists NotExists\n∅ empty emptyset emptyv varnothing\n∇ nabla Del\n∈ isin isinv Element in\n∉ notin NotElement\n∋ ni niv SuchThat ReverseElement",
   "∌ notni notniva NotReverseElement\n⋼ nis\n∏ prod Product\n∐ coprod Coproduct\n∑ sum Sum\n− minus\n∓ mnplus mp MinusPlus\n∔ plusdo dotplus\n∖ setmn setminus Backslash ssetmn smallsetminus\n∗ lowast\n∘ compfn SmallCircle\n√ radic Sqrt",
   "∝ prop propto Proportional vprop varpropto\n∞ infin\n∟ angrt\n∠ ang angle\n∡ angmsd measuredangle\n∢ angsph\n∣ mid VerticalBar smid shortmid\n∤ nmid NotVerticalBar nsmid nshortmid\n∥ par parallel DoubleVerticalBar spar shortparallel\n∦ npar nparallel NotDoubleVerticalBar nspar nshortparallel\n∧ and wedge\n∨ or vee",
   "∩ cap\n∪ cup\n∫ int Integral\n∬ Int\n∭ iiint tint\n∮ oint conint ContourIntegral\n∯ Conint DoubleContourIntegral\n∰ Cconint\n∱ cwint\n∲ cwconint ClockwiseContourIntegral\n∳ awconint CounterClockwiseContourIntegral\n∴ there4 therefore Therefore",
   "∵ becaus because Because\n∶ ratio\n∷ Colon Proportion\n∸ minusd dotminus\n∺ mDDot\n∻ homtht\n∼ sim Tilde thicksim thksim\n∽ bsim backsim\n∾ ac mstpos\n∿ acd\n≀ wreath VerticalTilde wr\n≁ nsim NotTilde",
   "≂ esim EqualTilde eqsim\n≃ sime simeq TildeEqual\n≄ nsime nsimeq NotTildeEqual\n≅ cong TildeFullEqual\n≆ simne\n≇ ncong NotTildeFullEqual\n≈ asymp ap approx thickapprox thkap TildeTilde\n≉ nap napprox NotTildeTilde\n≊ ape approxeq\n≋ apid\n≌ bcong backcong\n≍ asympeq CupCap",
   "≎ bump Bumpeq HumpDownHump\n≏ bumpe bumpeq HumpEqual\n≐ esdot doteq DotEqual\n≑ eDot doteqdot Doteq\n≒ efDot fallingdotseq\n≓ erDot risingdotseq\n≔ colone coloneq Assign\n≕ ecolon eqcolon\n≖ ecir eqcirc\n≗ cire circeq\n≙ wedgeq\n≚ veeeq",
   "≜ trie triangleq\n≟ equest questeq\n≠ ne NotEqual\n≡ equiv Congruent\n≢ nequiv NotCongruent\n≦ lE leqq LessFullEqual\n≧ gE geqq GreaterFullEqual\n≤ le leq\n≥ ge geq GreaterEqual\n≨ lnE lneqq\n≩ gnE gneqq\n≪ Lt ll NestedLessLess",
   "≫ Gt gg NestedGreaterGreater\n≬ twixt between\n≭ NotCupCap\n≮ nlt nless NotLess\n≯ ngt ngtr NotGreater\n≰ nle nleq NotLessEqual\n≱ nge ngeq NotGreaterEqual\n≲ lsim lesssim LessTilde\n≳ gsim gtrsim GreaterTilde\n≴ nlsim NotLessTilde\n≵ ngsim NotGreaterTilde\n≶ lg lessgtr LessGreater",
   "≷ gl gtrless GreaterLess\n≸ ntlg NotLessGreater\n≹ ntgl NotGreaterLess\n≺ pr prec Precedes\n≻ sc succ Succeeds\n≼ prcue preccurlyeq PrecedesSlantEqual\n≽ sccue succcurlyeq SucceedsSlantEqual\n≾ prsim precsim PrecedesTilde\n≿ scsim succsim SucceedsTilde\n⊀ npr nprec NotPrecedes\n⊁ nsc nsucc NotSucceeds\n⊂ sub subset",
   "⊃ sup supset Superset\n⊄ nsub\n⊅ nsup\n⊆ sube subseteq SubsetEqual\n⊇ supe supseteq SupersetEqual\n⊈ nsube nsubseteq NotSubsetEqual\n⊉ nsupe nsupseteq NotSupersetEqual\n⊊ subne subsetneq\n⊋ supne supsetneq\n⊍ cupdot\n⊎ uplus UnionPlus\n⊏ sqsub sqsubset SquareSubset",
   "⊐ sqsup sqsupset SquareSuperset\n⊑ sqsube sqsubseteq SquareSubsetEqual\n⊒ sqsupe sqsupseteq SquareSupersetEqual\n⊓ sqcap SquareIntersection\n⊔ sqcup SquareUnion\n⊕ oplus CirclePlus\n⊖ ominus CircleMinus\n⊗ otimes CircleTimes\n⊘ osol\n⊙ odot CircleDot\n⊚ ocir circledcirc\n⊛ oast circledast",
   "⊝ odash circleddash\n⊞ plusb boxplus\n⊟ minusb boxminus\n⊠ timesb boxtimes\n⊡ sdotb dotsquare\n⊢ vdash RightTee\n⊣ dashv LeftTee\n⊤ top DownTee\n⊥ perp bot bottom UpTee\n⊧ models\n⊨ vDash DoubleRightTee\n⊩ Vdash",
   "⊪ Vvdash\n⊫ VDash\n⊬ nvdash\n⊭ nvDash\n⊮ nVdash\n⊯ nVDash\n⊲ vltri vartriangleleft LeftTriangle\n⊳ vrtri vartriangleright RightTriangle\n⊴ ltrie trianglelefteq LeftTriangleEqual\n⊵ rtrie trianglerighteq RightTriangleEqual\n⊸ mumap multimap\n⊺ intcal intercal",
   "⊻ veebar\n⊽ barvee\n⊾ angrtvb\n⊿ lrtri\n⋀ xwedge bigwedge Wedge\n⋁ xvee bigvee Vee\n⋂ xcap bigcap Intersection\n⋃ xcup bigcup Union\n⋄ diam diamond Diamond\n⋅ sdot\n⋆ sstarf Star\n⋇ divonx divideontimes",
   "⋈ bowtie\n⋉ ltimes\n⋊ rtimes\n⋋ lthree leftthreetimes\n⋌ rthree rightthreetimes\n⋍ bsime backsimeq\n⋎ cuvee curlyvee\n⋏ cuwed curlywedge\n⋐ Subset Sub\n⋑ Supset Sup\n⋒ Cap\n⋓ Cup",
   "⋔ pitchfork fork\n⋕ epar\n⋖ ltdot lessdot\n⋗ gtdot gtrdot\n⋘ Ll\n⋙ Gg ggg\n⋚ leg lesseqgtr LessEqualGreater\n⋛ gel gtreqless GreaterEqualLess\n⋞ cuepr curlyeqprec\n⋟ cuesc curlyeqsucc\n⋠ nprcue NotPrecedesSlantEqual\n⋡ nsccue NotSucceedsSlantEqual",
   "⋢ nsqsube NotSquareSubsetEqual\n⋣ nsqsupe NotSquareSupersetEqual\n⋦ lnsim\n⋧ gnsim\n⋨ prnsim precnsim\n⋩ scnsim succnsim\n⋪ nltri ntriangleleft NotLeftTriangle\n⋫ nrtri ntriangleright NotRightTriangle\n⋬ nltrie ntrianglelefteq NotLeftTriangleEqual\n⋭ nrtrie ntrianglerighteq NotRightTriangleEqual\n⋮ vellip\n⋯ ctdot",
   "⋰ utdot\n⋱ dtdot\n⋲ disin\n⋳ isinsv\n⋴ isins\n⋵ isindot\n⋶ notinvc\n⋷ notinvb\n⋹ isinE\n⋺ nisd\n⋻ xnis\n⋽ notnivc",
   "⋾ notnivb\n⌅ barwed barwedge\n⌆ Barwed doublebarwedge\n⌈ lceil LeftCeiling\n⌉ rceil RightCeiling\n⌊ lfloor LeftFloor\n⌋ rfloor RightFloor\n⌐ bnot\n⌒ profline\n⌓ profsurf\n⌕ telrec\n⌖ target",
   "⌜ ulcorn ulcorner\n⌝ urcorn urcorner\n⌞ dlcorn llcorner\n⌟ drcorn lrcorner\n⌢ frown sfrown\n⌣ smile ssmile\n⌭ cylcty\n⌮ profalar\n⌶ topbot\n⌽ ovbar\n⌿ solbar\n⍼ angzarr",
   "⎰ lmoust lmoustache\n⎱ rmoust rmoustache\n⎴ tbrk OverBracket\n⎵ bbrk UnderBracket\n⎶ bbrktbrk\n⏜ OverParenthesis\n⏝ UnderParenthesis\n⏞ OverBrace\n⏟ UnderBrace\n⏢ trapezium\n⏧ elinters\n␣ blank",
   "Ⓢ oS circledS\n─ boxh HorizontalLine\n│ boxv\n┌ boxdr\n┐ boxdl\n└ boxur\n┘ boxul\n├ boxvr\n┤ boxvl\n┬ boxhd\n┴ boxhu\n┼ boxvh",
   "▀ uhblk\n▄ lhblk\n█ block\n░ blk14\n▒ blk12\n▓ blk34\n□ squ square Square\n▪ squf squarf blacksquare FilledVerySmallSquare\n▫ EmptyVerySmallSquare\n▴ utrif blacktriangle\n▵ utri triangle\n▸ rtrif blacktriangleright",
   "▹ rtri triangleright\n▾ dtrif blacktriangledown\n▿ dtri triangledown\n◂ ltrif blacktriangleleft\n◃ ltri triangleleft\n◊ loz lozenge\n○ cir\n◬ tridot\n◯ xcirc bigcirc\n◸ ultri\n◹ urtri\n◺ lltri",
   "◻ EmptySmallSquare\n◼ FilledSmallSquare\n★ starf bigstar\n☆ star\n☎ phone\n♀ female\n♂ male\n♠ spades spadesuit\n♣ clubs clubsuit\n♥ hearts heartsuit\n♦ diams diamondsuit\n♪ sung",
   "♭ flat\n♮ natur natural\n♯ sharp\n✓ check checkmark\n✗ cross\n✠ malt maltese\n✶ sext\n❘ VerticalSeparator\n❲ lbbrk\n❳ rbbrk\n⟨ lang langle LeftAngleBracket\n⟩ rang rangle RightAngleBracket",
   "⟪ Lang\n⟫ Rang\n⟮ loang\n⟯ roang\n⟵ xlarr longleftarrow LongLeftArrow\n⟶ xrarr longrightarrow LongRightArrow\n⟷ xharr longleftrightarrow LongLeftRightArrow\n⟸ xlArr Longleftarrow DoubleLongLeftArrow\n⟹ xrArr Longrightarrow DoubleLongRightArrow\n⟺ xhArr Longleftrightarrow DoubleLongLeftRightArrow\n⟼ xmap longmapsto\n⤂ nvlArr",
   "⤃ nvrArr\n⤄ nvHarr\n⤅ Map\n⤌ lbarr\n⤍ rbarr bkarow\n⤎ lBarr\n⤏ rBarr dbkarow\n⤐ RBarr drbkarow\n⤑ DDotrahd\n⤒ UpArrowBar\n⤓ DownArrowBar\n⤖ Rarrtl",
   "⤙ latail\n⤚ ratail\n⤛ lAtail\n⤜ rAtail\n⤝ larrfs\n⤞ rarrfs\n⤟ larrbfs\n⤠ rarrbfs\n⤣ nwarhk\n⤤ nearhk\n⤥ searhk hksearow\n⤦ swarhk hkswarow",
   "⤧ nwnear\n⤨ nesear toea\n⤩ seswar tosa\n⤪ swnwar\n⤳ rarrc\n⤵ cudarrr\n⤶ ldca\n⤷ rdca\n⤸ cudarrl\n⤹ larrpl\n⤼ curarrm\n⤽ cularrp",
   "⦅ lopar\n⦆ ropar\n⦋ lbrke\n⦌ rbrke\n⦍ lbrkslu\n⦎ rbrksld\n⦏ lbrksld\n⦐ rbrkslu\n⦑ langd\n⦒ rangd\n⦓ lparlt\n⦔ rpargt",
   "⦕ gtlPar\n⦖ ltrPar\n⦚ vzigzag\n⦜ vangrt\n⦝ angrtvbd\n⦤ ange\n⦥ range\n⦦ dwangle\n⦧ uwangle\n⦨ angmsdaa\n⦩ angmsdab\n⦪ angmsdac",
   "⦫ angmsdad\n⦬ angmsdae\n⦭ angmsdaf\n⦮ angmsdag\n⦯ angmsdah\n⦰ bemptyv\n⦱ demptyv\n⦲ cemptyv\n⦳ raemptyv\n⦴ laemptyv\n⦵ ohbar\n⦶ omid",
   "⦷ opar\n⦹ operp\n⦻ olcross\n⦼ ods\n⦾ olcir\n⦿ ofcir\n⧀ olt\n⧁ ogt\n⧂ cirscir\n⧃ cirE\n⧄ solb\n⧅ bsolb",
   "⧉ boxbox\n⧍ trisb\n⧎ rtriltri\n⧏ LeftTriangleBar\n⧐ RightTriangleBar\n⧜ iinfin\n⧝ infintie\n⧞ nvinfin\n⧠ laplac\n⧢ shuffle\n⧣ eparsl\n⧤ smeparsl",
   "⧥ eqvparsl\n⧫ lozf blacklozenge\n⧴ RuleDelayed\n⧶ dsol\n⨀ xodot bigodot\n⨁ xoplus bigoplus\n⨂ xotime bigotimes\n⨄ xuplus biguplus\n⨆ xsqcup bigsqcup\n⨌ qint iiiint\n⨍ fpartint\n⨐ cirfnint",
   "⨑ awint\n⨒ rppolint\n⨓ scpolint\n⨔ npolint\n⨕ pointint\n⨖ quatint\n⨗ intlarhk\n⨢ pluscir\n⨣ plusacir\n⨤ simplus\n⨥ plusdu\n⨦ plussim",
   "⨧ plustwo\n⨩ mcomma\n⨪ minusdu\n⨭ loplus\n⨮ roplus\n⨯ Cross\n⨰ timesd\n⨱ timesbar\n⨳ smashp\n⨴ lotimes\n⨵ rotimes\n⨶ otimesas",
   "⨷ Otimes\n⨸ odiv\n⨹ triplus\n⨺ triminus\n⨻ tritime\n⨼ intprod iprod\n⨿ amalg\n⩀ capdot\n⩂ ncup\n⩃ ncap\n⩄ capand\n⩅ cupor",
   "⩆ cupcap\n⩇ capcup\n⩈ cupbrcap\n⩉ capbrcup\n⩊ cupcup\n⩋ capcap\n⩌ ccups\n⩍ ccaps\n⩐ ccupssm\n⩓ And\n⩔ Or\n⩕ andand",
   "⩖ oror\n⩗ orslope\n⩘ andslope\n⩚ andv\n⩛ orv\n⩜ andd\n⩝ ord\n⩟ wedbar\n⩦ sdote\n⩪ simdot\n⩭ congdot\n⩮ easter",
   "⩯ apacir\n⩰ apE\n⩱ eplus\n⩲ pluse\n⩳ Esim\n⩴ Colone\n⩵ Equal\n⩷ eDDot ddotseq\n⩸ equivDD\n⩹ ltcir\n⩺ gtcir\n⩻ ltquest",
   "⩼ gtquest\n⩽ les leqslant LessSlantEqual\n⩾ ges geqslant GreaterSlantEqual\n⩿ lesdot\n⪀ gesdot\n⪁ lesdoto\n⪂ gesdoto\n⪃ lesdotor\n⪄ gesdotol\n⪅ lap lessapprox\n⪆ gap gtrapprox\n⪇ lne lneq",
   "⪈ gne gneq\n⪉ lnap lnapprox\n⪊ gnap gnapprox\n⪋ lEg lesseqqgtr\n⪌ gEl gtreqqless\n⪍ lsime\n⪎ gsime\n⪏ lsimg\n⪐ gsiml\n⪑ lgE\n⪒ glE\n⪓ lesges",
   "⪔ gesles\n⪕ els eqslantless\n⪖ egs eqslantgtr\n⪗ elsdot\n⪘ egsdot\n⪙ el\n⪚ eg\n⪝ siml\n⪞ simg\n⪟ simlE\n⪠ simgE\n⪡ LessLess",
   "⪢ GreaterGreater\n⪤ glj\n⪥ gla\n⪦ ltcc\n⪧ gtcc\n⪨ lescc\n⪩ gescc\n⪪ smt\n⪫ lat\n⪬ smte\n⪭ late\n⪮ bumpE",
   "⪯ pre preceq PrecedesEqual\n⪰ sce succeq SucceedsEqual\n⪳ prE\n⪴ scE\n⪵ prnE precneqq\n⪶ scnE succneqq\n⪷ prap precapprox\n⪸ scap succapprox\n⪹ prnap precnapprox\n⪺ scnap succnapprox\n⪻ Pr\n⪼ Sc",
   "⪽ subdot\n⪾ supdot\n⪿ subplus\n⫀ supplus\n⫁ submult\n⫂ supmult\n⫃ subedot\n⫄ supedot\n⫅ subE subseteqq\n⫆ supE supseteqq\n⫇ subsim\n⫈ supsim",
   "⫋ subnE subsetneqq\n⫌ supnE supsetneqq\n⫏ csub\n⫐ csup\n⫑ csube\n⫒ csupe\n⫓ subsup\n⫔ supsub\n⫕ subsub\n⫖ supsup\n⫗ suphsub\n⫘ supdsub",
   "⫙ forkv\n⫚ topfork\n⫛ mlcp\n⫤ Dashv DoubleLeftTee\n⫦ Vdashl\n⫧ Barv\n⫨ vBar\n⫩ vBarv\n⫫ Vbar\n⫬ Not\n⫭ bNot\n⫮ rnmid",
   "⫯ cirmid\n⫰ midcir\n⫱ topcir\n⫲ nhpar\n⫳ parsim\n⫽ parsl\n≂̸ NotEqualTilde nesim\n∾̳ acE\n∩\ufe00 caps\n∪\ufe00 cups\n⊓\ufe00 sqcaps\n⊔\ufe00 sqcups",
   "≋̸ napid\n≎̸ nbump NotHumpDownHump\n≏̸ nbumpe NotHumpEqual\n≍⃒ nvap\n≐̸ nedot\n≡⃥ bnequiv\n=⃥ bne\n≪̸ NotLessLess nLtv\n≫̸ NotGreaterGreater nGtv\n≦̸ nlE nleqq\n≧̸ ngE ngeqq NotGreaterFullEqual\n≨\ufe00 lvertneqq lvnE",
   "≩\ufe00 gvertneqq gvnE\n≪⃒ nLt\n≫⃒ nGt\n⊂⃒ vnsub nsubset NotSubset\n⊃⃒ vnsup nsupset NotSuperset\n⊊\ufe00 varsubsetneq vsubne\n⊋\ufe00 varsupsetneq vsupne\n⊏̸ NotSquareSubset\n⊐̸ NotSquareSuperset\n⪯̸ NotPrecedesEqual npre npreceq\n⪰̸ NotSucceedsEqual nsce nsucceq\n⪡̸ NotNestedLessLess",
   "⪢̸ NotNestedGreaterGreater\n⩽̸ nleqslant nles NotLessSlantEqual\n⩾̸ ngeqslant nges NotGreaterSlantEqual\n⫅̸ nsubE nsubseteqq\n⫆̸ nsupE nsupseteqq\n⫋\ufe00 varsubsetneqq vsubnE\n⫌\ufe00 varsupsetneqq vsupnE\nfj fjlig"].foldl addRows m

private def hexVal (c : Char) : Nat :=
  if digit c then c.toNat - 48 else
  let l := lower c
  if 'a' ≤ l && l ≤ 'f' then l.toNat - 97 + 10 else 16

private def numEnd (a : Input) (base : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, i, n => (i, n)
  | f+1, i, n =>
    let d := hexVal (atC a i)
    if d < base then
      numEnd a base f (i+1) (if n < 0x110000 then n*base+d else 0x110000)
    else (i, n)

private def numValue (n : Nat) : String :=
  if n == 0 || n > 0x10FFFF || (n ≥ 0xD800 && n ≤ 0xDFFF) then "�"
  else if n ≥ 0x80 && n < 0xA0 then
    let c1 : Array Nat := #[
      0x20AC,0x81,0x201A,0x192,0x201E,0x2026,0x2020,0x2021,
      0x2C6,0x2030,0x160,0x2039,0x152,0x8D,0x17D,0x8F,
      0x90,0x2018,0x2019,0x201C,0x201D,0x2022,0x2013,0x2014,
      0x2DC,0x2122,0x161,0x203A,0x153,0x9D,0x17E,0x178]
    scalar (c1[n-0x80]?.getD n)
  else scalar n

private def legacyRef (a : Input) (attr : Bool) (j endPos : Nat) :
    Nat → Option (String × Nat)
  | 0 => none
  | n+1 =>
    let stop := j+n+1
    match legacy.get? (slice a j stop) with
    | some v =>
      let c := atC a stop
      if attr && stop < endPos && (alnum c || c == '=') then none else some (v, stop)
    | none => legacyRef a attr j endPos n

-- j points to the first scalar after '&'; endPos bounds the current value.
private def reference (a : Input) (attr : Bool) (j endPos : Nat) :
    Option (String × Nat) :=
  if j ≥ endPos then none else
  if atC a j == '#' then
    let hex := j+1 < endPos && lower (atC a (j+1)) == 'x'
    let k := j + (if hex then 2 else 1)
    let (stop, n) := numEnd a (if hex then 16 else 10) (endPos-k) k 0
    if stop == k then none else
      some (numValue n, if stop < endPos && atC a stop == ';' then stop+1 else stop)
  else
    -- No HTML name exceeds 32 ASCII alphanumerics; no legacy name exceeds six.
    let k := whileAt alnum a (min 32 (endPos-j)) j
    if k == j then none else
    match (if k < endPos && atC a k == ';' then named.get? (slice a j k) else none) with
    | some v => some (v, k+1)
    | none => legacyRef a attr j endPos (min 6 (k-j))

private def cookLoop (a : Input) (refs attr : Bool) (endPos : Nat) :
    Nat → Nat → String → String
  | 0, _, out => out
  | f+1, i, out =>
    if i ≥ endPos then out else
    let c := atC a i
    if refs && c == '&' then
      match reference a attr (i+1) endPos with
      | some (v,k) => cookLoop a refs attr endPos f k (out ++ v)
      | none => cookLoop a refs attr endPos f (i+1) (out.push c)
    else if c == '\r' then
      let k := if i+1 < endPos && atC a (i+1) == '\n' then i+2 else i+1
      cookLoop a refs attr endPos f k (out.push '\n')
    else cookLoop a refs attr endPos f (i+1) (out.push (if c.toNat == 0 then '�' else c))

private def cook (a : Input) (lo hi : Nat) (refs := true) (attr := false) : String :=
  cookLoop a refs attr hi (hi-lo) lo ""

private def hasSeq (a : Input) (foldCase : Bool) : List Char → Nat → Bool
  | [], _ => true
  | p :: ps, i =>
    i < a.size && (if foldCase then lower (atC a i) else atC a i) == p &&
      hasSeq a foldCase ps (i+1)

private def tagSep (c : Char) := space c || c == '/' || c == '>'

private def foldedName (a : Input) (i k : Nat) : String :=
  (slice a i k).map (fun c => if c.toNat == 0 then '�' else lower c)

-- Scan through '>' even for end tags (quoted '>' is not a delimiter).
-- The reverse accumulator keeps attribute order and repeated keys intact.
private def attrLoop (a : Input) (keep : Bool) :
    Nat → Nat → Attrs → Option (Nat × Bool × Attrs)
  | 0, _, _ => none
  | f+1, i, acc =>
    let j := spanEnd space a i
    if j ≥ a.size then none else
    let c := atC a j
    if c == '>' then some (j+1, false, acc.reverse)
    else if c == '/' then
      if atC a (j+1) == '>' then some (j+2, true, acc.reverse)
      else attrLoop a keep f (j+1) acc
    else
      -- A leading '=' starts a malformed name; any subsequent '=' ends it.
      let k := spanEnd (fun d => !(tagSep d || d == '=')) a (j+1)
      let key := if keep then foldedName a j k else ""
      let sep := spanEnd space a k
      if atC a sep != '=' then
        attrLoop a keep f sep (if keep then (key, "") :: acc else acc)
      else
        let v := spanEnd space a (sep+1)
        let q := atC a v
        if q == '"' || q == '\'' then
          let e := spanEnd (· != q) a (v+1)
          if e ≥ a.size then none else
            let xs := if keep then (key, cook a (v+1) e true true) :: acc else acc
            attrLoop a keep f (e+1) xs
        else
          -- In an unquoted value '/' is an ordinary character, not a close.
          let e := spanEnd (fun d => !space d && d != '>') a v
          let xs := if keep then (key, cook a v e true true) :: acc else acc
          attrLoop a keep f e xs

private def tag (a : Input) (i line : Nat) (closing : Bool) : Option (Tok × Nat) := do
  let j := i + (if closing then 2 else 1)
  let k := spanEnd (fun c => !tagSep c) a j
  let (stop, single, attrs) ← attrLoop a (!closing) (a.size-k+1) k []
  return ({ kind := if closing then .stop else .start, name := foldedName a j k,
            attrs, raw := slice a i stop, single := !closing && single, line }, stop)

private def markupAt (a : Input) (i : Nat) : Bool :=
  if atC a i != '<' then false else
  let c := atC a (i+1)
  letter c || c == '!' || c == '?' || (c == '/' && i+2 < a.size)

private def dataEnd (a : Input) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i => if markupAt a i then i else dataEnd a f (i+1)

private def textTok (a : Input) (i k line : Nat) (refs : Bool) : Tok :=
  { kind := .txt, value := cook a i k refs, raw := slice a i k, line }

private def findSeq (a : Input) (pat : List Char) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i => if hasSeq a false pat i then i else findSeq a pat f (i+1)

private def commentEnd (a : Input) : Nat → Nat → Nat × Nat
  | 0, i => (i, i)
  | f+1, i =>
    if atC a i == '-' && atC a (i+1) == '-' then
      if atC a (i+2) == '>' then (i, i+3)
      else if atC a (i+2) == '!' && atC a (i+3) == '>' then (i, i+4)
      else commentEnd a f (i+1)
    else commentEnd a f (i+1)

private def declaration (a : Input) (i line : Nat) : Tok × Nat :=
  let j := i+2
  if hasSeq a false "--".toList j then
    let lo := j+2
    let (k, e) := if atC a lo == '>' then (lo, lo+1)
      else if hasSeq a false "->".toList lo then (lo, lo+2)
      else commentEnd a (a.size-lo) lo
    ({ kind := .comment, value := slice a lo k, raw := slice a i e, line }, e)
  else if hasSeq a false "[CDATA[".toList j then
    let lo := j+7
    let k := findSeq a "]]>".toList (a.size-lo) lo
    let e := min a.size (k+3)
    ({ kind := .cdata, value := slice a lo k, raw := slice a i e, line }, e)
  else
    let k := spanEnd (· != '>') a j
    let e := min a.size (k+1)
    ({ kind := .directive, value := slice a j k, raw := slice a i e, line }, e)

private def instruction (a : Input) (i line : Nat) : Tok × Nat :=
  let j := i+2
  let k := spanEnd (· != '>') a j
  let e := min a.size (k+1)
  let hi := if j < k && k < a.size && atC a (k-1) == '?' then k-1 else k
  let mid := whileAt (fun c => !space c) a (hi-j) j
  let valStart := whileAt space a (hi-mid) mid
  ({ kind := .pi, name := slice a j mid, value := slice a valStart hi, raw := slice a i e, line }, e)

private def next (a : Input) (i line : Nat) : Option (Tok × Nat) :=
  if !markupAt a i then
    let e := dataEnd a (a.size-i-1) (i+1)
    some (textTok a i e line true, e)
  else if letter (atC a (i+1)) then tag a i line false
  else if atC a (i+1) == '!' then some (declaration a i line)
  else if atC a (i+1) == '?' then some (instruction a i line)
  else if letter (atC a (i+2)) then tag a i line true
  else
    -- A malformed end-tag opener (e.g. <//abc>) is a bogus comment.
    let k := spanEnd (· != '>') a (i+2)
    let e := min a.size (k+1)
    some ({ kind := .comment, value := slice a (i+2) k, raw := slice a i e, line }, e)

private inductive Mode where
  | data | raw | rcdata | script | plain
  deriving BEq

private def modeFor : String → Mode
  | "title" | "textarea" => .rcdata
  | "style" | "xmp" | "iframe" | "noembed" | "noframes" | "noscript" => .raw
  | "script" => .script
  | "plaintext" => .plain
  | _ => .data

-- The entire end-tag name plus a delimiter must match; </stylez> is text.
private def matchedName (a : Input) (name : List Char) (len j : Nat) : Bool :=
  hasSeq a true name j && tagSep (atC a (j+len))

private def rawEnd (a : Input) (name : List Char) (len : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i =>
    if atC a i == '<' && atC a (i+1) == '/' && matchedName a name len (i+2) then i
    else rawEnd a name len f (i+1)

private inductive ScriptState where
  | data | escaped | dbl
  deriving BEq

private def scriptEnd (a : Input) : Nat → Nat → ScriptState → Nat
  | 0, i, _ => i
  | f+1, i, st =>
    let c := atC a i
    if c == '<' && atC a (i+1) == '/' && matchedName a "script".toList 6 (i+2) then
      if st == .dbl then scriptEnd a f (i+1) .escaped else i
    else if c == '<' && st == .data && hasSeq a false "!--".toList (i+1) then
      scriptEnd a f (i+1) .escaped
    else if c == '<' && st == .escaped && matchedName a "script".toList 6 (i+1) then
      scriptEnd a f (i+1) .dbl
    else if c == '-' && st != .data && hasSeq a false "-->".toList i then
      scriptEnd a f (i+1) .data
    else scriptEnd a f (i+1) st

private def contentEnd (a : Input) (mode : Mode) (name : String) (i : Nat) : Nat :=
  match mode with
  | .data => i
  | .plain => a.size
  | .script => scriptEnd a (a.size-i) i .data
  | .raw | .rcdata =>
    let cs := name.toList
    rawEnd a cs cs.length (a.size-i) i

private def linesAfter (a : Input) : Nat → Nat → Nat → Nat
  | 0, _, ln => ln
  | f+1, i, ln =>
    let c := atC a i
    let inc := c == '\n' || (c == '\r' && atC a (i+1) != '\n')
    linesAfter a f (i+1) (if inc then ln+1 else ln)

private def collect (a : Input) : Nat → Nat → Nat → List Tok → List Tok
  | 0, _, _, acc => acc.reverse
  | f+1, i, ln, acc =>
    if i ≥ a.size then acc.reverse else
    match next a i ln with
    | none => acc.reverse -- EOF inside a tag: no tag token to emit
    | some (t, k) =>
      let acc := t :: acc
      let ln := linesAfter a (k-i) i ln
      let mode := if t.kind == .start && !t.single then modeFor t.name else .data
      let e := contentEnd a mode t.name k
      if e == k then collect a f k ln acc else
        let body := textTok a k e ln (mode == .rcdata)
        collect a f e (linesAfter a (e-k) k ln) (body :: acc)

/-- Tokenize without building a tree. Raw spelling is retained even for
    declarations, bogus comments, malformed attributes, and raw-text bodies. -/
def lex (s : String) : List Tok :=
  let a := s.toList.toArray
  collect a a.size 0 1 []

end Xq.HtmlLex
