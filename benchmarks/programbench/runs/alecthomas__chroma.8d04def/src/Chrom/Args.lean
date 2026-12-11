import Chrom.Types
namespace Chrom.Args

open Chrom.Types

-- Output for the deferred callbacks; the caller performs the path checks first.
-- The fixed help document has width-dependent breaks. Each paragraph carries
-- a small profile of (minimum available columns, break mask), widest first.
-- Bit i starts a new line after word i; labels and table alignment are separate.
-- This represents the actual layouts without one full help string per width.
private abbrev HelpText := String × List (Nat × Nat)

private def intro : HelpText := ("Chroma is a general purpose syntax highlighting library and corresponding command, for Go.", [(90,0), (82,1024), (73,512), (59,256), (55,128), (47,64), (38,544), (31,272), (27,1168), (24,1320), (20,680), (19,872), (16,874), (14,1898), (11,1914), (9,2042), (7,2045), (4,4093), (1,4095)])

private structure HelpBlock where
  heading : HelpText
  column : Nat
  rows : List (String × HelpText)

private def block0 : HelpBlock := {
  heading := ("Arguments:", [])
  column := 19
  rows := [
    ("  [<files> ...]", ("Files to highlight.", [(19,0), (8,2), (1,3)]))]
}

private def block1 : HelpBlock := {
  heading := ("Flags:", [])
  column := 27
  rows := [
    ("  -h, --help", ("Show context-sensitive help.", [(28,0), (22,2), (1,3)])),
    ("      --version", ("Show version.", [(13,0), (1,1)])),
    ("      --list", ("List lexers, styles and formatters.", [(35,0), (23,8), (19,4), (12,10), (10,11), (1,15)])),
    ("      --unbuffered", ("Do not buffer output.", [(21,0), (13,4), (6,6), (1,7)])),
    ("      --trace", ("Trace lexer states as they are traversed.", [(41,0), (30,32), (26,16), (21,8), (18,34), (14,18), (11,42), (9,43), (7,55), (1,63)])),
    ("      --check", ("Do not format, check for tokenisation errors instead.", [(53,0), (44,64), (37,32), (28,16), (23,72), (22,36), (20,40), (19,84), (15,52), (14,116), (9,118), (6,126), (1,127)])),
    ("      --filename=STRING", ("Filename to use for selecting a lexer when reading from stdin.", [(62,0), (55,512), (50,256), (42,128), (37,64), (31,32), (29,528), (22,136), (19,584), (18,292), (15,660), (12,681), (11,425), (10,985), (7,989), (6,1021), (1,1023)])),
    ("      --fail", ("Exit silently with status 1 if no specific lexer was found.", [(59,0), (52,512), (48,256), (42,128), (33,64), (30,32), (26,520), (25,264), (23,132), (18,580), (17,290), (16,146), (14,658), (13,714), (11,715), (9,719), (7,975), (4,1007), (1,1023)]))]
}

private def block2 : HelpBlock := {
  heading := ("Select lexer and style:", [(23,0), (16,4), (12,2), (9,5), (1,7)])
  column := 30
  rows := [
    ("  -l, --lexer=\"autodetect\"", ("Lexer to use when formatting or path to an XML file to load.", [(60,0), (54,2048), (51,1024), (46,512), (42,256), (39,128), (36,64), (31,32), (28,2064), (24,264), (21,136), (18,2120), (17,552), (15,2324), (14,554), (13,2330), (11,1178), (9,2650), (8,1370), (7,2909), (6,3965), (5,3967), (1,4095)])),
    ("  -s, --style=\"swapoff\"", ("Style to use for formatting or path to an XML file to load.", [(59,0), (53,2048), (50,1024), (45,512), (41,256), (38,128), (35,64), (30,32), (27,2064), (24,264), (21,136), (18,2120), (16,552), (14,2324), (13,2330), (11,1178), (9,2650), (8,1370), (7,2909), (6,3965), (5,3967), (1,4095)]))]
}

private def block3 : HelpBlock := {
  heading := ("Output format:", [(14,0), (1,1)])
  column := 32
  rows := [
    ("  -f, --formatter=\"terminal\"", ("Formatter to use.", [(17,0), (12,2), (7,1), (1,3)])),
    ("      --json", ("Convenience flag to use JSON formatter.", [(39,0), (28,16), (23,8), (19,4), (16,17), (15,9), (8,21), (6,27), (1,31)])),
    ("      --html", ("Convenience flag to use HTML formatter.", [(39,0), (28,16), (23,8), (19,4), (16,17), (15,9), (8,21), (6,27), (1,31)])),
    ("      --svg", ("Convenience flag to use SVG formatter.", [(38,0), (27,16), (23,8), (19,4), (15,17), (14,9), (7,21), (6,27), (1,31)]))]
}

private def block4 : HelpBlock := {
  heading := ("HTML formatter options:", [(23,0), (14,2), (1,3)])
  column := 36
  rows := [
    ("  --html-prefix=PREFIX", ("HTML CSS class prefix.", [(22,0), (14,4), (13,2), (8,6), (1,7)])),
    ("  --html-styles", ("Output HTML CSS styles.", [(23,0), (15,4), (11,2), (8,5), (1,7)])),
    ("  --html-all-styles", ("Output all HTML CSS styles, including redundant ones.", [(53,0), (47,64), (37,32), (27,16), (19,40), (15,52), (10,122), (8,125), (1,127)])),
    ("  --html-only", ("Output HTML fragment.", [(21,0), (11,2), (1,3)])),
    ("  --html-inline-styles", ("Output HTML with inline styles (no classes).", [(44,0), (34,32), (30,16), (23,8), (17,36), (16,20), (11,42), (10,45), (9,61), (1,63)])),
    ("  --html-tab-width=8", ("Set the HTML tab width.", [(23,0), (16,8), (12,4), (8,10), (7,14), (1,15)])),
    ("  --html-lines", ("Include line numbers in output.", [(31,0), (23,8), (20,4), (18,2), (12,10), (10,11), (1,15)])),
    ("  --html-lines-table", ("Split line numbers and code in a HTML table", [(43,0), (37,128), (32,64), (30,32), (27,16), (22,8), (18,132), (16,18), (14,138), (11,74), (10,150), (9,151), (7,175), (4,223), (1,255)])),
    ("  --html-lines-style=STRING", ("Style for line numbers.", [(23,0), (14,4), (13,2), (8,5), (1,7)])),
    ("  --html-highlight=N[:M][,...]", ("Highlight these lines.", [(22,0), (15,2), (12,1), (1,3)])),
    ("  --html-highlight-style=STRING", ("Style used for highlighting lines.", [(34,0), (27,8), (19,4), (14,12), (8,13), (1,15)])),
    ("  --html-base-line=1", ("Base line number.", [(17,0), (9,2), (1,3)])),
    ("  --html-prevent-surrounding-pre", ("Prevent the surrounding pre tag.", [(32,0), (27,8), (23,4), (20,2), (15,10), (11,6), (8,7), (1,15)])),
    ("  --html-linkable-lines", ("Make the line numbers linkable and be a link to themselves.", [(59,0), (47,512), (44,256), (39,128), (37,64), (34,32), (30,16), (25,520), (22,264), (21,136), (16,532), (12,554), (8,670), (7,703), (6,863), (4,959), (1,1023)]))]
}

private def wrapWords (mask : Nat) (line : String) (rev : List String) : List String → List String
  | [] => if line.isEmpty then rev.reverse else (line :: rev).reverse
  | word :: rest =>
    let line := if line.isEmpty then word else line ++ " " ++ word
    if mask % 2 == 0 then wrapWords (mask/2) line rev rest
    else wrapWords (mask/2) "" (line :: rev) rest

private def wrapHelp (width : Nat) (doc : HelpText) : List String :=
  let mask := ((doc.2.find? (fun b => b.1 ≤ width)).map Prod.snd).getD 0
  if mask == 0 then [doc.1] else wrapWords mask "" [] (doc.1.splitOn " ")

private def spaces (n : Nat) := String.ofList (List.replicate n ' ')

private def renderBlock (width proseWidth : Nat) (b : HelpBlock) : String :=
  -- The longest HTML option label moves above the description on narrow screens.
  let col := if b.column == 36 && width < 85 then 35 else b.column
  let pad := spaces col
  let items := b.rows.map fun (label, doc) =>
    let lead := if label.length + 4 > col then label ++ "\n" ++ pad
                else label ++ spaces (col - label.length)
    lead ++ ("\n" ++ pad).intercalate (wrapHelp (width - col) doc)
  "\n".intercalate (wrapHelp proseWidth b.heading ++ items)

-- Use the parsed COLUMNS value when valid, otherwise the terminal width, or 80.
-- Explicit zero uses default prose width but unwrapped table descriptions.
def helpAtColumns (columns : Int) : String :=
  let w := columns.toNat
  let prose := if columns == 0 then 80 else w
  let sections := [block0, block1, block2, block3, block4].map (renderBlock w prose)
  "\n\n".intercalate ("Usage: executable [<files> ...] [flags]" ::
    "\n".intercalate (wrapHelp prose intro) :: sections) ++ "\n"

def help : String := helpAtColumns 80

def version : String := "?-?-?\n"

private inductive Kind where
  | flag | text | integer | directory

private structure Param where
  name : String
  kind : Kind
  short : Option Char

-- Declaration order is visible in Kong's suggestions, including the hidden options.
private def params : List Param := [
  ⟨"help", .flag, some 'h'⟩,
  ⟨"version", .flag, none⟩,
  ⟨"profile", .text, none⟩,
  ⟨"list", .flag, none⟩,
  ⟨"unbuffered", .flag, none⟩,
  ⟨"trace", .flag, none⟩,
  ⟨"check", .flag, none⟩,
  ⟨"filename", .text, none⟩,
  ⟨"fail", .flag, none⟩,
  ⟨"xml", .directory, none⟩,
  ⟨"lexer", .text, some 'l'⟩,
  ⟨"style", .text, some 's'⟩,
  ⟨"formatter", .text, some 'f'⟩,
  ⟨"json", .flag, none⟩,
  ⟨"html", .flag, none⟩,
  ⟨"svg", .flag, none⟩,
  ⟨"html-prefix", .text, none⟩,
  ⟨"html-styles", .flag, none⟩,
  ⟨"html-all-styles", .flag, none⟩,
  ⟨"html-only", .flag, none⟩,
  ⟨"html-inline-styles", .flag, none⟩,
  ⟨"html-tab-width", .integer, none⟩,
  ⟨"html-lines", .flag, none⟩,
  ⟨"html-lines-table", .flag, none⟩,
  ⟨"html-lines-style", .text, none⟩,
  ⟨"html-highlight", .text, none⟩,
  ⟨"html-highlight-style", .text, none⟩,
  ⟨"html-base-line", .integer, none⟩,
  ⟨"html-prevent-surrounding-pre", .flag, none⟩,
  ⟨"html-linkable-lines", .flag, none⟩]

private def spellings : List String := params.flatMap fun p =>
  let long := "--" ++ p.name
  match p.short with
  | none => [long]
  | some c => [long, String.ofList ['-', c]]

def formatters : List String :=
  ["html", "json", "noop", "svg", "terminal", "terminal16", "terminal16m",
   "terminal256", "terminal8", "tokens"]

-- Compact Unicode tables for Go-style diagnostic text. The printable table is
-- alternating inclusive starts and exclusive ends (ASCII handled separately).
-- Each lowercase tuple is (inclusive start, inclusive end, stride, image of start).
-- Both tables were checked against the parser's quoted diagnostics.
private def printBounds0 : Array Nat :=
  #[161, 173, 174, 888, 890, 896, 900, 907, 908, 909, 910, 930,
    931, 1328, 1329, 1367, 1369, 1419, 1421, 1424, 1425, 1480, 1488, 1515,
    1519, 1525, 1542, 1564, 1565, 1757, 1758, 1806, 1808, 1867, 1869, 1970,
    1984, 2043, 2045, 2094, 2096, 2111, 2112, 2140, 2142, 2143, 2144, 2155]

private def printBounds1 : Array Nat :=
  #[2160, 2191, 2200, 2274, 2275, 2436, 2437, 2445, 2447, 2449, 2451, 2473,
    2474, 2481, 2482, 2483, 2486, 2490, 2492, 2501, 2503, 2505, 2507, 2511,
    2519, 2520, 2524, 2526, 2527, 2532, 2534, 2559, 2561, 2564, 2565, 2571,
    2575, 2577, 2579, 2601, 2602, 2609, 2610, 2612, 2613, 2615, 2616, 2618]

private def printBounds2 : Array Nat :=
  #[2620, 2621, 2622, 2627, 2631, 2633, 2635, 2638, 2641, 2642, 2649, 2653,
    2654, 2655, 2662, 2679, 2689, 2692, 2693, 2702, 2703, 2706, 2707, 2729,
    2730, 2737, 2738, 2740, 2741, 2746, 2748, 2758, 2759, 2762, 2763, 2766,
    2768, 2769, 2784, 2788, 2790, 2802, 2809, 2816, 2817, 2820, 2821, 2829]

private def printBounds3 : Array Nat :=
  #[2831, 2833, 2835, 2857, 2858, 2865, 2866, 2868, 2869, 2874, 2876, 2885,
    2887, 2889, 2891, 2894, 2901, 2904, 2908, 2910, 2911, 2916, 2918, 2936,
    2946, 2948, 2949, 2955, 2958, 2961, 2962, 2966, 2969, 2971, 2972, 2973,
    2974, 2976, 2979, 2981, 2984, 2987, 2990, 3002, 3006, 3011, 3014, 3017]

private def printBounds4 : Array Nat :=
  #[3018, 3022, 3024, 3025, 3031, 3032, 3046, 3067, 3072, 3085, 3086, 3089,
    3090, 3113, 3114, 3130, 3132, 3141, 3142, 3145, 3146, 3150, 3157, 3159,
    3160, 3163, 3165, 3166, 3168, 3172, 3174, 3184, 3191, 3213, 3214, 3217,
    3218, 3241, 3242, 3252, 3253, 3258, 3260, 3269, 3270, 3273, 3274, 3278]

private def printBounds5 : Array Nat :=
  #[3285, 3287, 3293, 3295, 3296, 3300, 3302, 3312, 3313, 3316, 3328, 3341,
    3342, 3345, 3346, 3397, 3398, 3401, 3402, 3408, 3412, 3428, 3430, 3456,
    3457, 3460, 3461, 3479, 3482, 3506, 3507, 3516, 3517, 3518, 3520, 3527,
    3530, 3531, 3535, 3541, 3542, 3543, 3544, 3552, 3558, 3568, 3570, 3573]

private def printBounds6 : Array Nat :=
  #[3585, 3643, 3647, 3676, 3713, 3715, 3716, 3717, 3718, 3723, 3724, 3748,
    3749, 3750, 3751, 3774, 3776, 3781, 3782, 3783, 3784, 3791, 3792, 3802,
    3804, 3808, 3840, 3912, 3913, 3949, 3953, 3992, 3993, 4029, 4030, 4045,
    4046, 4059, 4096, 4294, 4295, 4296, 4301, 4302, 4304, 4681, 4682, 4686]

private def printBounds7 : Array Nat :=
  #[4688, 4695, 4696, 4697, 4698, 4702, 4704, 4745, 4746, 4750, 4752, 4785,
    4786, 4790, 4792, 4799, 4800, 4801, 4802, 4806, 4808, 4823, 4824, 4881,
    4882, 4886, 4888, 4955, 4957, 4989, 4992, 5018, 5024, 5110, 5112, 5118,
    5120, 5760, 5761, 5789, 5792, 5881, 5888, 5910, 5919, 5943, 5952, 5972]

private def printBounds8 : Array Nat :=
  #[5984, 5997, 5998, 6001, 6002, 6004, 6016, 6110, 6112, 6122, 6128, 6138,
    6144, 6158, 6159, 6170, 6176, 6265, 6272, 6315, 6320, 6390, 6400, 6431,
    6432, 6444, 6448, 6460, 6464, 6465, 6468, 6510, 6512, 6517, 6528, 6572,
    6576, 6602, 6608, 6619, 6622, 6684, 6686, 6751, 6752, 6781, 6783, 6794]

private def printBounds9 : Array Nat :=
  #[6800, 6810, 6816, 6830, 6832, 6863, 6912, 6989, 6992, 7039, 7040, 7156,
    7164, 7224, 7227, 7242, 7245, 7305, 7312, 7355, 7357, 7368, 7376, 7419,
    7424, 7958, 7960, 7966, 7968, 8006, 8008, 8014, 8016, 8024, 8025, 8026,
    8027, 8028, 8029, 8030, 8031, 8062, 8064, 8117, 8118, 8133, 8134, 8148]

private def printBounds10 : Array Nat :=
  #[8150, 8156, 8157, 8176, 8178, 8181, 8182, 8191, 8208, 8232, 8240, 8287,
    8304, 8306, 8308, 8335, 8336, 8349, 8352, 8385, 8400, 8433, 8448, 8588,
    8592, 9255, 9280, 9291, 9312, 11124, 11126, 11158, 11159, 11508, 11513, 11558,
    11559, 11560, 11565, 11566, 11568, 11624, 11631, 11633, 11647, 11671, 11680, 11687]

private def printBounds11 : Array Nat :=
  #[11688, 11695, 11696, 11703, 11704, 11711, 11712, 11719, 11720, 11727, 11728, 11735,
    11736, 11743, 11744, 11870, 11904, 11930, 11931, 12020, 12032, 12246, 12272, 12284,
    12289, 12352, 12353, 12439, 12441, 12544, 12549, 12592, 12593, 12687, 12688, 12772,
    12784, 12831, 12832, 42125, 42128, 42183, 42192, 42540, 42560, 42744, 42752, 42955]

private def printBounds12 : Array Nat :=
  #[42960, 42962, 42963, 42964, 42965, 42970, 42994, 43053, 43056, 43066, 43072, 43128,
    43136, 43206, 43214, 43226, 43232, 43348, 43359, 43389, 43392, 43470, 43471, 43482,
    43486, 43519, 43520, 43575, 43584, 43598, 43600, 43610, 43612, 43715, 43739, 43767,
    43777, 43783, 43785, 43791, 43793, 43799, 43808, 43815, 43816, 43823, 43824, 43884]

private def printBounds13 : Array Nat :=
  #[43888, 44014, 44016, 44026, 44032, 55204, 55216, 55239, 55243, 55292, 63744, 64110,
    64112, 64218, 64256, 64263, 64275, 64280, 64285, 64311, 64312, 64317, 64318, 64319,
    64320, 64322, 64323, 64325, 64326, 64451, 64467, 64912, 64914, 64968, 64975, 64976,
    65008, 65050, 65056, 65107, 65108, 65127, 65128, 65132, 65136, 65141, 65142, 65277]

private def printBounds14 : Array Nat :=
  #[65281, 65471, 65474, 65480, 65482, 65488, 65490, 65496, 65498, 65501, 65504, 65511,
    65512, 65519, 65532, 65534, 65536, 65548, 65549, 65575, 65576, 65595, 65596, 65598,
    65599, 65614, 65616, 65630, 65664, 65787, 65792, 65795, 65799, 65844, 65847, 65935,
    65936, 65949, 65952, 65953, 66000, 66046, 66176, 66205, 66208, 66257, 66272, 66300]

private def printBounds15 : Array Nat :=
  #[66304, 66340, 66349, 66379, 66384, 66427, 66432, 66462, 66463, 66500, 66504, 66518,
    66560, 66718, 66720, 66730, 66736, 66772, 66776, 66812, 66816, 66856, 66864, 66916,
    66927, 66939, 66940, 66955, 66956, 66963, 66964, 66966, 66967, 66978, 66979, 66994,
    66995, 67002, 67003, 67005, 67072, 67383, 67392, 67414, 67424, 67432, 67456, 67462]

private def printBounds16 : Array Nat :=
  #[67463, 67505, 67506, 67515, 67584, 67590, 67592, 67593, 67594, 67638, 67639, 67641,
    67644, 67645, 67647, 67670, 67671, 67743, 67751, 67760, 67808, 67827, 67828, 67830,
    67835, 67868, 67871, 67898, 67903, 67904, 67968, 68024, 68028, 68048, 68050, 68100,
    68101, 68103, 68108, 68116, 68117, 68120, 68121, 68150, 68152, 68155, 68159, 68169]

private def printBounds17 : Array Nat :=
  #[68176, 68185, 68192, 68256, 68288, 68327, 68331, 68343, 68352, 68406, 68409, 68438,
    68440, 68467, 68472, 68498, 68505, 68509, 68521, 68528, 68608, 68681, 68736, 68787,
    68800, 68851, 68858, 68904, 68912, 68922, 69216, 69247, 69248, 69290, 69291, 69294,
    69296, 69298, 69373, 69416, 69424, 69466, 69488, 69514, 69552, 69580, 69600, 69623]

private def printBounds18 : Array Nat :=
  #[69632, 69710, 69714, 69750, 69759, 69821, 69822, 69827, 69840, 69865, 69872, 69882,
    69888, 69941, 69942, 69960, 69968, 70007, 70016, 70112, 70113, 70133, 70144, 70162,
    70163, 70210, 70272, 70279, 70280, 70281, 70282, 70286, 70287, 70302, 70303, 70314,
    70320, 70379, 70384, 70394, 70400, 70404, 70405, 70413, 70415, 70417, 70419, 70441]

private def printBounds19 : Array Nat :=
  #[70442, 70449, 70450, 70452, 70453, 70458, 70459, 70469, 70471, 70473, 70475, 70478,
    70480, 70481, 70487, 70488, 70493, 70500, 70502, 70509, 70512, 70517, 70656, 70748,
    70749, 70754, 70784, 70856, 70864, 70874, 71040, 71094, 71096, 71134, 71168, 71237,
    71248, 71258, 71264, 71277, 71296, 71354, 71360, 71370, 71424, 71451, 71453, 71468]

private def printBounds20 : Array Nat :=
  #[71472, 71495, 71680, 71740, 71840, 71923, 71935, 71943, 71945, 71946, 71948, 71956,
    71957, 71959, 71960, 71990, 71991, 71993, 71995, 72007, 72016, 72026, 72096, 72104,
    72106, 72152, 72154, 72165, 72192, 72264, 72272, 72355, 72368, 72441, 72448, 72458,
    72704, 72713, 72714, 72759, 72760, 72774, 72784, 72813, 72816, 72848, 72850, 72872]

private def printBounds21 : Array Nat :=
  #[72873, 72887, 72960, 72967, 72968, 72970, 72971, 73015, 73018, 73019, 73020, 73022,
    73023, 73032, 73040, 73050, 73056, 73062, 73063, 73065, 73066, 73103, 73104, 73106,
    73107, 73113, 73120, 73130, 73440, 73465, 73472, 73489, 73490, 73531, 73534, 73562,
    73648, 73649, 73664, 73714, 73727, 74650, 74752, 74863, 74864, 74869, 74880, 75076]

private def printBounds22 : Array Nat :=
  #[77712, 77811, 77824, 78896, 78912, 78934, 82944, 83527, 92160, 92729, 92736, 92767,
    92768, 92778, 92782, 92863, 92864, 92874, 92880, 92910, 92912, 92918, 92928, 92998,
    93008, 93018, 93019, 93026, 93027, 93048, 93053, 93072, 93760, 93851, 93952, 94027,
    94031, 94088, 94095, 94112, 94176, 94181, 94192, 94194, 94208, 100344, 100352, 101590]

private def printBounds23 : Array Nat :=
  #[101632, 101641, 110576, 110580, 110581, 110588, 110589, 110591, 110592, 110883, 110898, 110899,
    110928, 110931, 110933, 110934, 110948, 110952, 110960, 111356, 113664, 113771, 113776, 113789,
    113792, 113801, 113808, 113818, 113820, 113824, 118528, 118574, 118576, 118599, 118608, 118724,
    118784, 119030, 119040, 119079, 119081, 119155, 119163, 119275, 119296, 119366, 119488, 119508]

private def printBounds24 : Array Nat :=
  #[119520, 119540, 119552, 119639, 119648, 119673, 119808, 119893, 119894, 119965, 119966, 119968,
    119970, 119971, 119973, 119975, 119977, 119981, 119982, 119994, 119995, 119996, 119997, 120004,
    120005, 120070, 120071, 120075, 120077, 120085, 120086, 120093, 120094, 120122, 120123, 120127,
    120128, 120133, 120134, 120135, 120138, 120145, 120146, 120486, 120488, 120780, 120782, 121484]

private def printBounds25 : Array Nat :=
  #[121499, 121504, 121505, 121520, 122624, 122655, 122661, 122667, 122880, 122887, 122888, 122905,
    122907, 122914, 122915, 122917, 122918, 122923, 122928, 122990, 123023, 123024, 123136, 123181,
    123184, 123198, 123200, 123210, 123214, 123216, 123536, 123567, 123584, 123642, 123647, 123648,
    124112, 124154, 124896, 124903, 124904, 124908, 124909, 124911, 124912, 124927, 124928, 125125]

private def printBounds26 : Array Nat :=
  #[125127, 125143, 125184, 125260, 125264, 125274, 125278, 125280, 126065, 126133, 126209, 126270,
    126464, 126468, 126469, 126496, 126497, 126499, 126500, 126501, 126503, 126504, 126505, 126515,
    126516, 126520, 126521, 126522, 126523, 126524, 126530, 126531, 126535, 126536, 126537, 126538,
    126539, 126540, 126541, 126544, 126545, 126547, 126548, 126549, 126551, 126552, 126553, 126554]

private def printBounds27 : Array Nat :=
  #[126555, 126556, 126557, 126558, 126559, 126560, 126561, 126563, 126564, 126565, 126567, 126571,
    126572, 126579, 126580, 126584, 126585, 126589, 126590, 126591, 126592, 126602, 126603, 126620,
    126625, 126628, 126629, 126634, 126635, 126652, 126704, 126706, 126976, 127020, 127024, 127124,
    127136, 127151, 127153, 127168, 127169, 127184, 127185, 127222, 127232, 127406, 127462, 127491]

private def printBounds28 : Array Nat :=
  #[127504, 127548, 127552, 127561, 127568, 127570, 127584, 127590, 127744, 128728, 128732, 128749,
    128752, 128765, 128768, 128887, 128891, 128986, 128992, 129004, 129008, 129009, 129024, 129036,
    129040, 129096, 129104, 129114, 129120, 129160, 129168, 129198, 129200, 129202, 129280, 129620,
    129632, 129646, 129648, 129661, 129664, 129673, 129680, 129726, 129727, 129734, 129742, 129756]

private def printBounds29 : Array Nat :=
  #[129760, 129769, 129776, 129785, 129792, 129939, 129940, 129995, 130032, 130042, 131072, 173792,
    173824, 177978, 177984, 178206, 178208, 183970, 183984, 191457, 194560, 195102, 196608, 201547,
    201552, 205744, 917760, 918000]

private def printBounds : Array Nat :=
  printBounds0 ++ printBounds1 ++ printBounds2 ++ printBounds3 ++ printBounds4 ++ printBounds5 ++ printBounds6 ++ printBounds7 ++ printBounds8 ++ printBounds9 ++ printBounds10 ++ printBounds11 ++ printBounds12 ++ printBounds13 ++ printBounds14 ++ printBounds15 ++ printBounds16 ++ printBounds17 ++ printBounds18 ++ printBounds19 ++ printBounds20 ++ printBounds21 ++ printBounds22 ++ printBounds23 ++ printBounds24 ++ printBounds25 ++ printBounds26 ++ printBounds27 ++ printBounds28 ++ printBounds29

private def lowerRuns0 : Array (Nat × Nat × Nat × Nat) :=
  #[(192, 214, 1, 224), (216, 222, 1, 248), (256, 302, 2, 257),
    (304, 304, 1, 105), (306, 310, 2, 307), (313, 327, 2, 314),
    (330, 374, 2, 331), (376, 376, 1, 255), (377, 381, 2, 378),
    (385, 385, 1, 595), (386, 388, 2, 387), (390, 390, 1, 596)]

private def lowerRuns1 : Array (Nat × Nat × Nat × Nat) :=
  #[(391, 391, 1, 392), (393, 394, 1, 598), (395, 395, 1, 396),
    (398, 398, 1, 477), (399, 399, 1, 601), (400, 400, 1, 603),
    (401, 401, 1, 402), (403, 403, 1, 608), (404, 404, 1, 611),
    (406, 406, 1, 617), (407, 407, 1, 616), (408, 408, 1, 409)]

private def lowerRuns2 : Array (Nat × Nat × Nat × Nat) :=
  #[(412, 412, 1, 623), (413, 413, 1, 626), (415, 415, 1, 629),
    (416, 420, 2, 417), (422, 422, 1, 640), (423, 423, 1, 424),
    (425, 425, 1, 643), (428, 428, 1, 429), (430, 430, 1, 648),
    (431, 431, 1, 432), (433, 434, 1, 650), (435, 437, 2, 436)]

private def lowerRuns3 : Array (Nat × Nat × Nat × Nat) :=
  #[(439, 439, 1, 658), (440, 440, 1, 441), (444, 444, 1, 445),
    (452, 452, 1, 454), (453, 453, 1, 454), (455, 455, 1, 457),
    (456, 456, 1, 457), (458, 458, 1, 460), (459, 475, 2, 460),
    (478, 494, 2, 479), (497, 497, 1, 499), (498, 500, 2, 499)]

private def lowerRuns4 : Array (Nat × Nat × Nat × Nat) :=
  #[(502, 502, 1, 405), (503, 503, 1, 447), (504, 542, 2, 505),
    (544, 544, 1, 414), (546, 562, 2, 547), (570, 570, 1, 11365),
    (571, 571, 1, 572), (573, 573, 1, 410), (574, 574, 1, 11366),
    (577, 577, 1, 578), (579, 579, 1, 384), (580, 580, 1, 649)]

private def lowerRuns5 : Array (Nat × Nat × Nat × Nat) :=
  #[(581, 581, 1, 652), (582, 590, 2, 583), (880, 882, 2, 881),
    (886, 886, 1, 887), (895, 895, 1, 1011), (902, 902, 1, 940),
    (904, 906, 1, 941), (908, 908, 1, 972), (910, 911, 1, 973),
    (913, 929, 1, 945), (931, 939, 1, 963), (975, 975, 1, 983)]

private def lowerRuns6 : Array (Nat × Nat × Nat × Nat) :=
  #[(984, 1006, 2, 985), (1012, 1012, 1, 952), (1015, 1015, 1, 1016),
    (1017, 1017, 1, 1010), (1018, 1018, 1, 1019), (1021, 1023, 1, 891),
    (1024, 1039, 1, 1104), (1040, 1071, 1, 1072), (1120, 1152, 2, 1121),
    (1162, 1214, 2, 1163), (1216, 1216, 1, 1231), (1217, 1229, 2, 1218)]

private def lowerRuns7 : Array (Nat × Nat × Nat × Nat) :=
  #[(1232, 1326, 2, 1233), (1329, 1366, 1, 1377), (4256, 4293, 1, 11520),
    (4295, 4295, 1, 11559), (4301, 4301, 1, 11565), (5024, 5103, 1, 43888),
    (5104, 5109, 1, 5112), (7312, 7354, 1, 4304), (7357, 7359, 1, 4349),
    (7680, 7828, 2, 7681), (7838, 7838, 1, 223), (7840, 7934, 2, 7841)]

private def lowerRuns8 : Array (Nat × Nat × Nat × Nat) :=
  #[(7944, 7951, 1, 7936), (7960, 7965, 1, 7952), (7976, 7983, 1, 7968),
    (7992, 7999, 1, 7984), (8008, 8013, 1, 8000), (8025, 8031, 2, 8017),
    (8040, 8047, 1, 8032), (8072, 8079, 1, 8064), (8088, 8095, 1, 8080),
    (8104, 8111, 1, 8096), (8120, 8121, 1, 8112), (8122, 8123, 1, 8048)]

private def lowerRuns9 : Array (Nat × Nat × Nat × Nat) :=
  #[(8124, 8124, 1, 8115), (8136, 8139, 1, 8050), (8140, 8140, 1, 8131),
    (8152, 8153, 1, 8144), (8154, 8155, 1, 8054), (8168, 8169, 1, 8160),
    (8170, 8171, 1, 8058), (8172, 8172, 1, 8165), (8184, 8185, 1, 8056),
    (8186, 8187, 1, 8060), (8188, 8188, 1, 8179), (8486, 8486, 1, 969)]

private def lowerRuns10 : Array (Nat × Nat × Nat × Nat) :=
  #[(8490, 8490, 1, 107), (8491, 8491, 1, 229), (8498, 8498, 1, 8526),
    (8544, 8559, 1, 8560), (8579, 8579, 1, 8580), (9398, 9423, 1, 9424),
    (11264, 11311, 1, 11312), (11360, 11360, 1, 11361), (11362, 11362, 1, 619),
    (11363, 11363, 1, 7549), (11364, 11364, 1, 637), (11367, 11371, 2, 11368)]

private def lowerRuns11 : Array (Nat × Nat × Nat × Nat) :=
  #[(11373, 11373, 1, 593), (11374, 11374, 1, 625), (11375, 11375, 1, 592),
    (11376, 11376, 1, 594), (11378, 11378, 1, 11379), (11381, 11381, 1, 11382),
    (11390, 11391, 1, 575), (11392, 11490, 2, 11393), (11499, 11501, 2, 11500),
    (11506, 11506, 1, 11507), (42560, 42604, 2, 42561), (42624, 42650, 2, 42625)]

private def lowerRuns12 : Array (Nat × Nat × Nat × Nat) :=
  #[(42786, 42798, 2, 42787), (42802, 42862, 2, 42803), (42873, 42875, 2, 42874),
    (42877, 42877, 1, 7545), (42878, 42886, 2, 42879), (42891, 42891, 1, 42892),
    (42893, 42893, 1, 613), (42896, 42898, 2, 42897), (42902, 42920, 2, 42903),
    (42922, 42922, 1, 614), (42923, 42923, 1, 604), (42924, 42924, 1, 609)]

private def lowerRuns13 : Array (Nat × Nat × Nat × Nat) :=
  #[(42925, 42925, 1, 620), (42926, 42926, 1, 618), (42928, 42928, 1, 670),
    (42929, 42929, 1, 647), (42930, 42930, 1, 669), (42931, 42931, 1, 43859),
    (42932, 42946, 2, 42933), (42948, 42948, 1, 42900), (42949, 42949, 1, 642),
    (42950, 42950, 1, 7566), (42951, 42953, 2, 42952), (42960, 42960, 1, 42961)]

private def lowerRuns14 : Array (Nat × Nat × Nat × Nat) :=
  #[(42966, 42968, 2, 42967), (42997, 42997, 1, 42998), (65313, 65338, 1, 65345),
    (66560, 66599, 1, 66600), (66736, 66771, 1, 66776), (66928, 66938, 1, 66967),
    (66940, 66954, 1, 66979), (66956, 66962, 1, 66995), (66964, 66965, 1, 67003),
    (68736, 68786, 1, 68800), (71840, 71871, 1, 71872), (93760, 93791, 1, 93792)]

private def lowerRuns15 : Array (Nat × Nat × Nat × Nat) :=
  #[(125184, 125217, 1, 125218)]

private def lowerRuns : Array (Nat × Nat × Nat × Nat) :=
  lowerRuns0 ++ lowerRuns1 ++ lowerRuns2 ++ lowerRuns3 ++ lowerRuns4 ++ lowerRuns5 ++ lowerRuns6 ++ lowerRuns7 ++ lowerRuns8 ++ lowerRuns9 ++ lowerRuns10 ++ lowerRuns11 ++ lowerRuns12 ++ lowerRuns13 ++ lowerRuns14 ++ lowerRuns15

private def upperBound {α : Type} (n : Nat) (key : α → Nat) (a : Array α) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | depth+1, lo, hi =>
      if lo ≥ hi then lo else
        let mid := (lo + hi) / 2
        match a[mid]? with
        | some x => if key x ≤ n then go depth (mid+1) hi else go depth lo mid
        | none => lo
  go (a.size.log2 + 2) 0 a.size

private def lowerChar (c : Char) : Char :=
  let n := c.toNat
  if n < 128 then c.toLower else
    match upperBound n Prod.fst lowerRuns with
    | 0 => c
    | i+1 =>
      match lowerRuns[i]? with
      | some (a,b,step,toA) =>
        if n ≤ b && (n-a) % step == 0 then Char.ofNat (toA+n-a) else c
      | none => c

private def printable (n : Nat) : Bool :=
  if n < 160 then 32 ≤ n && n < 127 else (upperBound n id printBounds) % 2 == 1

private def hexDigit (v : Nat) : Char :=
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def hexFixed : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | k+1, n, acc => hexFixed k (n / 16) (hexDigit (n % 16) :: acc)

-- Go-style quoted text as used in flag diagnostics. Keep printable glyphs literal.
private def escapedChar (c : Char) : String :=
  match c.toNat with
  | 7 => "\\a"
  | 8 => "\\b"
  | 9 => "\\t"
  | 10 => "\\n"
  | 11 => "\\v"
  | 12 => "\\f"
  | 13 => "\\r"
  | 34 => "\\\""
  | 92 => "\\\\"
  | n =>
    if n < 32 || n == 127 then "\\x" ++ String.ofList (hexFixed 2 n [])
    else if !printable n then
      (if n < 65536 then "\\u" else "\\U") ++
        String.ofList (hexFixed (if n < 65536 then 4 else 8) n [])
    else String.singleton c

private def quote (s : String) : String :=
  (s.toList.foldl (fun acc c => acc ++ escapedChar c) "\"") ++ "\""

-- Levenshtein distance <= 2, considered alongside a literal prefix match.
-- Strip common prefixes before each bounded branching step.
private def skipEqual : List Char → List Char → List Char × List Char
  | x::xs, y::ys =>
    if x == y then skipEqual xs ys else (x :: xs, y :: ys)
  | xs, ys => (xs, ys)

private def near : Nat → List Char → List Char → Bool
  | 0, xs, ys => xs == ys
  | n+1, xs, ys =>
    match skipEqual xs ys with
    | ([], rest) | (rest, []) => rest.length ≤ n + 1
    | (x::xt, y::yt) => near n xt yt || near n xt (y::yt) || near n (x::xt) yt

private def unknown (key : String) : String :=
  let chars := key.toList
  let candidates := spellings.filter fun s =>
    s.startsWith key || (key.length ≤ s.length + 2 && near 2 chars s.toList)
  let base := "unknown flag " ++ key
  match candidates with
  | [] => base
  | [one] => base ++ ", did you mean " ++ quote one ++ "?"
  | many => base ++ ", did you mean one of " ++ ", ".intercalate (many.map quote) ++ "?"

private def digitValue (c : Char) : Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 70 then n - 55
  else if 97 ≤ n && n ≤ 102 then n - 87
  else 16

private def digits (base limit : Nat) : List Char → Nat → Bool → Option Nat
  | [], n, prev => if prev then some n else none
  | c::cs, n, prev =>
    if c == '_' then
      if prev then digits base limit cs n false else none
    else
      let d := digitValue c
      let next := n * base + d
      if d < base && next ≤ limit then digits base limit cs next true else none

-- strconv.ParseInt(input, 0, 64): base prefixes, Go integer-literal underscores
-- and signed bounds. Values in Opts.values are canonical signed decimals.
private def intValue (s : String) : Option String := do
  let (neg, raw) := match s.toList with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | cs => (false, cs)
  let bound := if neg then 9223372036854775808 else 9223372036854775807
  let n ← match raw with
    | '0' :: p :: cs =>
      let b := match p with
        | 'b' | 'B' => 2
        | 'o' | 'O' => 8
        | 'x' | 'X' => 16
        | _ => 0
      if b == 0 then digits 8 bound (p::cs) 0 true
      else if cs.isEmpty then none else digits b bound cs 0 true
    | cs => digits 10 bound cs 0 false
  return (if neg && n != 0 then "-" else "") ++ toString n

private def setFlag (o : Opts) (key : String) (enabled : Bool) : Opts :=
  if key == "help" || key == "version" then
    -- Both are presence callbacks (even --help=false). Only the first runs.
    if o.has "help" || o.has "version" then o else {o with flags := key :: o.flags}
  else
    let rest := o.flags.filter (· != key)
    {o with flags := if enabled then key :: rest else rest}

private def setValue (o : Opts) (key value : String) : Opts :=
  let o := {o with values := (key, value) :: o.values.filter (fun e => e.1 != key)}
  match key with
  | "lexer" => {o with lexer := value}
  | "style" => {o with style := value}
  | "filename" => {o with filename := value}
  | "formatter" => {o with formatter := value}
  | _ => o

private inductive FilePhase where
  | unused | reading | closed

private structure Cursor where
  opts : Opts := {}
  pathRev : List (String × String) := []
  pending : Option Param := none
  literals : Bool := false
  phase : FilePhase := .unused

private def boolParam (s : Cursor) (p : Param) (value : String) : Except String Cursor :=
  let v := String.ofList (value.toList.map lowerChar)
  match v with
  | "true" | "1" | "yes" => .ok {s with opts := setFlag s.opts p.name true}
  | "false" | "0" | "no" => .ok {s with opts := setFlag s.opts p.name false}
  | _ => .error ("--" ++ p.name ++ ": bool value must be true, 1, yes, false, 0 or no but got " ++ quote v)

private def decodeValue (s : Cursor) (p : Param) (v : String) : Except String Cursor :=
  match p.kind with
  | .flag => boolParam s p v
  | .integer =>
    match intValue v with
    | some i => .ok {s with opts := setValue s.opts p.name i}
    | none => .error ("--" ++ p.name ++ ": expected a valid 64 bit int but got " ++ quote v)
  | .text => .ok {s with opts := setValue s.opts p.name v}
  | .directory =>
    -- The directory-valued option resolves its first occurrence.
    if (s.opts.values.lookup p.name).isSome then .ok s else
      .ok {s with opts := setValue s.opts p.name v, pathRev := (p.name, v) :: s.pathRev}

private def readFlag (s : Cursor) (p : Param) : Option String → Except String Cursor
  | some value => decodeValue s p value
  | none =>
    match p.kind with
    | .flag => .ok {s with opts := setFlag s.opts p.name true}
    | _ => .ok {s with pending := some p}

private def parseLong (s : Cursor) (raw : String) : Except String Cursor :=
  let parts := (String.ofList (raw.toList.drop 2)).splitOn "="
  let key := parts.headD ""
  match params.find? (fun p => p.name == key) with
  | none => .error (unknown ("--" ++ key))
  | some p =>
    let vs := parts.drop 1
    readFlag s p (if vs.isEmpty then none else some ("=".intercalate vs))

private def parseShort (s : Cursor) : List Char → Except String Cursor
  | [] => .ok s
  | c::cs =>
    match params.find? (fun p => p.short == some c) with
    | none => .error (unknown (String.ofList ['-', c]))
    | some p =>
      match p.kind with
      | .flag => parseShort {s with opts := setFlag s.opts p.name true} cs
      | _ => readFlag s p (if cs.isEmpty then none else some (String.ofList cs))

private def flagLike (s : String) : Bool := s != "-" && s.startsWith "-"

private def expectedValue (p : Param) (bad : Option String) : String :=
  let key := "--" ++ p.name
  let typ := match p.kind with
    | .flag => "bool" | .text => "string" | .integer => "int" | .directory => "file"
  let intro := key ++ ": expected " ++ typ ++ " value but got "
  match bad with
  | none => intro ++ "\"EOL\" (<EOL>)"
  | some v =>
    let cls := if v.startsWith "--" then "long" else "short"
    intro ++ quote v ++ " (" ++ cls ++ " flag); perhaps try " ++ key ++ "=" ++ quote v ++ "?"

private def acceptFile (s : Cursor) (arg : String) : Except String Cursor :=
  match s.phase with
  | .closed => .error ("unexpected argument " ++ arg)
  | _ => .ok {s with phase := .reading, pathRev := ("files", arg) :: s.pathRev}

private def advance (s : Cursor) (arg : String) : Except String Cursor :=
  match s.pending with
  | some p =>
    if flagLike arg then .error (expectedValue p (some arg))
    else decodeValue {s with pending := none} p arg
  | none =>
    if s.literals || !flagLike arg then acceptFile s arg
    else
      let s := match s.phase with | .reading => {s with phase := .closed} | _ => s
      if arg == "--" then .ok {s with literals := true}
      else if arg.startsWith "--" then parseLong s arg
      else parseShort s (arg.toList.drop 1)

abbrev Exit := UInt32 × String × String
abbrev Result := Except Exit Opts
abbrev PathPlan := List (String × String)

def plannedFiles (paths : PathPlan) : List String :=
  paths.filterMap (fun (k, v) => if k == "files" then some v else none)

private def failure (msg : String) : Result := .error (80, "", "executable: error: " ++ msg ++ "\n")

private def validate (o : Opts) : Result :=
  if o.has "help" || o.has "version" || formatters.contains o.formatter then .ok o
  else failure ("--formatter must be one of " ++ ",".intercalate (formatters.map quote) ++
                " but got " ++ quote o.formatter)

private def finish (s : Cursor) (paths : PathPlan) : Result :=
  match s.pending with
  | some p => failure (expectedValue p none)
  | none =>
    let o := s.opts
    validate {o with files := plannedFiles paths, flags := o.flags.reverse, values := o.values.reverse}

private def scan (s : Cursor) : List String → List (String × String) × Result
  | [] =>
    let paths := s.pathRev.reverse
    (paths, finish s paths)
  | x::xs =>
    match advance s x with
    | .ok next => scan next xs
    | .error msg => (s.pathRev.reverse, failure msg)

-- Ordered filesystem observations up to the first parse error. A "files" entry
-- requires a non-directory (except "-" skips the stat); "xml" requires a directory.
-- Check these before using the result, including on errors and help/version.
def parseWithPaths (args : List String) : List (String × String) × Result := scan {} args

def parseWithFiles (args : List String) : List String × Result :=
  let (paths, result) := parseWithPaths args
  (plannedFiles paths, result)

def parse (args : List String) : Except (UInt32 × String × String) Opts :=
  (parseWithPaths args).2

-- Independent interface invariants: failures use the command-line error channel;
-- successes expose precisely the positional files in the ordered validation plan.
-- A normal (non-callback) success can never smuggle an unknown formatter to the app.
def ResultLaw (paths : PathPlan) : Result → Prop
  | .ok o => o.files = plannedFiles paths ∧
      (o.has "help" || o.has "version" || formatters.contains o.formatter) = true
  | .error (rc, out, err) => rc = 80 ∧ out = "" ∧
      ∃ reason : String, err = "executable: error: " ++ reason ++ "\n"

private theorem failure_law (paths : PathPlan) (msg : String) :
    ResultLaw paths (failure msg) :=
  ⟨rfl, rfl, msg, rfl⟩

private theorem validate_law (paths : PathPlan) (o : Opts) (h : o.files = plannedFiles paths) :
    ResultLaw paths (validate o) := by
  unfold validate
  split
  · exact ⟨h, by assumption⟩
  · exact failure_law _ _

private theorem finish_law (s : Cursor) (paths : PathPlan) : ResultLaw paths (finish s paths) := by
  unfold finish
  cases s.pending with
  | none => exact validate_law _ _ rfl
  | some _ => exact failure_law _ _

private theorem scan_law (args : List String) (s : Cursor) :
    ResultLaw (scan s args).1 (scan s args).2 := by
  induction args generalizing s with
  | nil => exact finish_law s s.pathRev.reverse
  | cons a rest ih =>
    unfold scan
    cases h : advance s a with
    | error msg => exact failure_law _ _
    | ok next => exact ih next

theorem parse_law (args : List String) :
    ResultLaw (parseWithPaths args).1 (parse args) := scan_law args {}

theorem filesView_agrees (args : List String) : (parseWithFiles args).2 = parse args := rfl

end Chrom.Args

