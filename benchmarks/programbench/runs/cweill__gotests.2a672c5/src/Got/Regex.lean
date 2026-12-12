import Std
namespace Got.Regex

private abbrev Cs := List Char
private abbrev Pred := Char → Bool
-- A matcher maps possible input offsets to all reachable output offsets.
private abbrev M := Array Char → List Nat → List Nat
private def eps : M := fun _ ps => ps
private def seqM (a b : M) : M := fun s ps => b s (a s ps)
private def alt (a b : M) : M := fun s ps => (a s ps ++ b s ps).eraseDups
private def test (p : Array Char → Nat → Bool) : M := fun s ps => ps.filter (p s)
private def eat (p : Pred) : M := fun s ps =>
  ps.filterMap fun n => if s[n]?.any p then some (n+1) else none

-- Expand just the newly reached positions, including for nullable subexpressions.
private def more (a : M) (s : Array Char) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen | _, [], seen => seen
  | k+1, front, seen =>
    let new := (a s front).filter fun n => !seen.contains n
    if new.isEmpty then seen else more a s k new (new ++ seen)

private def repeatM (a : M) (lo : Nat) (hi : Option Nat) : M := fun s ps => Id.run do
  let mut xs := ps
  for _ in [:lo] do
    let ys := a s xs
    if ys.isEmpty || ys == xs then return ys
    xs := ys
  return more a s ((hi.map (· - lo)).getD s.size) xs xs

private def err {α : Type} (msg expr : String) : Except String α :=
  .error ("error parsing regexp: " ++ msg ++ ": `" ++ expr ++ "`")

private def span (s t : Cs) := String.ofList (s.take (s.length - t.length))
private def split (s stop : Cs) : String × Cs := Id.run do
  let mut t := s
  for _ in s do
    if t.take stop.length == stop then break
    t := t.drop 1
  return (span s t, t)

private def word (c : Char) := c.isAlphanum || c == '_'
private def space (c : Char) := " \t\n\r\x0c".toList.contains c
-- Unicode simple case groups. Aa-Z encodes pairs Aa through Zz; adjacent
-- starts (e.g. Āā-Į) alternate upper/lower code points. Other groups are explicit.
private def folds : Std.HashMap Char Cs := Id.run do
  let data :=
    "Aa-J Ll-R Tt-Z Àà-Ä Ææ-Ö Øø-Þ Āā-Į Ĳĳ-Ķ Ĺĺ-Ň Ŋŋ-Ŷ Źź-Ž Ƃƃ-Ƅ Ɖɖ-Ɗ Ơơ-Ƥ Ʊʊ-Ʋ Ƴƴ-Ƶ Ǎǎ-Ǜ Ǟǟ-Ǯ Ǹǹ-Ȟ Ȣȣ-Ȳ Ɇɇ-Ɏ Ͱͱ-Ͳ Έέ-Ί Ύύ-Ώ Γγ-Δ Ζζ-Η " ++
    "Νν-Ο Ττ-Υ Χχ-Ψ Ϊϊ-Ϋ Ϙϙ-Ϯ Ͻͻ-Ͽ Ѐѐ-Џ Аа-Б Ее-Н Пп-Р Уу-Щ Ыы-Я Ѥѥ-Ҁ Ҋҋ-Ҿ Ӂӂ-Ӎ Ӑӑ-Ԯ Աա-Ֆ Ⴀⴀ-Ⴥ Ꭰꭰ-Ꮿ Ᏸᏸ-Ᏽ Აა-Ჺ Ჽჽ-Ჿ Ḁḁ-Ṟ Ṣṣ-Ẕ Ạạ-Ỿ Ἀἀ-Ἇ " ++
    "Ἐἐ-Ἕ Ἠἠ-Ἧ Ἰἰ-Ἷ Ὀὀ-Ὅ Ὠὠ-Ὧ Ᾰᾰ-Ᾱ Ὰὰ-Ά Ὲὲ-Ή Ῐῐ-Ῑ Ὶὶ-Ί Ῠῠ-Ῡ Ὺὺ-Ύ Ὸὸ-Ό Ὼὼ-Ώ Ⰰⰰ-Ⱟ Ⱨⱨ-Ⱬ Ȿȿ-Ɀ Ⲁⲁ-Ⳣ Ⳬⳬ-Ⳮ Ꙁꙁ-Ꙉ Ꙍꙍ-Ꙭ Ꚁꚁ-Ꚛ Ꜣꜣ-Ꜯ Ꜳꜳ-Ꝯ Ꝺꝺ-Ꝼ Ꝿꝿ-Ꞇ " ++
    "Ꞑꞑ-Ꞓ Ꞗꞗ-Ꞩ Ꞵꞵ-Ꟃ Ꟈꟈ-Ꟊ Ꟍꟍ-Ꟛ Ａａ-Ｚ 𐐀𐐨-𐐧 𐒰𐓘-𐓓 𐕰𐖗-𐕺 𐕼𐖣-𐖊 𐖌𐖳-𐖒 𐖔𐖻-𐖕 𐲀𐳀-𐲲 𐵐𐵰-𐵥 𑢠𑣀-𑢿 𖹀𖹠-𖹟 𖺠𖺻-𖺸 𞤀𞤢-𞤡 Ÿÿ Ɓɓ Ɔɔ Ƈƈ Ƌƌ Ǝǝ Əə Ɛɛ Ƒƒ Ɠɠ Ɣɣ Ɩɩ Ɨɨ Ƙ" ++
    "ƙ Ɯɯ Ɲɲ Ɵɵ Ʀʀ Ƨƨ Ʃʃ Ƭƭ Ʈʈ Ưư Ʒʒ Ƹƹ Ƽƽ Ǵǵ Ƕƕ Ƿƿ Ƞƞ Ⱥⱥ Ȼȼ Ƚƚ Ⱦⱦ Ɂɂ Ƀƀ Ʉʉ Ʌʌ Ͷͷ Ϳϳ Άά Όό Αα Λλ Ϗϗ Ϸϸ Ϲϲ Ϻϻ Гг Ѡѡ Ӏӏ Ⴧⴧ Ⴭⴭ Ᲊᲊ ẞß Ὑὑ Ὓὓ" ++
    " Ὕὕ Ὗὗ Ῥῥ Ⅎⅎ Ↄↄ Ⱡⱡ Ɫɫ Ᵽᵽ Ɽɽ Ɑɑ Ɱɱ Ɐɐ Ɒɒ Ⱳⱳ Ⱶⱶ Ⳳⳳ Ᵹᵹ Ꞌꞌ Ɥɥ Ɦɦ Ɜɜ Ɡɡ Ɬɬ Ɪɪ Ʞʞ Ʇʇ Ʝʝ Ꭓꭓ Ꞔꞔ Ʂʂ Ᶎᶎ Ɤɤ Ƛƛ Ꟶꟶ KkK Ssſ µμΜ ÅåÅ Ǆǆǅ Ǉǉǈ Ǌǌǋ" ++
    " Ǳǳǲ ͅιΙι Ββϐ Εεϵ Θθϑϴ Κκϰ Ππϖ Ρρϱ Σσς Φφϕ ΩωΩ Ввᲀ Ддᲁ Ооᲂ Ссᲃ Ттᲄᲅ Ъъᲆ Ѣѣᲇ ᲈꙋꙊ Ṡṡẛ ᾀᾈ ᾁᾉ ᾂᾊ ᾃᾋ ᾄᾌ ᾅᾍ ᾆᾎ ᾇᾏ ᾐᾘ ᾑᾙ ᾒᾚ ᾓᾛ ᾔᾜ ᾕᾝ ᾖᾞ ᾗ" ++
    "ᾟ ᾠᾨ ᾡᾩ ᾢᾪ ᾣᾫ ᾤᾬ ᾥᾭ ᾦᾮ ᾧᾯ ᾳᾼ ῃῌ ῳῼ Ⅰⅰ Ⅱⅱ Ⅲⅲ Ⅳⅳ Ⅴⅴ Ⅵⅵ Ⅶⅶ Ⅷⅷ Ⅸⅸ Ⅹⅹ Ⅺⅺ Ⅻⅻ Ⅼⅼ Ⅽⅽ Ⅾⅾ Ⅿⅿ Ⓐⓐ Ⓑⓑ Ⓒⓒ Ⓓⓓ Ⓔⓔ Ⓕⓕ Ⓖⓖ Ⓗⓗ Ⓘⓘ Ⓙⓙ Ⓚⓚ Ⓛⓛ Ⓜⓜ Ⓝⓝ Ⓞⓞ Ⓟⓟ" ++
    " Ⓠⓠ Ⓡⓡ Ⓢⓢ Ⓣⓣ Ⓤⓤ Ⓥⓥ Ⓦⓦ Ⓧⓧ Ⓨⓨ Ⓩⓩ"
  let mut m : Std.HashMap Char Cs := {}
  for group in data.splitOn " " do
    match group.toList with
    | [a,b,'-',z] =>
      let step := if b.toNat == a.toNat + 1 then 2 else 1
      for i in [:(z.toNat-a.toNat)/step+1] do
        let j := i*step
        let x := Char.ofNat (a.toNat+j)
        let y := Char.ofNat (b.toNat+j)
        m := (m.insert x [y]).insert y [x]
    | xs => for x in xs do m := m.insert x xs
  return m

-- Generated Unicode ranges for identifier categories and common scripts.
-- A hyphen denotes an inclusive interval, a colon an interval with stride two.
private def properties : List (String × String) :=
  [("Lu", "A-ZÀ-ÖØ-ÞĀ:ĶĹ:ŇŊ:ŸŹ:ŽƁƂƄƆƇƉƊƋƎ-ƑƓƔƖ-ƘƜƝƟƠƢ:ƦƧƩƬƮƯƱƲƳƵƷƸƼǄǇǊǍ:ǛǞ:ǮǱǴǶǷǸǺ:ȲȺȻȽȾɁɃɄ-ɆɈ:ɎͰͲͶͿΆΈΉΊΌΎΏΑΒ-ΡΣ-ΫϏϒ-ϔϘ:ϮϴϷϹϺϽ-ЯѠ:ҀҊ:ӀӁ:ӍӐ:ԮԱ" ++
     "-ՖႠ-ჅჇჍᎠ-ᏵᲉᲐ-ᲺᲽ-ᲿḀ:Ẕẞ:ỾἈ-ἏἘ-ἝἨ-ἯἸ-ἿὈ-ὍὙ:ὟὨ-ὯᾸ-ΆῈ-ΉῘ-ΊῨ-ῬῸ-Ώℂℇℋ-ℍℐ-ℒℕℙ-ℝℤ:KÅ-ℭℰ-ℳℾℿⅅↃⰀ-ⰯⱠⱢⱣⱤⱧ:ⱭⱮ-ⱰⱲⱵⱾ-ⲀⲂ:ⳢⳫⳭⳲꙀ:ꙬꚀ:ꚚꜢ:ꜮꜲ:ꝮꝹ:ꝽꝾ:ꞆꞋꞍꞐꞒ" ++
     "Ꞗ:ꞪꞫ-ꞮꞰ-ꞴꞶ:ꟄꟅ-ꟇꟉꟋꟌ:ꟜꟵＡ-Ｚ𐐀-𐐧𐒰-𐓓𐕰-𐕺𐕼-𐖊𐖌-𐖒𐖔𐖕𐲀-𐲲𐵐-𐵥𑢠-𑢿𖹀-𖹟𖺠-𖺸𝐀-𝐙𝐴-𝑍𝑨-𝒁𝒜𝒞𝒟𝒢𝒥𝒦𝒩-𝒬𝒮-𝒵𝓐-𝓩𝔄𝔅𝔇-𝔊𝔍-𝔔𝔖-𝔜𝔸𝔹𝔻-𝔾𝕀-𝕄𝕆𝕊-𝕐𝕬-𝖅𝖠-𝖹𝗔-𝗭𝘈-𝘡𝘼-𝙕𝙰-𝚉𝚨-𝛀𝛢-𝛺𝜜-𝜴" ++
     "𝝖-𝝮𝞐-𝞨𝟊𞤀-𞤡"),
   ("Ll", "a-zµß-öø-ÿā:ķĸ:ňŉ:ŷź:žſƀƃƅƈƌƍƒƕƙ-ƛƞơ:ƥƨƪƫƭưƴƶƹƺƽ-ƿǆǉǌ:ǜǝ:ǯǰǳǵǹ:ȳȴ-ȹȼȿɀɂɇ:ɏɐ-ʓʖ-ʯͱͳͷͻ-ͽΐά-ώϐϑϕ-ϗϙ:ϯϰ-ϳϵϸϻϼа-џѡ:ҁҋ:ҿӂ:ӎӏ:ԯՠ-ֈა-ჺჽ-ჿᏸ" ++
     "-ᏽᲀ-ᲈᲊᴀ-ᴫᵫ-ᵷᵹ-ᶚḁ:ẕẖ-ẝẟ:ỿἀ-ἇἐ-ἕἠ-ἧἰ-ἷὀ-ὅὐ-ὗὠ-ὧὰ-ώᾀ-ᾇᾐ-ᾗᾠ-ᾧᾰ-ᾴᾶᾷιῂ-ῄῆῇῐ-ΐῖῗῠ-ῧῲ-ῴῶῷℊℎℏℓℯℴℹℼℽⅆ-ⅉⅎↄⰰ-ⱟⱡⱥⱦⱨ:ⱬⱱⱳⱴⱶⱷ-ⱻⲁ:ⳣⳤⳬⳮⳳⴀ-ⴥⴧⴭꙁ:ꙭꚁ:ꚛꜣ" ++
     ":ꜯꜰꜱꜳ:ꝱꝲ-ꝸꝺꝼꝿ:ꞇꞌꞎꞑꞓꞔꞕꞗ:ꞩꞯꞵ:ꟃꟈꟊꟍ:ꟛꟶꟺꬰ-ꭚꭠ-ꭨꭰ-ꮿﬀ-ﬆﬓ-ﬗａ-ｚ𐐨-𐑏𐓘-𐓻𐖗-𐖡𐖣-𐖱𐖳-𐖹𐖻𐖼𐳀-𐳲𐵰-𐶅𑣀-𑣟𖹠-𖹿𖺻-𖻓𝐚-𝐳𝑎-𝑔𝑖-𝑧𝒂-𝒛𝒶-𝒹𝒻𝒽𝒾-𝓃𝓅-𝓏𝓪-𝔃𝔞-𝔷𝕒-𝕫𝖆-𝖟𝖺-𝗓𝗮-𝘇𝘢-𝘻𝙖" ++
     "-𝙯𝚊-𝚥𝛂-𝛚𝛜-𝛡𝛼-𝜔𝜖-𝜛𝜶-𝝎𝝐-𝝕𝝰-𝞈𝞊-𝞏𝞪-𝟂𝟄-𝟉𝟋𝼀-𝼉𝼋-𝼞𝼥-𝼪𞤢-𞥃"),
   ("Lt", "ǅǈǋǲᾈ-ᾏᾘ-ᾟᾨ-ᾯᾼῌῼ"),
   ("Lm", "ʰ-ˁˆ-ˑˠ-ˤˬˮʹͺՙـۥۦߴߵߺࠚࠤࠨࣉॱๆໆჼៗᡃᪧᱸ-ᱽᴬ-ᵪᵸᶛ-ᶿⁱⁿₐ-ₜⱼⱽⵯⸯ々〱-〵〻ゝゞー-ヾꀕꓸ-ꓽꘌꙿꚜꚝꜗ-ꜟꝰꞈ꟱-ꟴꟸꟹꧏꧦꩰꫝꫳꫴꭜ-ꭟꭩｰﾞﾟ𐞀-𐞅𐞇-𐞰𐞲-𐞺𐵎𐵯𐻅𑷙𖭀-𖭃𖵀-𖵂𖵫𖵬𖾓-𖾟𖿠𖿡𖿣𖿲𖿳𚿰-𚿳𚿵-𚿻𚿽𚿾𞀰-" ++
     "𞁭𞄷-𞄽𞓫𞛿𞥋"),
   ("Lo", "ªºƻǀ-ǃʔʕא-תׯ-ײؠ-ؿف-يٮٯٱ-ۓەۮۯۺ-ۼۿܐܒܓ-ܯݍ-ޥޱߊ-ߪࠀ-ࠕࡀ-ࡘࡠ-ࡪࡰ-ࢇࢉ-࢏ࢠ-ࣈऄ-हऽॐक़-ॡॲ-ঀঅ-ঌএঐও-নপ-রলশ-হঽৎড়ঢ়য়-ৡৰৱৼਅ-ਊਏਐਓ-ਨਪ-ਰਲਲ਼ਵਸ਼ਸਹਖ਼-ੜਫ਼ੲ-ੴઅ-ઍએ-ઑઓ-" ++
     "નપ-રલળવ-હઽૐૠૡૹଅ-ଌଏଐଓ-ନପ-ରଲଳଵ-ହଽଡ଼ଢ଼ୟ-ୡୱஃஅஆ-ஊஎ-ஐஒ-கஙசஜஞடணதந-பம-ஹௐఅ-ఌఎ-ఐఒ-నప-హఽౘ-ౚ౜ౝౠౡಀಅ-ಌಎ-ಐಒ-ನಪ-ಳವ-ಹಽ೜-ೞೠೡೱೲഄ-ഌഎ-ഐഒ-ഺഽൎൔ-ൖൟ-ൡൺ-ൿඅ-ඖක" ++
     "-නඳ-රලව-ෆก-ะาำเ-ๅກຂຄຆງ-ຊຌ-ຣລວຨ-ະາຳຽເ-ໄໜ-ໟༀཀ-ཇཉ-ཬྈ-ྌက-ဪဿၐ-ၕၚ-ၝၡၥၦၮ-ၰၵ-ႁႎᄀ-ቈቊ-ቍቐ-ቖቘቚቛ-ቝበ-ኈኊ-ኍነ-ኰኲ-ኵኸ-ኾዀዂዃ-ዅወ-ዖዘ-ጐጒ-ጕጘ-ፚᎀ-ᎏᐁ-ᙬᙯ-ᙿᚁ-ᚚᚠ" ++
     "-ᛪᛱ-ᛸᜀ-ᜑᜟ-ᜱᝀ-ᝑᝠ-ᝬᝮ-ᝰក-ឳៜᠠ-ᡂᡄ-ᡸᢀ-ᢄᢇ-ᢨᢪᢰ-ᣵᤀ-ᤞᥐ-ᥭᥰ-ᥴᦀ-ᦫᦰ-ᧉᨀ-ᨖᨠ-ᩔᬅ-ᬳᭅ-ᭌᮃ-ᮠᮮᮯᮺ-ᯥᰀ-ᰣᱍ-ᱏᱚ-ᱷᳩ-ᳬᳮ-ᳳᳵᳶᳺℵ-ℸⴰ-ⵧⶀ-ⶖⶠ-ⶦⶨ-ⶮⶰ-ⶶⶸ-ⶾⷀ-ⷆⷈ-ⷎⷐ-ⷖⷘ-ⷞ〆〼ぁ-" ++
     "ゖゟァア-ヺヿㄅ-ㄯㄱ-ㆎㆠ-ㆿㇰ-ㇿ㐀-䶿一-ꀔꀖ-ꒌꓐ-ꓷꔀ-ꘋꘐ-ꘟꘪꘫꙮꚠ-ꛥꞏꟷꟻ-ꠁꠃ-ꠅꠇ-ꠊꠌ-ꠢꡀ-ꡳꢂ-ꢳꣲ-ꣷꣻꣽꣾꤊ-ꤥꤰ-ꥆꥠ-ꥼꦄ-ꦲꧠ-ꧤꧧ-ꧯꧺ-ꧾꨀ-ꨨꩀ-ꩂꩄ-ꩋꩠ-ꩯꩱ-ꩶꩺꩾ-ꪯꪱꪵꪶꪹ-ꪽꫀꫂꫛꫜꫠ-ꫪꫲꬁ-ꬆꬉ-ꬎꬑ" ++
     "-ꬖꬠ-ꬦꬨ-ꬮꯀ-ꯢ가-힣ힰ-ퟆퟋ-ퟻ豈-舘並-龎יִײַﬠ-ﬨשׁ-זּטּ-לּמּנּסּףּפּצּקּ-ﮱﯓ-ﴽﵐ-ﶏﶒ-ﷇﷰ-ﷻﹰ-ﹴﹶ-ﻼｦ-ｯｱ-ﾝﾠ-ﾾￂ-ￇￊ-ￏￒ-ￗￚ-ￜ𐀀-𐀋𐀍-𐀦𐀨-𐀺𐀼𐀽𐀿-𐁍𐁐-𐁝𐂀-𐃺𐊀-𐊜𐊠-𐋐𐌀-𐌟𐌭-𐍀𐍂-𐍉𐍐-𐍵𐎀-𐎝𐎠-𐏃𐏈" ++
     "-𐏏𐑐-𐒝𐔀-𐔧𐔰-𐕣𐗀-𐗳𐘀-𐜶𐝀-𐝕𐝠-𐝧𐠀-𐠅𐠈𐠊𐠋-𐠵𐠷𐠸𐠼𐠿-𐡕𐡠-𐡶𐢀-𐢞𐣠-𐣲𐣴𐣵𐤀-𐤕𐤠-𐤹𐥀-𐥙𐦀-𐦷𐦾𐦿𐨀𐨐-𐨓𐨕-𐨗𐨙-𐨵𐩠-𐩼𐪀-𐪜𐫀-𐫇𐫉-𐫤𐬀-𐬵𐭀-𐭕𐭠-𐭲𐮀-𐮑𐰀-𐱈𐴀-𐴣𐵊-𐵍𐵏𐺀-𐺩𐺰𐺱𐻂-𐻄𐻆𐻇𐼀-𐼜𐼧𐼰-𐽅𐽰-𐾁𐾰-𐿄𐿠" ++
     "-𐿶𑀃-𑀷𑁱𑁲𑁵𑂃-𑂯𑃐-𑃨𑄃-𑄦𑅄𑅇𑅐-𑅲𑅶𑆃-𑆲𑇁-𑇄𑇚𑇜𑈀-𑈑𑈓-𑈫𑈿𑉀𑊀-𑊆𑊈𑊊𑊋-𑊍𑊏-𑊝𑊟-𑊨𑊰-𑋞𑌅-𑌌𑌏𑌐𑌓-𑌨𑌪-𑌰𑌲𑌳𑌵-𑌹𑌽𑍐𑍝-𑍡𑎀-𑎉𑎋𑎎𑎐𑎑-𑎵𑎷𑏑𑏓𑐀-𑐴𑑇-𑑊𑑟-𑑡𑒀-𑒯𑓄𑓅𑓇𑖀-𑖮𑗘-𑗛𑘀-𑘯𑙄𑚀-𑚪𑚸𑜀-𑜚𑝀-𑝆𑠀-𑠫𑣿-𑤆" ++
     "𑤉𑤌-𑤓𑤕𑤖𑤘-𑤯𑤿𑥁𑦠-𑦧𑦪-𑧐𑧡𑧣𑨀𑨋-𑨲𑨺𑩐𑩜-𑪉𑪝𑪰-𑫸𑯀-𑯠𑰀-𑰈𑰊-𑰮𑱀𑱲-𑲏𑴀-𑴆𑴈𑴉𑴋-𑴰𑵆𑵠-𑵥𑵧𑵨𑵪-𑶉𑶘𑶰-𑷘𑷚𑷛𑻠-𑻲𑼂𑼄𑼅-𑼐𑼒-𑼳𑾰𒀀-𒎙𒒀-𒕃𒾐-𒿰𓀀-𓐯𓑁-𓑆𓑠-𔏺𔐀-𔙆𖄀-𖄝𖠀-𖨸𖩀-𖩞𖩰-𖪾𖫐-𖫭𖬀-𖬯𖭣-𖭷𖭽-𖮏𖵃-𖵪𖼀-" ++
     "𖽊𖽐𗀀-𘳕𘳿-𘴞𘶀-𘷲𛀀-𛄢𛄲𛅐-𛅒𛅕𛅤-𛅧𛅰-𛋻𛰀-𛱪𛱰-𛱼𛲀-𛲈𛲐-𛲙𝼊𞄀-𞄬𞅎𞊐-𞊭𞋀-𞋫𞓐-𞓪𞗐-𞗭𞗰𞛀-𞛞𞛠-𞛢𞛤𞛥𞛧-𞛭𞛰-𞛴𞛾𞟠-𞟦𞟨-𞟫𞟭𞟮𞟰-𞟾𞠀-𞣄𞸀-𞸃𞸅-𞸟𞸡𞸢𞸤𞸧𞸩𞸪-𞸲𞸴-𞸷𞸹𞸻𞹂𞹇:𞹍𞹎𞹏𞹑𞹒𞹔𞹗:𞹡𞹢𞹤𞹧-𞹪𞹬-𞹲𞹴-𞹷𞹹-𞹼𞹾" ++
     "𞺀𞺁-𞺉𞺋-𞺛𞺡-𞺣𞺥-𞺩𞺫-𞺻𠀀-𪛟𪜀-𫠝𫠠-𬺭𬺰-𮯠𮯰-𮹝丽-𪘀𰀀-𱍊𱍐-𳑹"),
   ("Nd", "0-9٠-٩۰-۹߀-߉०-९০-৯੦-੯૦-૯୦-୯௦-௯౦-౯೦-೯൦-൯෦-෯๐-๙໐-໙༠-༩၀-၉႐-႙០-៩᠐-᠙᥆-᥏᧐-᧙᪀-᪉᪐-᪙᭐-᭙᮰-᮹᱀-᱉᱐-᱙꘠-꘩꣐-꣙꤀-꤉꧐-꧙꧰-꧹꩐-꩙꯰-꯹０-９𐒠-𐒩𐴰-𐴹𐵀-𐵉𑁦-𑁯𑃰-𑃹𑄶-𑄿𑇐" ++
     "-𑇙𑋰-𑋹𑑐-𑑙𑓐-𑓙𑙐-𑙙𑛀-𑛉𑛐-𑛣𑜰-𑜹𑣠-𑣩𑥐-𑥙𑯰-𑯹𑱐-𑱙𑵐-𑵙𑶠-𑶩𑷠-𑷩𑽐-𑽙𖄰-𖄹𖩠-𖩩𖫀-𖫉𖭐-𖭙𖵰-𖵹𜳰-𜳹𝟎-𝟿𞅀-𞅉𞋰-𞋹𞓰-𞓹𞗱-𞗺𞥐-𞥙🯰-🯹"),
   ("Nl", "ᛮ-ᛰⅠ-ↂↅ-ↈ〇〡-〩〸-〺ꛦ-ꛯ𐅀-𐅴𐍁𐍊𐏑-𐏕𒐀-𒑮𖿴-𖿶"),
   ("No", "²³¹¼-¾৴-৹୲-୷௰-௲౸-౾൘-൞൰-൸༪-༳፩-፼៰-៹᧚⁰⁴-⁹₀-₉⅐-⅟↉①-⒛⓪-⓿❶-➓⳽㆒-㆕㈠-㈩㉈-㉏㉑-㉟㊀-㊉㊱-㊿꠰-꠵𐄇-𐄳𐅵-𐅸𐆊𐆋𐋡-𐋻𐌠-𐌣𐡘-𐡟𐡹-𐡿𐢧-𐢯𐣻-𐣿𐤖-𐤛𐦼𐦽𐧀-𐧏𐧒-𐧿𐩀-𐩈𐩽𐩾𐪝-𐪟𐫫-𐫯𐭘-𐭟𐭸-𐭿" ++
     "𐮩-𐮯𐳺-𐳿𐹠-𐹾𐼝-𐼦𐽑-𐽔𐿅-𐿋𑁒-𑁥𑇡-𑇴𑜺𑜻𑣪-𑣲𑱚-𑱬𑿀-𑿔𖭛-𖭡𖺀-𖺖𝋀-𝋓𝋠-𝋳𝍠-𝍸𞣇-𞣏𞱱-𞲫𞲭-𞲯𞲱-𞲴𞴁-𞴭𞴯-𞴽🄀-🄌"),
   ("Latin", "A-Za-zªºÀ-ÖØ-öø-ʸˠ-ˤᴀ-ᴥᴬ-ᵜᵢ-ᵥᵫ-ᵷᵹ-ᶾḀ-ỿⁱⁿₐ-ₜKÅℲⅎⅠ-ↈⱠ-ⱿꜢ-ꞇꞋ-Ƛ꟱-ꟿꬰ-ꭚꭜ-ꭤꭦ-ꭩﬀ-ﬆＡ-Ｚａ-ｚ𐞀-𐞅𐞇-𐞰𐞲-𐞺𝼀-𝼞𝼥-𝼪"),
   ("Greek", "Ͱ-ͳ͵-ͷͺ-ͽͿ΄:ΈΉΊΌΎΏ-ΡΣ-ϡϰ-Ͽᴦ-ᴪᵝ-ᵡᵦ-ᵪᶿἀ-ἕἘ-Ἕἠ-ὅὈ-Ὅὐ-ὗὙ:Ὗὠ-ώᾀ-ᾴᾶ-ῄῆ-ΐῖ-Ί῝-`ῲ-ῴῶ-῾Ωꭥ𐅀-𐆎𐆠𝈀-𝉅"),
   ("Han", "⺀-⺙⺛-⻳⼀-⿕々〇〡-〩〸-〻㐀-䶿一-鿿豈-舘並-龎𖿢𖿣𖿰-𖿶𠀀-𪛟𪜀-𫠝𫠠-𬺭𬺰-𮯠𮯰-𮹝丽-𪘀𰀀-𱍊𱍐-𳑹"), ("Cyrillic", "Ѐ-҄҇-ԯᲀ-ᲊᴫᵸⷠ-ⷿꙀ-ꚟ︮︯𞀰-𞁭𞂏"),
   ("Hebrew", "֑-ׇא-תׯ-״יִ-זּטּ-לּמּנּסּףּפּצּקּ-ﭏ"),
   ("Arabic", "\u0600-\u0604؆-؋؍-ؚ\u061c-؞ؠ-ؿف-يٖ-ٯٱ-ۜ۞-ۿݐ-ݿࡰ-\u0891ࢗ-ࣣ࣡-ࣿﭐ-ﴽ﵀-﷏ﷰ-﷿ﹰ-ﹴﹶ-ﻼ𐹠-𐹾𐻂-𐻇𐻐-𐻘𐻺-𐻿𞸀-𞸃𞸅-𞸟𞸡𞸢𞸤𞸧𞸩𞸪-𞸲𞸴-𞸷𞸹𞸻𞹂𞹇:𞹍𞹎𞹏𞹑𞹒𞹔𞹗:𞹡𞹢𞹤𞹧-𞹪𞹬-𞹲𞹴-𞹷𞹹-𞹼𞹾𞺀𞺁-𞺉𞺋-𞺛𞺡-𞺣𞺥-𞺩𞺫-𞺻𞻰𞻱"),
   ("Devanagari", "ऀ-ॐॕ-ॣ०-ॿ꣠-ꣿ𑬀-𑬉"), ("Hiragana", "ぁ-ゖゝ-ゟ𛀁-𛄟𛄲𛅐-𛅒🈀"), ("Katakana", "ァ-ヺヽ-ヿㇰ-ㇿ㋐-㋾㌀-㍗ｦ-ｯｱ-ﾝ𚿰-𚿳𚿵-𚿻𚿽𚿾𛀀𛄠-𛄢𛅕𛅤-𛅧"),
   ("Hangul", "ᄀ-ᇿ〮〯ㄱ-ㆎ㈀-㈞㉠-㉾ꥠ-ꥼ가-힣ힰ-ퟆퟋ-ퟻﾠ-ﾾￂ-ￇￊ-ￏￒ-ￗￚ-ￜ"), ("Thai", "ก-ฺเ-๛"), ("Armenian", "Ա-Ֆՙ-֊֍-֏ﬓ-ﬗ"),
   ("Georgian", "Ⴀ-ჅჇჍა-ჺჼ-ჿᲐ-ᲺᲽ-Ჿⴀ-ⴥⴧⴭ"), ("Bengali", "ঀ-ঃঅ-ঌএঐও-নপ-রলশ-হ়-ৄেৈো-ৎৗড়ঢ়য়-ৣ০-৾"), ("Pc","_‿-⁀⁔︳︴﹍-﹏＿")]

private def member (c : Char) : Cs → Bool
  | a::k::z::t =>
    if c < a then false else
    if k == '-' || k == ':' then
      if c ≤ z then k == '-' || (c.toNat - a.toNat) % 2 == 0 else member c t
    else c == a || member c (k::z::t)
  | xs => xs.contains c

private def unicode (name : String) : Option Pred := do
  if name == "Any" then return fun _ => true
  let tables := properties.filter fun (key,_) =>
    name == key || (name.length == 1 && key.length == 2 && key.startsWith name)
  guard (!tables.isEmpty)
  let sets := tables.map (·.2.toList)
  return fun c => sets.any (member c)

private def folded (i neg : Bool) (p : Pred) : Pred := fun c =>
  (p c || (i && (folds.getD c []).any p)) != neg
private def posix : String → Option Pred
  | "alnum" => some Char.isAlphanum
  | "alpha" => some Char.isAlpha
  | "ascii" => some (·.toNat < 128)
  | "blank" => some fun c => c == ' ' || c == '\t'
  | "cntrl" => some fun c => c.toNat < 32 || c.toNat == 127
  | "digit" => some Char.isDigit
  | "graph" => some fun c => '!' ≤ c && c ≤ '~'
  | "lower" => some Char.isLower
  | "print" => some fun c => ' ' ≤ c && c ≤ '~'
  | "punct" => some fun c => '!' ≤ c && c ≤ '~' && !c.isAlphanum
  | "space" => some fun c => space c || c.toNat == 11
  | "upper" => some Char.isUpper
  | "word" => some word
  | "xdigit" => some fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')
  | _ => none

private def hex (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c.toLower && c.toLower ≤ 'f'
  then c.toLower.toNat - 87 else 16

private def scalar (s : Cs) : Except String (Char × Cs) := do
  let c::t := s | return ← err "trailing backslash at end of expression" ""
  if c != '\\' then return (c, t)
  let e::r := t | return ← err "trailing backslash at end of expression" ""
  if e.toNat < 128 && !e.isAlphanum then return (e, r)
  if let some v := (['a','f','n','r','t','v'].zip [7,12,10,13,9,11]).lookup e then
    return (Char.ofNat v, r)
  if '0' ≤ e && e ≤ '7' then
    let ds := (r.take 2).takeWhile fun d => '0' ≤ d && d ≤ '7'
    if e == '0' || !ds.isEmpty then
      return (Char.ofNat ((e::ds).foldl (fun n d => n*8 + hex d) 0), r.drop ds.length)
  if e == 'x' then
    let brace := r.head? == some '{'
    let mut u := if brace then r.drop 1 else r
    let mut n := 0
    for j in [:u.length] do
      let d::ds := u | break
      u := ds
      if brace && d == '}' && j > 0 then return (Char.ofNat n, u)
      n := n*16 + hex d
      if hex d == 16 || n > 0x10ffff then break
      if !brace && j == 1 then return (Char.ofNat n, u)
    return ← err "invalid escape sequence" (span s u)
  err "invalid escape sequence" (span s r)

private def piece (s : Cs) (i bracket : Bool) : Except String (Pred × Cs) := do
  if let '\\'::e::r := s then
    if e == 'p' || e == 'P' then
      let (name,tail) := match r with
        | '{'::u =>
          let (n,v) := split u ['}']
          (if v.isEmpty then "" else n, v.drop 1)
        | _ => (String.ofList (r.take 1), r.drop 1)
      let neg := name.startsWith "^"
      let some f := unicode (String.ofList (name.toList.drop (if neg then 1 else 0)))
        | return ← err "invalid character class range" (span s tail)
      return (folded i (e.isUpper != neg) f, tail)
    let p := match e.toLower with
      | 'w' => some word | 's' => some space | 'd' => some Char.isDigit | _ => none
    if let some f := p then return (folded i e.isUpper f, r)
  if bracket then
    if let '['::':'::r := s then
      let (name, t) := split r [':',']']
      if !t.isEmpty then
        let neg := name.startsWith "^"
        let some p := posix (String.ofList (name.toList.drop (if neg then 1 else 0)))
          | return ← err "invalid character class range" (span s (t.drop 2))
        return (folded i neg p, t.drop 2)
  let (lo, t) ← scalar s
  if bracket then
    if let '-'::c::cs := t then
      if c != ']' then
        let (hi, r) ← scalar (c::cs)
        if hi < lo then return ← err "invalid character class range" (span s r)
        return (folded i false (fun x => lo ≤ x && x ≤ hi), r)
  return (folded i false (· == lo), t)

private def bracketed (s : Cs) (i : Bool) : Except String (Pred × Cs) := do
  let neg := s.head? == some '^'
  let mut t := if neg then s.drop 1 else s
  let mut parts : List Pred := []
  for _ in s do
    if t.isEmpty then break
    if !parts.isEmpty && t.head? == some ']' then
      return ((fun c => (parts.any (· c)) != neg), t.drop 1)
    let (p, r) ← piece t i true
    t := r
    parts := p :: parts
  err "missing closing ]" (String.ofList ('['::s))

private def number (s : Cs) : Option (Nat × Cs) := do
  let ds := s.takeWhile Char.isDigit
  guard (ds.length == 1 || ds.head? != some '0')
  let n ← (String.ofList ds).toNat?
  return (n, s.drop ds.length)

-- A malformed brace expression is literal; well-formed counts are range-checked later.
private def quant : Cs → Option (Nat × Option Nat × Cs)
  | '*'::t => some (0, none, t)
  | '+'::t => some (1, none, t)
  | '?'::t => some (0, some 1, t)
  | '{'::t => do
    let (n,r) ← number t
    match r with
    | '}'::u => return (n, some n, u)
    | ','::'}'::u => return (n, none, u)
    | ','::u =>
      let (m,'}'::v) ← number u | none
      return (n, some m, v)
    | _ => none
  | _ => none

private structure Flags where
  fold : Bool := false
  lines : Bool := false
  dotAll : Bool := false

-- The Bool distinguishes a scoped group from a flag directive such as (?i).
private def group (s : Cs) (fl : Flags) : Except String (Flags × Bool × Cs) := do
  match s with
  | '('::'?'::'P'::'<'::r | '('::'?'::'<'::r =>
    let (name,t) := split r ['>']
    if t.isEmpty || name.isEmpty || !name.toList.all word then
      return ← err "invalid named capture" (span s (t.drop 1))
    return (fl, true, t.drop 1)
  | '('::'?'::r =>
    let mut f := fl
    let mut enable := true
    let mut valid := true
    let mut t := r
    for c in r do
      t := t.drop 1
      match c with
      | 'i' => f := { f with fold := enable }
      | 's' => f := { f with dotAll := enable }
      | 'm' => f := { f with lines := enable }
      | 'U' => pure () -- greediness cannot change existence
      | '-' =>
        if !enable then break
        enable := false
        valid := false
        continue
      | ':' | ')' => if valid then return (f, c == ':', t) else break
      | _ => break
      valid := true
    err "invalid or unsupported Perl syntax" (span s t)
  | _ => return (fl, true, s.drop 1)

-- Keep the most recent atom separate until we know whether a quantifier follows.
private structure Frame where
  flags : Flags := {}
  choices : Option M := none
  left : M := eps
  last : Option M := none
  op : String := ""
  cost : Nat := 1
  peak : Nat := 1

private def chain (f : Frame) := seqM f.left (f.last.getD eps)
private def finish (f : Frame) := match f.choices with
  | none => chain f
  | some a => alt a (chain f)
private def push (f : Frame) (a : M) (cost := 1) : Frame :=
  { f with left := chain f, last := some a, op := "", cost, peak := max cost f.peak }

private def atom (c : Char) (t : Cs) (fl : Flags) : Except String (M × Cs) := do
  match c, t with
  | '^', _ => return (test fun s n => n == 0 || (fl.lines && s[n-1]? == some '\n'), t)
  | '$', _ => return (test fun s n => n == s.size || (fl.lines && s[n]? == some '\n'), t)
  | '.', _ => return (eat fun x => fl.dotAll || x != '\n', t)
  | '[', _ =>
    let (p,r) ← bracketed t fl.fold
    return (eat p,r)
  | '\\', 'A'::r => return (test fun _ n => n == 0, r)
  | '\\', 'z'::r => return (test fun s n => n == s.size, r)
  | '\\', e::r =>
    if e == 'b' || e == 'B' then
      let boundary := fun (s : Array Char) (n : Nat) =>
        (n > 0 && s[n-1]?.any word) != s[n]?.any word
      return (test fun s n => boundary s n == (e == 'b'), r)
  | _, _ => pure ()
  let (p,r) ← piece (c::t) fl.fold false
  return (eat p,r)

private def parse (pat : String) : Nat → Cs → Frame → List Frame → Except String M
  | _, [], f, [] => .ok (finish f)
  | _, [], _, _ => err "missing closing )" pat
  | 0, _, _, _ => err "expression too large" pat
  | fuel+1, s@(c::t), f, stack => do
    let go := parse pat fuel
    if let some (lo, hi, u) := quant s then
      let top := hi.getD lo
      if top < lo || top > 1000 then return ← err "invalid repeat count" (span s u)
      let r := if u.head? == some '?' then u.drop 1 else u
      let op := span s r
      if !f.op.isEmpty then return ← err "invalid nested repetition operator" (f.op ++ op)
      let some a := f.last | return ← err "missing argument to repetition operator" op
      let cost := f.cost * max top 1
      if cost > 1000 then return ← err "invalid repeat count" op
      return ← go r { f with last := some (repeatM a lo hi), op, cost, peak := max cost f.peak } stack
    match c,t with
    | '(', _ =>
      let (flags, isGroup, r) ← group s f.flags
      if isGroup then go r { flags } (f::stack) else go r { f with flags, op := "" } stack
    | ')', _ =>
      let parent::rest := stack | return ← err "unexpected )" pat
      go t (push parent (finish f) f.peak) rest
    | '|', _ => go t { flags := f.flags, choices := some (finish f), peak := f.peak } stack
    | '\\', 'Q'::rest =>
      let (q,r) := split rest ['\\','E']
      let g := q.toList.foldl (fun b x => push b (eat (folded f.flags.fold false (· == x)))) f
      go (r.drop 2) g stack
    | _, _ =>
      let (a,r) ← atom c t f.flags
      go r (push f a) stack

/-- Compile a name filter with Go's unanchored MatchString semantics. -/
def compile (pat : String) : Except String (String → Bool) := do
  let m ← parse pat (pat.length+1) pat.toList {} []
  return fun name =>
    let s := name.toList.toArray
    !(m s (List.range (s.size+1))).isEmpty

end Got.Regex
