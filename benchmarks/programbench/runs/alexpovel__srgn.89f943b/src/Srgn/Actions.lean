import Srgn.Types
import Srgn.ActionData
import Srgn.Titlecase
import Srgn.Interpolation
import Std.Data.HashMap.Basic
namespace Srgn.Actions

open Srgn.Types

private def symbolScan : List Char → String → String
  | '<' :: '-' :: '>' :: cs, s => symbolScan cs (s.push '↔')
  | '<' :: '-' :: '-' :: cs, s => symbolScan cs (s.push '⟵')
  | '-' :: '-' :: '>' :: cs, s => symbolScan cs (s.push '⟶')
  | '-' :: '-' :: '-' :: cs, s => symbolScan cs (s.push '—')
  | '-' :: '>' :: cs, s => symbolScan cs (s.push '→')
  | '<' :: '-' :: cs, s => symbolScan cs (s.push '←')
  | '=' :: '>' :: cs, s => symbolScan cs (s.push '⇒')
  | '<' :: '=' :: cs, s => symbolScan cs (s.push '≤')
  | '>' :: '=' :: cs, s => symbolScan cs (s.push '≥')
  | '!' :: '=' :: cs, s => symbolScan cs (s.push '≠')
  | '-' :: '-' :: cs, s => symbolScan cs (s.push '–')
  | c :: cs, s => symbolScan cs (s.push c)
  | [], s => s

private def unsymbol (c : Char) : String :=
  match c with
  | '↔' => "<->" | '⟵' => "<--" | '⟶' => "-->"
  | '→' => "->" | '←' => "<-" | '⇒' => "=>"
  | '≤' => "<=" | '≥' => ">=" | '≠' => "!=" | '—' => "---" | '–' => "--"
  | x => String.singleton x

private def symbols (inverse : Bool) (s : String) : String :=
  if inverse then s.toList.foldl (fun a c => a ++ unsymbol c) ""
  else " ".intercalate <| (s.splitOn " ").map fun segment =>
    let p := segment.splitOn "https://"
    "https://".intercalate (symbolScan (p.head?.getD "").toList "" :: p.drop 1)

private def upperInside (c : Char) : Bool :=
  Srgn.ActionData.lowerChar c != String.singleton c

private def germanPair (a b : Char) : Option Char :=
  match a, b.toLower with
  | 'a', 'e' => some 'ä'
  | 'o', 'e' => some 'ö'
  | 'u', 'e' => some 'ü'
  | 's', 's' => some 'ß'
  | 'A', 'e' => some 'Ä'
  | 'O', 'e' => some 'Ö'
  | 'U', 'e' => some 'Ü'
  | 'S', 's' => some 'ẞ'
  | _, _ => none

private def germanNaive : List Char → String → String
  | a :: b :: cs, acc =>
    match germanPair a b with
    | some z => germanNaive cs (acc.push z)
    | none   => germanNaive (b::cs) (acc.push a)
  | [c], acc => acc.push c
  | [], acc => acc

private def hasPair : List Char → Bool
  | a :: b :: cs => (germanPair a b).isSome || hasPair (b::cs)
  | _ => false

private def asciiDE (c : Char) : String :=
  match c with
  | 'ä' => "ae" | 'ö' => "oe" | 'ü' => "ue" | 'ß' => "ss"
  | _ => String.singleton c

private def spellKey (s : String) : String := s.toList.foldl (fun a c => a ++ asciiDE c) ""

-- The lexical mode operates on whole words, not a list of unconditional
-- search/replace rules. Ambiguous spellings coexist in a transliteration
-- bucket. A noun can head a lowercase compound, but cannot *end* one.
private inductive Use where
  | word | noun | medial
  deriving Inhabited

private structure Form where
  spelling : String
  useAs : Use

private structure Bank where
  forms : Std.HashMap String (List Form) := {}
  width : Nat := 0

private def addForm (b : Bank) (u : Use) (s : String) : Bank :=
  let key := spellKey s
  { forms := b.forms.insert key (⟨s,u⟩ :: b.forms.getD key []),
    width := max b.width key.length }

private def addFamily (b : Bank) (u : Use) (roots suffixes : String) : Bank :=
  let ends := "" :: (suffixes.splitOn " ").filter (fun e => !e.isEmpty)
  (roots.splitOn " ").foldl (fun b' root =>
    ends.foldl (fun b'' e => addForm b'' u (root ++ e)) b') b

private def addNouns (b : Bank) (roots : String) : Bank :=
  (roots.splitOn " ").foldl (fun b' root =>
    -- The linking -s/-es forms also occur in productive compounds.
    let b' := addForm b' .noun root
    addForm (addForm b' .medial (root ++ "s")) .medial (root ++ "es")) b

private def wordBank : Bank := Id.run do
  let mut b : Bank := {}
  -- Base nouns, plurals and place/personal names (capitalization matters).
  b := addNouns b "ärger ärgern ärgers ärgernis ärgernisse ärgernissen öl öls öle ölen ölkännchen übermaß übermaße überfluss überflüsse übel übeln übels übung übungen äußeres äußeren äußerung äußerungen"
  b := addNouns b "fuß fuße fußes füße füßen maß maße maßes maßen maßeinheit maßstab maßstäbe spaß spaße spaßes spaßeshalber späße späßen grüße grüßen gruß gruße grußes grußformel"
  b := addNouns b "straße sträßchen straßen buße bußen größe größen größenordnung großeltern großmutter großmütter großvater großväter großstadt großstädte großbritannien süße süßen süßigkeit süßigkeiten"
  b := addNouns b "brücke brücken brückchen müsli müslis münze münzen mühle mühlen müller müllers müll mülls mülleimer tüte tüten türe tür türen türchen tücher tüchern tüpfel stühle stühlen"
  b := addNouns b "bär bären bärin bärinnen bärchen baum bäume bäumen bäumchen haus häuser häusern häuschen häuserchen mäuse mäusen mäuschen häute häuten häuptling häuptlinge"
  b := addNouns b "äpfel äpfeln bäcker bäckerei bäckereien bäckern bäckers käse käses kuchen küche küchen küchlein künste künstler künstlern künstlerin künstlerinnen kühlschrank kühlschränke kühlschränken"
  b := addNouns b "äste ästen ästchen äther ärzte ärzten ärztin ärztinnen ämter ämtern änderung änderungen ängste ängsten ärmel ärmeln ästhetik äquator äquivalent ägypten äthiopien österreich österreicher österreicherin"
  b := addNouns b "büro büros bücher büchern büchlein bücherei büchereien blüte blüten blume blumen brühe brühen brüder brüdern bräute bräuten bügel bühne bühnen bünde bünden bündnis bündnisse bündnissen bürger bürgern bürgers bürgerin bürgerinnen bürste bürsten bürgschaft"
  b := addNouns b "dörfer dörfern düfte düften düse düsen dürre dünen dämme dämmen dächer dächern dämon dämonen dämpfe dämpfen dürer dürrenmatt dänemark dänin däne dänisch"
  b := addNouns b "eltern erkältung erkältungen ernährung ernährungen eröffnungen eröffnung erklärung erklärungen fähigkeit fähigkeiten fähre fähren fahrgäste fächer fächern fäden fälle fällen fässer fässern fäuste fäusten feuer fülle füllung füllungen führung führungen führer führers führerschein frühling frühlings frühlinge frühlingen frühjahr frühstück frühe früchte früchten frösche fröschen füchse füchsen fürsorge fürst fürsten"
  b := addNouns b "gänse gänsen gänge gängen gänger gängern gängerin gärtner gärtnerei gärten gärtners gäste gästen gläser gläsern gleichmaß glück glücks glückwunsch glückwünsche glückwünschen glühwein götter göttern gönner görlitz gerät geräte geräten geräusch geräusche gesäß gesäße gespräch gespräche gesprächen gebäck gebäude gebäuden gebühr gebühren gemüse gemüt gefäße gefäßen gefäß gehäuse gehäusen gehör gehörs gewächs gewächse gewähr gewürz gewürze gewürzen geschäft geschäfte geschäften geschoss geschosse"
  b := addNouns b "hände händen händler händlerin händlerinnen hänsel hänschen hänfling hähne hähnchen härte häfen häuptlinge hälse hälsen hälfte hälften held höfe höfen höhe höhen höhle höhlen hölzer hölzern hörer hörern hörsaal höhepunkt hörgerät hölle höllen höflichkeit höchstmaß hütte hütten hügel hügeln hühnchen hühner hühnern hüte hüten hüfte hüften hürden"
  b := addNouns b "jährchen jäger jägern jüngling jünglinge käfer käfern kälte kälber kälbern käfig käfige kämpfe kämpfen kämpfer kämpfern kämpferin käufer käufern käuferin käuferinnen kräuter kräutern kräfte kräften kränze kränzen krüge krügen krümel krümeln kröte kröten kühe kühen kühler kümmernis künstler künsten küste küsten kür kürbis kürbisse kürze kürzel küsse küssen kätzchen kätzlein"
  b := addNouns b "körper körpers körpern köpfe köpfen könig könige königen königin königinnen königreich königreiche körbe körben köche köchen köchin köchinnen köder körner körnern köpfer köstlichkeit"
  b := addNouns b "lächeln lächelns läden lämmchen länder ländern länge längen lärm lärms läufer läuferin läufern läuse läusen lähmung löcher löchern löwe löwen löwin löwinnen löffel löffeln löffels löhne löhnen lösung lösungen luft lüfte lüften lüge lügen lücke lücken"
  b := addNouns b "märchen märchens märz märzes märkte märkten mädchen mädchens mädel mädels mähre mähren mähne mähnen mächte mächten mängel mängeln männer männern männerchor mäntel mänteln mäßigung möbel möbeln möhre möhren möwe möwen möglichkeit möglichkeiten mönch mönche mönchen mühe mühen müdigkeit mündung mündungen mündel mütze mützen mütter müttern mücke mücken"
  b := addNouns b "nächte nächten nächste nähe nähte nähten nägel nägeln nährung nüsse nüssen nörgler nöte nöten öde öfen ökonom ökonomie ökologie öffentlichkeit öffnung öffnungen öhr öhrchen östrogen päckchen pärchen pärchens pässe pässen päpste pfähle pflöcke pflüge pläne plänen plätze plätzen prüfung prüfungen prüfer prüfern prüfling püree pünktchen qualität qualitäten quantität"
  b := addNouns b "räder rädern rädchen rätsel rätseln rätsels räte räten ränder rändern räuber räubern räume räumen räumung röcke röcken römer römers röntgen röhre röhren röte rötung rübe rüben rückkehr rücken rückens rückseite rückweg rückfahrt rückschlag rücksicht rückwärtsgang rückzug rüde rüden rüpel"
  b := addNouns b "säbel säbeln säcke säcken säge sägen sänger sängern sängerin sängerinnen sätze sätzen sättel sätteln säle sälen säule säulen säure säuren sauce soße soßen säugling säugetier säugetiere schädel schädeln schäden schätzen schäfer schläger schläuche schläuchen schläge schlägen schlösser schlössern schlüssel schlüsseln schlüssels schnäbel schönheit schönheiten schöpfer schöpfern schöpfung schwäne schwänen schwäche schwächen schwärme schwärmen schwäger schwägerin schwägerinnen schweinefüße schwüle schwünge schöße schoß schoßes schüsse schüssen schüssel schüsseln schüler schülerin schülern schülerinnen schützling schürze schürzen"
  b := addNouns b "schweiß schweißes fleiß fleißes spieß spieße spießen spießes spießrute spülung spülmaschine spülmaschinen sprüche sprüchen sprünge sprüngen stöcke stöcken stöpsel stoß stoße stoßes stöße stößen stück stücke stücken stückchen stuhl stütze stützen stärke stärken stätte stätten stämme stämmen stände ständen sättigung süd süden südens südländer sühne sülze"
  b := addNouns b "täler tälern tätigkeit tätigkeiten täter tätern täterin täterinnen täuschung täuschungen täubchen täufer träne tränen träume träumen träumer träumern trägers träger trägern tröpfchen tröte trübe trüffel trümmer trümmern tümpel türme türmen tücke tücken tüll"
  b := addNouns b "überschrift überschriften übersicht übersichten übersetzung übersetzungen übergang übergänge übergängen übernachtung übernahme überlegung unterstützung übereinstimmung übrig umstände umständen umsätze umsätzen unfall unfälle unfällen unglück universität universitäten ursprünge ursprüngen"
  b := addNouns b "väter vätern vögel vögeln völker völkern vorräte vorträge vorüberlegung wände wänden wächter wächtern wälder wäldern wärme wärmer kämmerchen wäsche wäschen wäscher wägen währung währungen wähler wählerin wählern wächter wölfe wölfen wörter wörtern wörterbuch wörterbücher wörterbüchern würfel würfeln würfels würde würmer würmern würste würsten würze wüste wüsten wünsche wünschen wöchentliches wochenende wühlmaus zähne zähnen zähler zählern zäune zäunen zäpfchen zäpflein zärtlichkeit zögern zölle zöllen zöllner zündholz zündhölzer züge zügen zügel zügeln zubehör zusätze zustände zusammenhänge"
  b := addNouns b "berlin büsingen böhmen bayern baden württemberg großbritannien münchen münchens münchner müncheners münster nürnberg nürnbergs würzburg würzburgs fürth düsseldorf köln kölns kölner tübingen göttingen lüneburg lübeck zürich zürichs zürcher südtirol kärnten österreichs dörte günther günter grünewald jörg jörgs jürgen jürgens björn sönke sören jörn jörg günther dürer schröder schröders schrödinger schrödingers schönberg böll käthe bärbel barbara günzburg gauß gaußs lüders"
  -- Genuine unmodified alternatives; not every transliteration is itself a
  -- word. In particular the preferred-original rule is lexical, not Swiss ss.
  b := addNouns b "bus busse bussen busses masse massen mueller muellers strasse strassen ass asse assen schoss geschoss geschosse geschossen floss flosse flossen schluss schlusses schloss schlosse schlosses nuss nusses muss"
  -- Neutral components permit selective conversions in compound words.
  b := addNouns b "abenteuer abenteurer abenteuerin abend abende morgens morgen mittag nacht tag tage tagen tages stunde stunden uhr zeit zeiten jahr jahre jahren jahres monat monate monaten monats woche wochen saison ende anfang gang lauf verkehr weg wege straße bahn bahnen gleis flug zug fahrt fahrer rad reise reisen leitung leitungen netz netze strom wasser"
  b := addNouns b "arbeit arbeiter arbeitsamt platz bau bauer bauern werk werke werken werker kunst stoff stoffe holz kohle feuer flamme wind wetter schnee regen sonne sonnen licht mond stern sterne himmel berg berge tal wald feld felder see meer fluss bach land stadt städte dorf ort heimat bundesland bund staat minister amt regierung rat"
  b := addNouns b "haus hauses heim hausaufgabe aufgabe garten baum blatt ast obst frucht blume rose rosen blumen topf teig brot brötchen back apfel birne kuchen eis honig nuss mus saft milch ei eier salat teller tasse glas teelöffel tee kaffee bohne bohnen kraut suppe wasser kanne ofen laden markt preis handel kauf verkauf kasse tasche geld bank"
  b := addNouns b "freund freunde freunden freundin freundschaft liebe liebes kind kinder kindern enkel mutter vater familie mann frau mensch menschen hand kopf bein arm gesicht herz schuh ball feld spiel spieler spielerin sport team verein meister meisterin meisterschaft turnier liga gruppe welt rekord tor treffer star gewinn erfolg"
  b := addNouns b "wort buch buchs namen name titel text schrift sprache lehrer lehrerin schule schul schulen klasse klassen test zeugnis brief karte post marke boten dienst antwort frage zeichen linie farbe blau rot gelb schwarz weiß winter sommer herbst tag buchstabe"
  b := addNouns b "technik auto wagen motor reifen maschine gerät fahrzeug kraft stoff diesel treibstoff metall eisen stahl gold silber industrie fabrik rahmen griff schloss halter deckel belag glocke etui pfeiler pfeilern pfosten pfeilers lampe draht zange flasche brett pfanne taucher kette kasten stange"
  b := addNouns b "tier hund hunde katze maus vogel pferd schwein fisch ente schaf lamm kuh kalb rind hase bock junge kindheit leben tod gesundheit krankheit gefahr hilfe glück pech welt klasse ordnung decke boden grund punkt zeug schaft gruppe ding dingens"
  b := addNouns b "koeffizient koeffizienten koeffizientin koexistenz kooperation poet poeten poesie goethe goethes neueinsteiger duell israel israelit aue auen treue trauer feuerwehr steuer steuern neuerung"
  -- Adjectival inflection is productive. This also preserves short vowels
  -- with ss in mixed spellings such as kuessen and fluessig.
  b := addFamily b .word "groß süß heiß weiß bloß fleißig scheußlich hässlich süßlich äußerlich äußerst mäßig regelmäßig übermäßig verhältnismäßig zweckmäßig spaßig spaßeshalber spießig gemäß gemäßigt fleißigst" "e en em es er ere erer eren erem eres ste sten ster stem stes este esten ester estem estes"
  b := addFamily b .word "schön grün kühl müde trüb klug klüger kühn kühnst kurz kürzer künstlich künftig nützlich nördlich nötig östlich örtlich öffentlich häufig höflich unterschiedlich geschäftig höchst möglich mündlich männlich gemütlich gründlich glücklich würdig wörtlich wöchentlich üblich übrig übel günstig gültig fähig fertig gefährlich gewöhnlich fröhlich früh frühlingshaft frisch fruchtig fügsam fürchterlich fürstlich froh flüssig schwül schwächlich schwächer schwärzlich kräftig kränklich rötlich bläulich bräunlich geläufig vorläufig rückläufig jährlich ärgerlich ängstlich ängstigend ähnlich äußerst außenpolitisch ausländisch ärmlich kärglich abhängig lästig lächerlich ländlich lückenlos lüftbar natürlich persönlich plötzlich pünktlich prächtig präzise praktisch stabil südlich zusätzlich spärlich später spürbar stärker stärkst städtisch ständig stürmisch stündlich sorgfältig töricht tödlich traurig tüchtig überflüssig überlegen überraschend verständlich völlig vollständig vorzüglich vorsätzlich wählen wählbar wählerisch wünschenswert zäh zärtlich zögerlich zünftig zurückhaltend zuverlässig zügig deutsch dänisch französisch österreichisch schweizerisch türkisch römisch europäisch" "e en em es er ere erer eren erem eres ste sten ster stem stes este esten ester estem estes"
  b := addFamily b .word "größer größt schöner schönst besser best kälter kältest wärmer wärmst ähnlich schärfer näher höher höchst länger längst öfter öftest stärker öfter böse bös lösbar eigenhändig fällig brüchig dürr dünn dumm dümmer dümmst dunkel düster dümmlich förmlich gründlich gläsern glühend grünlich gängig gänzlich tönern unbegründet gebürtig übereinstimmend allmählich" "e en em es er"
  -- Verbs and their inflections (ß and ss are distinct in these spellings).
  b := addFamily b .word "grüß heiß aß maß saß fraß vergaß ließ stieß riss schoss floss schloss gönn hör fühl führ schür rühr spür schnür blüh glüh müh sprüh brüh sprüh bemüh drück bück blick rück pflück zück glück zügel bügel flücht flüster wünsch würg prüf hüpf hüstel schütz stütz nütz nütze schütt füll enthüll verhüll spül kühl wühl schnüffel tön krön stör empör zerstör schwör dörr lös erlös lösch möcht kost gewöhn wöhn gewöhn tröst öffn öl köpf löt schön klär erklär ernähr zähl wähl erzähl säg sä büß grübel rüst rühm trüb übel üb übersetz überleg gründ künd verkünd erl äuter läuter äußer änder ärger quäl schäm schärf präg säum träum räum schäum läut häng dräng schränk quetsch schätz schädig bestätig betätig tätowier näh nähr wäg erwäg säuber räuber gär gärtner ätz kämm käu kau kämpf dämpf schwäch schwärm" "e en n t st et est te ten tet test end ende ender enden endem endes"
  b := addFamily b .word "beiß reiß speis heiß scheiß schweiß schieß gieß fließ genieß verdrieß schließ sprieß stoß verstoß begrüß beglück begünstig eröffn ermüd erklär erfüll fuß flöß floß vergrößer veräußer kümmer schmäler lächel fächel löffel würfel förder forder zöger bedauer überwältig wackel läster schüttel" "e en n t st et est te ten tet test end ende ender enden endem endes"
  b := addFamily b .word "müss küss wässer näss hass ess fass lass pass press mess wiss muss beschütz belästig läss lös flöß mäßig mäst festig" "e en t st te ten test tet end ende endes"
  b := addFamily b .word "hätt wär würd könnt dürft müsst möcht wüsst nähm käm fänd säß läg stünd gäb tät führ käm läs trüg zög züg wärf würf hüll fänd äß bäckt fährt gäb" "e en est et st t"
  b := addFamily b .word "für über gegenüber außer äußerst außen draußen drinnen ausschließlich ausnahmsweise zunächst zumeist zuletzt zurück zurückzu früher früherhin grünwärts südwärts nordwärts rückwärts vorwärts aufwärts abwärts drüben drüber darüber hierüber hinüber hierfür dafür wofür hierfür überall überaus überhaupt übrigens überdies unübersehbar längst längs während nämlich möglicherweise höchstens öfters zwölf fünf siebzehn dreißig vierzig fünfzig sechzig hundert tausend einunddreißig fürs übers außerstande süßsauer selbständig selbstständig täte müsste würden würde wären wäre könnte könnten dürfe dürfen dürfte dürften möge mögen möglicher nimmt nimmst läuft läufst fährst fährt schläft schläfst bäckt trägt trägst schlägt schlägst lässt ließe ließen weiß weißt weißlich schräg späht spät hängt hängt's ärger lächelt lächeln lächelns erstreckt kalt wärmer schräg früh schade drum" ""
  -- Known alternate originals; in default mode the converted form wins.
  b := addFamily b .word "heiss" "e er es em en"
  -- Non-final prefixes combine with stems without asking all the intervening
  -- 'ue' in words such as Abenteuer to turn into an umlaut.
  b := addFamily b .medial "ab an auf aus be bei dar da dort durch ein ent er erz fern fest fort ganz gar gast ge gegen geheim gering groß haupt her herum hin hinaus hinein hinter hoch in innen klein ko leer los mit miss nach neben neu nieder nicht nord ober ost privat quer rund rück schnell schwarz schweine selbst sicher sonder süd super tief tod total trans treu über um un unter ur ver viel voll vor weg weiter west wider wieder wild wohl wunder zahm zer zu zurück zusammen zwischen" ""
  b := addFamily b .word "frei voll los arm reich neu alt gut rot gelb schwarz jung klein klar fein fertig blau nah bar haft sacht schwer sicher treu frisch wild froh leer weit offen geschrieben sprechend freundlich artig langsam" "e em en er es"
  b := addNouns b "würstchen weißwurst würste würsten gebäude gebäudes gebäuden länder ländern hauptstädte regierungsgebäude allgäu allgäuer allgäuerin saarbrücken saarländer thüringen thüringer osnabrück würzburg lübeck brügge göttingen mähren römer römerin röntgen röntgenbild löwen löwenzahn löwe löwin zähne zähnen zähnchen glücksmomente flüsse flüssen zugänglichkeit übertragung"
  b := addNouns b "übertragungen übertragungsfehler beschönigung unglück missverständnis missverständnisse verhältnis verhältnisse verständnis verständigung verfügbarkeit zuständigkeit gewährleistung gewähr gewährung ermäßigung ermäßigungen enttäuschung verspätung überschrift überschriften übersicht überblick übersetzung übersetzer überlegung überprüfung übereinkunft übereinstimmung übergang übergänge überschuss überschüsse übelkeit hügel hügeln hügelland gebüsch gebüsche buchstäbe"
  b := addNouns b "buchstäbchen kältetechnik körperteile körpern känguru kängurus blätter blättern blätterteig börse börsen börsenmakler brühe bürozeit buße maße maßen maßeinheit schoß schüsse schüssen schüssel schlüssel schlüsseln schlüsselbund schlösschen schlössern schlösser geschütz geschütze gemüt gemüter gemüse gemüsehändler gemütlichkeit großmutter großmütter großmüttern großvater großväter"
  b := addNouns b "käsefondue käsespätzle spätzle füßchen fußgängerüberweg rückstoß rückstöße verstoß verstöße bögen blähung lärm lärmschutz läufer läuferin plüschtier pläne plänen züge zügen verknüpfung verknüpfungen verknüpfungspunkt ausführung ausführungen auslöser auflösung abkürzung überraschung rückgängigmachung fähigkeit fähigkeiten fähre märchen märchenbuch märchenprinz krähe krähen kräuter kräutern"
  b := addNouns b "knödel klöße klößen pflänzchen sprössling wände wänden männer männern häupter häuptern mückenlöwen hüpfer hürde hürden zähler zählung zählerin härte härtefall bänke bänken bärte bärten bärchen gäste gästen gänsehaut gänsefüßchen erdöl rückenstuerze brotkörbe körbe körben störung störungen häkchen schnörkel söhne söhnen"
  b := addNouns b "teigklöße süßwasser zwölfer fünfer königreich königreiche königin königinnen königshaus sahnehäubchen gewürz gewürze gewürzen glückwunsch glückwünsche spaßvögel spargelköpfe blumenkohlköpfe fußgänger fußgängerin fußgängerinnen fußballer fußbälle fußballmannschaft fußgängerzone selbstverständnis geheimnistürei öffnungszeiten straßenbahnhaltestelle fahrpläne parkplätze hörsäle männerchöre hände händen wärme wärmequelle wärmepumpe schneehöhe verkehrsstörung"
  b := addNouns b "niederschläge niederschlägen tüchtig tüchtige tüchtigem tüchtigen tüchtiger tüchtiges"
  b := addFamily b .word "übermütig täglich tägliche täglichem täglichen täglicher tägliches älter ältere älterem älteren älterer älteres älteste ältestem ältesten ältester ältestes gläsern gläserne gläsernem gläsernen gläserner gläsernes häufig häufige häufigem häufigen häufiger häufiges gläubig gläubige gläubigem gläubigen gläubiger gläubiges zugänglich zugängliche zugänglichem zugänglichen" ""
  b := addFamily b .word "zugänglicher zugängliches beschäftigt beschäftigte beschäftigtem beschäftigten beschäftigter beschäftigtes schöpferisch schöpferische schöpferischem schöpferischen schöpferischer schöpferisches übermütige übermütigem übermütigen übermütiger übermütiges süßlich süßliche süßlichem süßlichen süßlicher süßliches körperlich körperliche körperlichem körperlichen körperlicher körperliches kränklich kränkliche kränklichem kränklichen kränklicher kränkliches möglich mögliche möglichem" ""
  b := addFamily b .word "möglichen möglicher mögliches unmöglich unmögliche unmöglichem unmöglichen unmöglicher unmögliches fröhlich fröhliche fröhlichem fröhlichen fröhlicher fröhliches gemütlich gemütliche gemütlichem gemütlichen gemütlicher gemütliches süchtig süchtige süchtigem süchtigen süchtiger süchtiges mäßig mäßige mäßigem mäßigen mäßiger mäßiges betrügerisch betrügerische betrügerischem betrügerischen betrügerischer betrügerisches führend" ""
  b := addFamily b .word "führende führendem führenden führender führendes plötzlich plötzliche plötzlichem plötzlichen plötzlicher plötzliches pünktlich pünktliche pünktlichem pünktlichen pünktlicher pünktliches wählerisch wählerische wählerischem wählerischen wählerischer wählerisches sämtlich sämtliche sämtlichem sämtlichen sämtlicher sämtliches anständig anständige anständigem anständigen anständiger anständiges rückläufig rückläufige rückläufigem rückläufigen rückläufiger" ""
  b := addFamily b .word "rückläufiges zuverlässig zuverlässige zuverlässigem zuverlässigen zuverlässiger zuverlässiges außergewöhnlich außergewöhnliche außergewöhnlichem außergewöhnlichen außergewöhnlicher außergewöhnliches unzugänglich unzugängliche unzugänglichem unzugänglichen unzugänglicher unzugängliches zulässig zulässige zulässigem zulässigen zulässiger zulässiges verlässlich verlässliche verlässlichem verlässlichen verlässlicher verlässliches überflüssig überflüssige überflüssigem überflüssigen überflüssiger überflüssiges ordnungsgemäß ordnungsgemäße ordnungsgemäßem" ""
  b := addFamily b .word "ordnungsgemäßen ordnungsgemäßer ordnungsgemäßes verhältnismäßig verhältnismäßige verhältnismäßigem verhältnismäßigen verhältnismäßiger verhältnismäßiges unablässig unablässige unablässigem unablässigen unablässiger unablässiges verständlich verständliche verständlichem verständlichen verständlicher verständliches selbstverständlich selbstverständliche selbstverständlichem selbstverständlichen selbstverständlicher selbstverständliches unverändert unveränderte unverändertem unveränderten unveränderter unverändertes wütend wütende wütendem wütenden wütender wütendes süffig" ""
  b := addFamily b .word "süffige süffigem süffigen süffiger süffiges lässig lässige lässigem lässigen lässiger lässiges länger längere längerem längeren längerer längeres kürzer kürzere kürzerem kürzeren kürzerer kürzeres kürzest kürzeste kürzestem kürzesten kürzester kürzestes künftig künftige künftigem künftigen künftiger künftiges äußerlich äußerliche äußerlichem äußerlichen äußerlicher" ""
  b := addFamily b .word "äußerliches äußerst äußerste äußerstem äußersten äußerster äußerstes dürftig dürftige dürftigem dürftigen dürftiger dürftiges nützlich nützliche nützlichem nützlichen nützlicher nützliches östlich östliche östlichem östlichen östlicher östliches südlich südliche südlichem südlichen südlicher südliches nördlich nördliche nördlichem nördlichen nördlicher nördliches rückständig rückständige rückständigem" ""
  b := addFamily b .word "rückständigen rückständiger rückständiges ärztlich ärztliche ärztlichem ärztlichen ärztlicher ärztliches städtisch städtische städtischem städtischen städtischer städtisches köstlich köstliche köstlichem köstlichen köstlicher köstliches kälter kältere kälterem kälteren kälterer kälteres jünger jüngere jüngerem jüngeren jüngerer jüngeres ärmlich ärmliche ärmlichem ärmlichen ärmlicher ärmliches unzulänglich" ""
  b := addFamily b .word "unzulängliche unzulänglichem unzulänglichen unzulänglicher unzulängliches ähnlich ähnliche ähnlichem ähnlichen ähnlicher ähnliches größer größere größerem größeren größerer größeres größte größtem größten größter größtes höher höhere höherem höheren höherer höheres höchst höchste höchstem höchsten höchster höchstes öfter öftere öfterem öfteren öfterer öfteres" ""
  b := addFamily b .word "regelmäßig regelmäßige regelmäßigem regelmäßigen regelmäßiger regelmäßiges überraschend überraschende überraschendem überraschenden überraschender überraschendes vorübergehend vorübergehende vorübergehendem vorübergehenden vorübergehender vorübergehendes länglich längliche länglichem länglichen länglicher längliches" ""
  b := addNouns b "zahn momente momenten moment reichstag land regierung wurst"
  return b

-- Verify that a dictionary spelling can actually be reached *only* by forward
-- digraph substitutions. A key collision cannot reverse an existing umlaut.
private def changeCount : List Char → List Char → Option Nat
  | [], [] => some 0
  | c::cs, d::ds =>
    if c == d then changeCount cs ds else
    match cs with
    | q::qs =>
      if germanPair c q == some d then (changeCount qs ds).map Nat.succ
      else none
    | _ => none
  | _, _ => none

private structure Spelling where
  edits : Nat
  count : Nat
  piecesRev : List String
  deriving Inhabited

private structure Choice where
  best : Option Spelling := none
  original : Bool := false
  deriving Inhabited

private def betterSpelling (a b : Spelling) : Bool :=
  a.edits > b.edits || (a.edits == b.edits && a.count < b.count)

private def extendChoice (dest start : Choice) (f : Form) (cost : Nat) : Choice :=
  match start.best with
  | none => dest
  | some v =>
    let cand : Spelling := ⟨v.edits + cost, v.count + 1, f.spelling :: v.piecesRev⟩
    let best := match dest.best with
      | none => some cand
      | some b => if betterSpelling cand b then some cand else some b
    { best, original := dest.original || (start.original && cost == 0) }

private def permitted (caseOK final : Bool) (u : Use) : Bool :=
  !final || match u with
    | .word => true | .noun => caseOK | .medial => false

private def addMatches (start dest : Choice) (caseOK final : Bool)
    (raw : String) (bucket : List Form) : Choice :=
  bucket.foldl (fun acc f =>
    if !permitted caseOK final f.useAs then acc else
    match changeCount raw.toList f.spelling.toList with
    | some n => extendChoice acc start f n
    | none => acc) dest

private def initialChoice : Choice := ⟨some ⟨0, 0, []⟩, true⟩

-- Prefix-index dynamic program. Only reachable boundaries are extended, and
-- the length of each lookahead is bounded by the longest lexicon entry.
private def compound (b : Bank) (s : String) (caseOK : Bool) : Choice := Id.run do
  let xs := s.toList.toArray
  let mut dp := (Array.replicate (xs.size+1) ({} : Choice)).set! 0 initialChoice
  for i in [:xs.size] do
    let start := dp[i]!
    if start.best.isSome then
      let mut key := ""
      let mut raw := ""
      for j in [i:min (i + b.width) xs.size] do
        let c := xs[j]!
        key := key ++ asciiDE c
        raw := raw.push c
        if let some bucket := b.forms[key]? then
          let next := j+1
          dp := dp.set! next (addMatches start dp[next]! caseOK (next == xs.size) raw bucket)
  return dp[xs.size]!

private def applySpelling : List Char → List Char → List Char
  | _, [] => []
  | [], bs => bs
  | x::xs, y::ys =>
    match xs with
    | z::zs =>
      if germanPair x.toLower z.toLower == some y then
        (germanPair x z).getD y :: applySpelling zs ys
      else x :: applySpelling xs ys
    | [] => x :: ys

private def germanWord (prefer : Bool) (w : String) : String := Id.run do
  let cs := w.toList
  if !hasPair cs then return w
  let initCap := cs.head?.any upperInside
  let s := Srgn.ActionData.lower w
  let b := wordBank
  let direct := addMatches initialChoice {} initCap true s (b.forms.getD (spellKey s) [])
  let choice := if direct.best.isSome then direct else compound b s initCap
  if prefer && choice.original then return w
  if let some sol := choice.best then
    if sol.edits > 0 then
      let result := String.join sol.piecesRev.reverse
      return String.ofList (applySpelling cs result.toList)
  return w

private def germanScan (act : String → String) : List Char → String → String → String
  | [], word, acc => acc ++ act word
  | c::cs, word, acc =>
    if Srgn.ActionData.letter c || Srgn.ActionData.mark c then germanScan act cs (word.push c) acc
    else germanScan act cs "" ((acc ++ act word).push c)

private def german (cfg : Config) (s : String) : String :=
  if cfg.has "german-naive" then germanNaive s.toList ""
  else germanScan (germanWord (cfg.has "german-prefer-original")) s.toList "" ""

-- Return only the new contents of this hit. The caller owns span slicing,
-- scope ordering, squeeze, and all output framing.
def transform (cfg : Config) (h : Hit) (value : String) : Except String String := do
  let s ← match cfg.replacement with
    | none => pure value
    | some r => Srgn.Interpolation.interpolate r h.groups
  if cfg.has "delete" then return ""
  let inverse := cfg.has "inverted" || cfg.has "invert" || cfg.has "inverse"
  let s := if cfg.has "upper" then Srgn.ActionData.upper (s.replace "ß" "ẞ") else s
  let s := if cfg.has "lower" then Srgn.ActionData.lower s else s
  let s := if cfg.has "titlecase" then Srgn.Titlecase.convert s else s
  let s := if cfg.has "normalize" then Srgn.ActionData.normalize s else s
  let s := if cfg.has "symbols" then symbols inverse s else s
  return if cfg.has "german" then german cfg s else s

end Srgn.Actions
