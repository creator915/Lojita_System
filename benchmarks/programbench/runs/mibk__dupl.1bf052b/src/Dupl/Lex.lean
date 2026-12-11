import Dupl.Types
namespace Dupl.Lex

open Dupl.Types

private abbrev Fault := Nat × String

-- Unsigned byte, or a sentinel larger than every byte.
private def byte (d : ByteArray) (i : Nat) : Nat :=
  if h : i < d.size then d[i].toNat else 256

private def slice (d : ByteArray) (l h : Nat) : String :=
  (String.fromUTF8? (d.extract l h)).getD ""

private def decimal (b : Nat) : Bool := 48 ≤ b && b ≤ 57

private def asciiLetter (b : Nat) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

private def digitVal (b : Nat) : Nat :=
  if decimal b then b - 48
  else if 65 ≤ b && b ≤ 70 then b - 55
  else if 97 ≤ b && b ≤ 102 then b - 87
  else 16

-- Four times the starting scalar plus a class, in ascending order.
-- 1: Letter, 2: Decimal_Number, 3: other printable (Mark, Number,
-- Punctuation, Symbol), 0: all other scalars. ASCII is handled separately.
private def ucBlock0 : Array Nat :=
  #[647, 681, 687, 692, 699, 725, 731, 745, 751, 769, 863, 865,
    991, 993, 2827, 2841, 2891, 2945, 2967, 2993, 2999, 3001, 3007, 3521,
    3543, 3545, 3552, 3561, 3579, 3581, 3584, 3603, 3609, 3615, 3617, 3628,
    3633, 3636, 3641, 3720, 3725, 4059, 4061, 4619, 4649, 5312, 5317, 5468]

private def ucBlock1 : Array Nat :=
  #[5477, 5483, 5505, 5671, 5676, 5687, 5696, 5703, 5920, 5953, 6060, 6077,
    6095, 6100, 6171, 6256, 6263, 6273, 6447, 6530, 6571, 6585, 6595, 6597,
    6995, 6997, 7003, 7028, 7035, 7061, 7071, 7097, 7106, 7145, 7159, 7165,
    7171, 7224, 7233, 7239, 7241, 7363, 7468, 7477, 7835, 7877, 7880, 7938]

private def ucBlock2 : Array Nat :=
  #[7977, 8111, 8145, 8155, 8169, 8172, 8183, 8193, 8283, 8297, 8303, 8337,
    8343, 8353, 8359, 8376, 8387, 8444, 8449, 8551, 8560, 8571, 8572, 8577,
    8620, 8641, 8739, 8741, 8768, 8799, 8833, 9003, 9096, 9103, 9233, 9451,
    9461, 9467, 9537, 9543, 9569, 9611, 9626, 9667, 9669, 9735, 9744, 9749]

private def ucBlock3 : Array Nat :=
  #[9780, 9789, 9796, 9805, 9892, 9897, 9924, 9929, 9932, 9945, 9960, 9971,
    9973, 9979, 10004, 10015, 10020, 10031, 10041, 10044, 10079, 10080, 10097, 10104,
    10109, 10123, 10128, 10138, 10177, 10187, 10225, 10231, 10236, 10247, 10256, 10261,
    10284, 10301, 10308, 10317, 10404, 10409, 10436, 10441, 10448, 10453, 10460, 10465]

private def ucBlock4 : Array Nat :=
  #[10472, 10483, 10484, 10491, 10508, 10527, 10532, 10543, 10552, 10567, 10568, 10597,
    10612, 10617, 10620, 10650, 10691, 10697, 10711, 10716, 10759, 10768, 10773, 10808,
    10813, 10824, 10829, 10916, 10921, 10948, 10953, 10960, 10965, 10984, 10995, 10997,
    11003, 11032, 11039, 11048, 11055, 11064, 11073, 11076, 11137, 11147, 11152, 11162]

private def ucBlock5 : Array Nat :=
  #[11203, 11208, 11237, 11243, 11264, 11271, 11280, 11285, 11316, 11325, 11332, 11341,
    11428, 11433, 11460, 11465, 11472, 11477, 11496, 11507, 11509, 11515, 11540, 11551,
    11556, 11567, 11576, 11607, 11616, 11633, 11640, 11645, 11659, 11664, 11674, 11715,
    11717, 11723, 11744, 11787, 11789, 11792, 11797, 11820, 11833, 11844, 11849, 11864]

private def ucBlock6 : Array Nat :=
  #[11877, 11884, 11889, 11892, 11897, 11904, 11917, 11924, 11937, 11948, 11961, 12008,
    12027, 12044, 12059, 12068, 12075, 12088, 12097, 12100, 12127, 12128, 12186, 12227,
    12268, 12291, 12309, 12340, 12345, 12356, 12361, 12452, 12457, 12520, 12531, 12533,
    12539, 12564, 12571, 12580, 12587, 12600, 12631, 12636, 12641, 12652, 12657, 12664]

private def ucBlock7 : Array Nat :=
  #[12673, 12683, 12688, 12698, 12736, 12767, 12801, 12807, 12821, 12852, 12857, 12868,
    12873, 12964, 12969, 13008, 13013, 13032, 13043, 13045, 13051, 13076, 13083, 13092,
    13099, 13112, 13143, 13148, 13169, 13180, 13185, 13195, 13200, 13210, 13248, 13253,
    13263, 13264, 13315, 13329, 13364, 13369, 13380, 13385, 13551, 13557, 13563, 13588]

private def ucBlock8 : Array Nat :=
  #[13595, 13604, 13611, 13625, 13631, 13632, 13649, 13663, 13693, 13707, 13712, 13722,
    13763, 13801, 13824, 13831, 13840, 13845, 13916, 13929, 14024, 14029, 14064, 14069,
    14072, 14081, 14108, 14123, 14124, 14143, 14164, 14171, 14172, 14179, 14208, 14234,
    14272, 14283, 14292, 14341, 14535, 14537, 14547, 14572, 14591, 14593, 14623, 14658]

private def ucBlock9 : Array Nat :=
  #[14699, 14704, 14853, 14860, 14865, 14868, 14873, 14892, 14897, 14992, 14997, 15000,
    15005, 15047, 15049, 15059, 15093, 15096, 15105, 15124, 15129, 15132, 15139, 15164,
    15170, 15208, 15217, 15232, 15361, 15367, 15490, 15531, 15617, 15648, 15653, 15796,
    15815, 15905, 15927, 15968, 15975, 16116, 16123, 16180, 16187, 16236, 16385, 16559]

private def ucBlock10 : Array Nat :=
  #[16637, 16642, 16683, 16705, 16731, 16745, 16763, 16773, 16779, 16789, 16799, 16825,
    16839, 16853, 16907, 16953, 16959, 16962, 17003, 17025, 17176, 17181, 17184, 17205,
    17208, 17217, 17391, 17393, 18724, 18729, 18744, 18753, 18780, 18785, 18788, 18793,
    18808, 18817, 18980, 18985, 19000, 19009, 19140, 19145, 19160, 19169, 19196, 19201]

private def ucBlock11 : Array Nat :=
  #[19204, 19209, 19224, 19233, 19292, 19297, 19524, 19529, 19544, 19553, 19820, 19831,
    19956, 19969, 20035, 20072, 20097, 20440, 20449, 20472, 20483, 20485, 22967, 22973,
    23040, 23045, 23151, 23156, 23169, 23471, 23493, 23524, 23553, 23627, 23640, 23677,
    23755, 23772, 23809, 23883, 23888, 23937, 23988, 23993, 24004, 24011, 24016, 24065]

private def ucBlock12 : Array Nat :=
  #[24275, 24413, 24419, 24433, 24439, 24440, 24450, 24488, 24515, 24552, 24579, 24632,
    24639, 24642, 24680, 24705, 25060, 25089, 25111, 25117, 25255, 25257, 25260, 25281,
    25560, 25601, 25724, 25731, 25776, 25795, 25840, 25859, 25860, 25875, 25882, 25921,
    26040, 26049, 26068, 26113, 26288, 26305, 26408, 26434, 26475, 26476, 26491, 26625]

private def ucBlock13 : Array Nat :=
  #[26719, 26736, 26747, 26753, 26967, 27004, 27011, 27124, 27135, 27138, 27176, 27202,
    27240, 27267, 27293, 27299, 27320, 27331, 27512, 27523, 27568, 27651, 27669, 27859,
    27925, 27956, 27963, 27970, 28011, 28173, 28295, 28345, 28354, 28393, 28571, 28624,
    28659, 28673, 28819, 28896, 28911, 28930, 28968, 28981, 28994, 29033, 29179, 29185]

private def ucBlock14 : Array Nat :=
  #[29228, 29249, 29420, 29429, 29443, 29472, 29507, 29605, 29623, 29625, 29651, 29653,
    29663, 29673, 29676, 29697, 30467, 30721, 31832, 31841, 31864, 31873, 32024, 32033,
    32056, 32065, 32096, 32101, 32104, 32109, 32112, 32117, 32120, 32125, 32248, 32257,
    32468, 32473, 32503, 32505, 32511, 32521, 32532, 32537, 32567, 32577, 32592, 32601]

private def ucBlock15 : Array Nat :=
  #[32624, 32631, 32641, 32695, 32704, 32713, 32724, 32729, 32759, 32764, 32835, 32928,
    32963, 33148, 33219, 33221, 33224, 33235, 33277, 33283, 33340, 33345, 33396, 33411,
    33544, 33603, 33732, 33795, 33801, 33807, 33821, 33827, 33833, 33875, 33877, 33883,
    33893, 33915, 33937, 33943, 33945, 33951, 33953, 33959, 33961, 33979, 33981, 34027]

private def ucBlock16 : Array Nat :=
  #[34033, 34051, 34069, 34091, 34105, 34111, 34317, 34327, 34352, 34371, 37032, 37123,
    37164, 37251, 44496, 44507, 45057, 45975, 45997, 46015, 46025, 46032, 46055, 46081,
    46232, 46237, 46240, 46261, 46264, 46273, 46496, 46525, 46531, 46532, 46591, 46593,
    46684, 46721, 46748, 46753, 46780, 46785, 46812, 46817, 46844, 46849, 46876, 46881]

private def ucBlock17 : Array Nat :=
  #[46908, 46913, 46940, 46945, 46972, 46979, 47293, 47299, 47480, 47619, 47720, 47727,
    48080, 48131, 48984, 49091, 49152, 49159, 49173, 49183, 49349, 49371, 49389, 49399,
    49408, 49413, 49756, 49767, 49781, 49795, 49797, 50159, 50161, 50176, 50197, 50368,
    50373, 50748, 50755, 50817, 50947, 51096, 51135, 51137, 51203, 51324, 51331, 53249]

private def ucBlock18 : Array Nat :=
  #[79619, 79873, 168500, 168515, 168732, 168769, 168955, 168961, 170039, 170049, 170114, 170153,
    170160, 170241, 170431, 170493, 170619, 170625, 170907, 170976, 171011, 171101, 171139, 171145,
    171559, 171565, 171892, 171973, 172043, 172045, 172059, 172061, 172079, 172081, 172175, 172212,
    172227, 172264, 172289, 172499, 172512, 172547, 172553, 172755, 172824, 172859, 172866, 172904]

private def ucBlock19 : Array Nat :=
  #[172931, 173001, 173027, 173037, 173043, 173045, 173055, 173058, 173097, 173211, 173249, 173343,
    173392, 173439, 173441, 173556, 173571, 173585, 173775, 173880, 173885, 173890, 173928, 173947,
    173953, 173975, 173977, 174018, 174057, 174076, 174081, 174247, 174300, 174337, 174351, 174353,
    174387, 174392, 174402, 174440, 174451, 174465, 174559, 174569, 174575, 174585, 174787, 174789]

private def ucBlock20 : Array Nat :=
  #[174795, 174805, 174815, 174821, 174843, 174849, 174855, 174857, 174860, 174957, 174971, 174977,
    175023, 175049, 175063, 175068, 175109, 175132, 175141, 175164, 175173, 175196, 175233, 175260,
    175265, 175292, 175297, 175471, 175473, 175531, 175536, 175553, 176015, 176056, 176066, 176104,
    176129, 220816, 220865, 220956, 220973, 221168, 254977, 256440, 256449, 256872, 257025, 257052]

private def ucBlock21 : Array Nat :=
  #[257101, 257120, 257141, 257147, 257149, 257191, 257193, 257244, 257249, 257268, 257273, 257276,
    257281, 257288, 257293, 257300, 257305, 257739, 257869, 259323, 259393, 259651, 259657, 259875,
    259904, 260033, 260083, 260200, 260227, 260428, 260435, 260508, 260515, 260528, 260545, 260564,
    260569, 261108, 261127, 261186, 261227, 261253, 261359, 261381, 261487, 261529, 261884, 261897]

private def ucBlock22 : Array Nat :=
  #[261920, 261929, 261952, 261961, 261984, 261993, 262004, 262019, 262044, 262051, 262076, 262131,
    262136, 262145, 262192, 262197, 262300, 262305, 262380, 262385, 262392, 262397, 262456, 262465,
    262520, 262657, 263148, 263171, 263180, 263199, 263376, 263391, 263740, 263747, 263796, 263811,
    263812, 264003, 264184, 264705, 264820, 264833, 265028, 265091, 265200, 265217, 265347, 265360]

private def ucBlock23 : Array Nat :=
  #[265397, 265479, 265481, 265515, 265516, 265537, 265691, 265708, 265729, 265848, 265855, 265857,
    266000, 266017, 266051, 266072, 266241, 266872, 266882, 266920, 266945, 267088, 267105, 267248,
    267265, 267424, 267457, 267664, 267711, 267713, 267756, 267761, 267820, 267825, 267852, 267857,
    267864, 267869, 267912, 267917, 267976, 267981, 268008, 268013, 268020, 268033, 268240, 268289]

private def ucBlock24 : Array Nat :=
  #[269532, 269569, 269656, 269697, 269728, 269825, 269848, 269853, 270020, 270025, 270060, 270337,
    270360, 270369, 270372, 270377, 270552, 270557, 270564, 270577, 270580, 270589, 270680, 270687,
    270721, 270815, 270849, 270972, 271007, 271040, 271233, 271308, 271313, 271320, 271343, 271361,
    271451, 271472, 271487, 271489, 271592, 271615, 271617, 271720, 271873, 272096, 272115, 272121]

private def ucBlock25 : Array Nat :=
  #[272131, 272192, 272203, 272385, 272391, 272400, 272407, 272412, 272435, 272449, 272464, 272469,
    272480, 272485, 272600, 272611, 272620, 272639, 272676, 272707, 272740, 272769, 272887, 272897,
    273015, 273024, 273153, 273187, 273189, 273303, 273308, 273327, 273372, 273409, 273624, 273639,
    273665, 273752, 273763, 273793, 273868, 273891, 273921, 273992, 274023, 274036, 274087, 274112]

private def ucBlock26 : Array Nat :=
  #[274433, 274724, 274945, 275148, 275201, 275404, 275435, 275457, 275603, 275616, 275650, 275688,
    275714, 275753, 275864, 275879, 275901, 275992, 276027, 276032, 276867, 276988, 276993, 277160,
    277167, 277176, 277185, 277192, 277257, 277280, 277315, 277348, 277483, 277505, 277623, 277661,
    277664, 277697, 277787, 277864, 277953, 278027, 278056, 278209, 278295, 278320, 278401, 278492]

private def ucBlock27 : Array Nat :=
  #[278531, 278541, 278755, 278840, 278859, 278938, 278979, 278981, 278991, 278997, 279000, 279039,
    279053, 279235, 279284, 279291, 279308, 279361, 279460, 279490, 279528, 279555, 279565, 279711,
    279764, 279770, 279811, 279825, 279831, 279837, 279840, 279873, 280015, 280025, 280028, 280067,
    280077, 280271, 280325, 280343, 280386, 280425, 280431, 280433, 280439, 280448, 280455, 280532]

private def ucBlock28 : Array Nat :=
  #[280577, 280648, 280653, 280755, 280829, 280839, 280840, 281089, 281116, 281121, 281124, 281129,
    281144, 281149, 281208, 281213, 281255, 281256, 281281, 281471, 281516, 281538, 281576, 281603,
    281616, 281621, 281652, 281661, 281668, 281677, 281764, 281769, 281796, 281801, 281808, 281813,
    281832, 281839, 281845, 281851, 281876, 281887, 281892, 281903, 281912, 281921, 281924, 281951]

private def ucBlock29 : Array Nat :=
  #[281952, 281973, 281995, 282000, 282011, 282036, 282051, 282068, 282113, 282152, 282157, 282160,
    282169, 282172, 282177, 282328, 282333, 282339, 282372, 282379, 282380, 282391, 282392, 282399,
    282412, 282419, 282437, 282443, 282445, 282451, 282456, 282463, 282468, 282503, 282508, 282625,
    282839, 282909, 282927, 282946, 282987, 282992, 282999, 283005, 283016, 283137, 283331, 283409]

private def ucBlock30 : Array Nat :=
  #[283419, 283421, 283424, 283458, 283496, 284161, 284351, 284376, 284387, 284513, 284531, 284536,
    284673, 284867, 284945, 284948, 284994, 285032, 285059, 285108, 285185, 285359, 285409, 285415,
    285416, 285442, 285480, 285506, 285584, 285697, 285804, 285815, 285872, 285890, 285931, 285953,
    285980, 286721, 286899, 286960, 287361, 287618, 287659, 287692, 287741, 287772, 287781, 287784]

private def ucBlock31 : Array Nat :=
  #[287793, 287824, 287829, 287836, 287841, 287939, 287960, 287967, 287972, 287983, 287997, 288003,
    288005, 288011, 288028, 288066, 288104, 288385, 288416, 288425, 288583, 288608, 288619, 288645,
    288651, 288653, 288659, 288660, 288769, 288775, 288813, 288975, 289001, 289007, 289056, 289089,
    289095, 289137, 289323, 289397, 289403, 289420, 289473, 289764, 289795, 289832, 290179, 290208]

private def ucBlock32 : Array Nat :=
  #[290561, 290695, 290696, 290754, 290792, 290817, 290852, 290857, 291007, 291036, 291043, 291073,
    291079, 291096, 291138, 291179, 291252, 291267, 291273, 291392, 291403, 291488, 291495, 291548,
    291841, 291868, 291873, 291880, 291885, 292039, 292060, 292075, 292076, 292083, 292088, 292095,
    292121, 292127, 292128, 292162, 292200, 292225, 292248, 292253, 292260, 292265, 292395, 292412]

private def ucBlock33 : Array Nat :=
  #[292419, 292424, 292431, 292449, 292452, 292482, 292520, 292545, 292720, 292738, 292776, 293761,
    293839, 293860, 293891, 293897, 293903, 293905, 293956, 293961, 294099, 294124, 294139, 294210,
    294251, 294252, 294593, 294596, 294659, 294856, 294911, 294913, 298600, 299011, 299452, 299459,
    299476, 299521, 300304, 310849, 311239, 311244, 311297, 315584, 315651, 315653, 315679, 315736]

private def ucBlock34 : Array Nat :=
  #[315777, 331756, 331777, 334108, 361473, 361595, 361666, 361704, 368641, 370916, 370945, 371068,
    371074, 371112, 371131, 371137, 371452, 371458, 371496, 371521, 371640, 371651, 371672, 371713,
    371907, 371969, 371987, 371992, 372034, 372072, 372079, 372104, 372109, 372192, 372213, 372288,
    374017, 374199, 374210, 374248, 375041, 375299, 375404, 375425, 375524, 375533, 375632, 375809]

private def ucBlock35 : Array Nat :=
  #[376108, 376127, 376129, 376135, 376352, 376383, 376397, 376448, 376705, 376715, 376717, 376723,
    376724, 376771, 376777, 376787, 376796, 376833, 406360, 406525, 406652, 407041, 407500, 442305,
    442320, 442325, 442352, 442357, 442364, 442369, 443532, 443593, 443596, 443713, 443724, 443733,
    443736, 443793, 443808, 443841, 445424, 454657, 455084, 455105, 455156, 455169, 455204, 455233]

private def ucBlock36 : Array Nat :=
  #[455272, 455283, 455296, 471043, 472002, 472043, 472052, 472067, 473808, 473835, 473924, 473987,
    474052, 474115, 474296, 474307, 474396, 474435, 474896, 475139, 476120, 476163, 476316, 476327,
    476620, 476655, 477100, 477187, 477464, 477955, 478032, 478083, 478160, 478211, 478556, 478595,
    478692, 479233, 479572, 479577, 479860, 479865, 479872, 479881, 479884, 479893, 479900, 479909]

private def ucBlock37 : Array Nat :=
  #[479924, 479929, 479976, 479981, 479984, 479989, 480016, 480021, 480280, 480285, 480300, 480309,
    480340, 480345, 480372, 480377, 480488, 480493, 480508, 480513, 480532, 480537, 480540, 480553,
    480580, 480585, 481944, 481953, 482055, 482057, 482159, 482161, 482287, 482289, 482391, 482393,
    482519, 482521, 482623, 482625, 482751, 482753, 482855, 482857, 482983, 482985, 483087, 483089]

private def ucBlock38 : Array Nat :=
  #[483120, 483130, 483331, 485936, 485999, 486016, 486023, 486080, 490497, 490620, 490645, 490668,
    491523, 491548, 491555, 491620, 491631, 491656, 491663, 491668, 491675, 491692, 491713, 491960,
    492095, 492096, 492545, 492724, 492739, 492765, 492792, 492802, 492840, 492857, 492863, 492864,
    494145, 494267, 494268, 494337, 494515, 494530, 494568, 494591, 494592, 496449, 496563, 496578]

private def ucBlock39 : Array Nat :=
  #[496616, 497473, 497595, 497601, 497606, 497644, 497663, 497664, 498433, 498556, 498561, 498575,
    498577, 498587, 498589, 498619, 498625, 498647, 498648, 498681, 498688, 499585, 499612, 499617,
    499632, 499637, 499644, 499649, 499708, 499713, 500500, 500511, 500572, 500737, 501011, 501037,
    501040, 501058, 501096, 501115, 501120, 504263, 504532, 504839, 505080, 505857, 505872, 505877]

private def ucBlock40 : Array Nat :=
  #[505984, 505989, 505996, 506001, 506004, 506013, 506016, 506021, 506060, 506065, 506080, 506085,
    506088, 506093, 506096, 506121, 506124, 506141, 506144, 506149, 506152, 506157, 506160, 506165,
    506176, 506181, 506188, 506193, 506196, 506205, 506208, 506213, 506216, 506221, 506224, 506229,
    506232, 506237, 506240, 506245, 506252, 506257, 506260, 506269, 506284, 506289, 506316, 506321]

private def ucBlock41 : Array Nat :=
  #[506336, 506341, 506356, 506361, 506364, 506369, 506408, 506413, 506480, 506501, 506512, 506517,
    506536, 506541, 506608, 506819, 506824, 507907, 508080, 508099, 508496, 508547, 508604, 508615,
    508672, 508679, 508736, 508743, 508888, 508931, 509624, 509851, 509964, 510019, 510192, 510211,
    510244, 510275, 510280, 510339, 510360, 510979, 514916, 514931, 514996, 515011, 515060, 515075]

private def ucBlock42 : Array Nat :=
  #[515944, 515971, 516016, 516035, 516036, 516099, 516144, 516163, 516384, 516419, 516456, 516483,
    516640, 516675, 516792, 516803, 516848, 516867, 516872, 516931, 516964, 517123, 518496, 518531,
    518584, 518595, 518644, 518659, 518700, 518715, 518940, 518947, 518948, 518967, 519028, 519039,
    519084, 519103, 519140, 519171, 519756, 519763, 520130, 520171, 520172, 524289, 695168, 695297]

private def ucBlock43 : Array Nat :=
  #[712824, 712833, 735928, 735937, 765828, 765889, 768376, 778241, 780408, 786433, 806188, 806209,
    840168, 3671043, 3672000]

private def unicodeTable : Array Nat :=
  ucBlock0 ++ ucBlock1 ++ ucBlock2 ++ ucBlock3 ++ ucBlock4 ++ ucBlock5 ++ ucBlock6 ++ ucBlock7 ++ ucBlock8 ++ ucBlock9 ++ ucBlock10 ++ ucBlock11 ++ ucBlock12 ++ ucBlock13 ++ ucBlock14 ++ ucBlock15 ++ ucBlock16 ++ ucBlock17 ++ ucBlock18 ++ ucBlock19 ++ ucBlock20 ++ ucBlock21 ++ ucBlock22 ++ ucBlock23 ++ ucBlock24 ++ ucBlock25 ++ ucBlock26 ++ ucBlock27 ++ ucBlock28 ++ ucBlock29 ++ ucBlock30 ++ ucBlock31 ++ ucBlock32 ++ ucBlock33 ++ ucBlock34 ++ ucBlock35 ++ ucBlock36 ++ ucBlock37 ++ ucBlock38 ++ ucBlock39 ++ ucBlock40 ++ ucBlock41 ++ ucBlock42 ++ ucBlock43

private def upperBound (a : Array Nat) (key : Nat) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | fuel+1, l, h =>
    if l ≥ h then l else
      let m := (l + h) / 2
      if a[m]?.getD 0 ≤ key then upperBound a key fuel (m+1) h
      else upperBound a key fuel l m

private def unicodeClass (c : Nat) : Nat :=
  let j := upperBound unicodeTable (4*c+3) unicodeTable.size 0 unicodeTable.size
  if j == 0 then 0 else unicodeTable[j-1]?.getD 0 % 4

private def continuationByte (b : Nat) : Bool := 0x80 ≤ b && b < 0xC0

-- Decode one scalar without altering the original bytes. EOF has width zero.
-- The caller skips a single file-initial BOM before entering the token loop.
private def scalar (d : ByteArray) (i : Nat) : Except Fault (Nat × Nat) :=
  let b := byte d i
  let invalid : Except Fault (Nat × Nat) := .error (i, "illegal UTF-8 encoding")
  if b == 256 then .ok (0x110000, i)
  else if b == 0 then .error (i, "illegal character NUL")
  else if b < 0x80 then .ok (b, i+1)
  else
    let c := byte d (i+1)
    if i == 0 && ((b == 0xFE && c == 0xFF) || (b == 0xFF && c == 0xFE)) then
      .error (i, "illegal UTF-8 encoding")
    else if b < 0xC2 || b > 0xF4 || !continuationByte c then invalid
    else if b < 0xE0 then .ok ((b-0xC0)*64 + c-0x80, i+2)
    else
      let e := byte d (i+2)
      if !continuationByte e || (b == 0xE0 && c < 0xA0) ||
          (b == 0xED && c ≥ 0xA0) then invalid
      else if b < 0xF0 then
        let cp := ((b-0xE0)*64 + (c-0x80))*64 + (e-0x80)
        if cp == 0xFEFF then .error (i, "illegal byte order mark")
        else .ok (cp, i+3)
      else
        let f := byte d (i+3)
        if !continuationByte f || (b == 0xF0 && c < 0x90) ||
            (b == 0xF4 && c ≥ 0x90) then invalid
        else .ok ((((b-0xF0)*64 + (c-0x80))*64 + (e-0x80))*64 + (f-0x80), i+4)

private def hexChar (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48+n else 55+n)

private def displayRune (c : Nat) : String :=
  let w := if c < 0x10000 then 4 else if c < 0x100000 then 5 else 6
  let ds := (List.range w).reverse.map (fun k => hexChar (c / 16^k % 16))
  let p := "U+" ++ String.ofList ds
  if (32 ≤ c && c < 127) || (128 ≤ c && unicodeClass c != 0) then
    p ++ " '" ++ String.singleton (Char.ofNat c) ++ "'"
  else p

private def keyword : String → Bool
  | "break" | "case" | "chan" | "const" | "continue" | "default"
  | "defer" | "else" | "fallthrough" | "for" | "func" | "go"
  | "goto" | "if" | "import" | "interface" | "map" | "package"
  | "range" | "return" | "select" | "struct" | "switch" | "type"
  | "var" => true
  | _ => false

private def endsKeyword : String → Bool
  | "break" | "continue" | "fallthrough" | "return" => true
  | _ => false

private def identEnd (d : ByteArray) : Nat → Nat → Except Fault Nat
  | 0, i => .ok i
  | fuel+1, i => do
    let b := byte d i
    if asciiLetter b || b == 95 || decimal b then
      identEnd d fuel (i+1)
    else if b < 128 || b == 256 then return i
    else
      let (cp, j) ← scalar d i
      let k := unicodeClass cp
      if k == 1 || k == 2 then identEnd d fuel j else return i

private inductive NumberForm
  | dec | leadingZero | bin | oct | hex
  deriving BEq

private def baseOf : NumberForm → Nat
  | .dec => 10
  | .leadingZero | .oct => 8
  | .bin => 2
  | .hex => 16

private def baseName : NumberForm → String
  | .dec => "decimal literal"
  | .leadingZero | .oct => "octal literal"
  | .bin => "binary literal"
  | .hex => "hexadecimal literal"

private def numberStart (d : ByteArray) (i : Nat) : NumberForm × Nat :=
  if byte d i != 48 then (.dec, i) else
    match byte d (i+1) with
    | 66 | 98 => (.bin, i+2)
    | 79 | 111 => (.oct, i+2)
    | 88 | 120 => (.hex, i+2)
    | _ => (.leadingZero, i+1)

private structure DigitRun where
  stop : Nat
  hasDigits : Bool
  badDigit : Option Nat
  separators : Bool

-- Consume even out-of-base decimal digits so the diagnostic can name one,
-- and so a leading-zero mantissa can subsequently turn out to be decimal.
private def digitsAux (d : ByteArray) (base : Nat) :
    Nat → Nat → Bool → Option Nat → Bool → DigitRun
  | 0, i, had, bad, sep => ⟨i, had, bad, sep⟩
  | fuel+1, i, had, bad, sep =>
    let b := byte d i
    if b == 95 then digitsAux d base fuel (i+1) had bad true
    else
      let v := digitVal b
      if v < (if base == 16 then 16 else 10) then
        let bad' := if bad.isNone && v ≥ base then some i else bad
        digitsAux d base fuel (i+1) true bad' sep
      else ⟨i, had, bad, sep⟩

private def digits (d : ByteArray) (i base : Nat) : DigitRun :=
  digitsAux d base (d.size-i) i false none false

private def sepError (d : ByteArray) (l h : Nat) (form : NumberForm) : Option Nat := Id.run do
  let explicitBase := form != .dec && form != .leadingZero
  let start := if explicitBase then l+2 else l
  -- 0: other; 1: digit (including a base prefix); 2: underscore.
  let mut prev := if explicitBase then 1 else 0
  for j in [start:h] do
    let b := byte d j
    if b == 95 then
      if prev != 1 then return some j
      prev := 2
    else if decimal b || (form == .hex && digitVal b < 16) then
      prev := 1
    else
      if prev == 2 then return some (j-1)
      prev := 0
  return if prev == 2 then some (h-1) else none

private def singleQuoted (c : Nat) : String :=
  "'" ++ String.singleton (Char.ofNat c) ++ "'"

private def numberEnd (d : ByteArray) (i : Nat) : Except Fault Nat := do
  let (form, start) := numberStart d i
  let whole := digits d start (baseOf form)
  let mut p := whole.stop
  let mut had := whole.hasDigits || form == .leadingZero
  let mut sep := whole.separators
  let mut floating := false
  if byte d p == 46 then
    if form == .bin || form == .oct then
      throw (p, "invalid radix point in " ++ baseName form)
    floating := true
    let frac := digits d (p+1) (baseOf form)
    had := had || frac.hasDigits
    sep := sep || frac.separators
    p := frac.stop
  if !had then throw (p, baseName form ++ " has no digits")
  let e := byte d p
  let decExp := e == 101 || e == 69
  if decExp || e == 112 || e == 80 then
    if decExp && form != .dec && form != .leadingZero then
      throw (p, singleQuoted e ++ " exponent requires decimal mantissa")
    if !decExp && form != .hex then
      throw (p, singleQuoted e ++ " exponent requires hexadecimal mantissa")
    floating := true
    p := p+1
    if byte d p == 43 || byte d p == 45 then p := p+1
    let exponent := digits d p 10
    sep := sep || exponent.separators
    p := exponent.stop
    if !exponent.hasDigits then throw (p, "exponent has no digits")
  else if form == .hex && floating then
    throw (p, "hexadecimal mantissa requires a 'p' exponent")
  let imaginary := byte d p == 105
  if imaginary then p := p+1
  if !floating && !(imaginary && form == .leadingZero) then
    if let some j := whole.badDigit then
      throw (j, "invalid digit " ++ singleQuoted (byte d j) ++ " in " ++ baseName form)
  if sep then
    if let some j := sepError d i p form then
      throw (j, "'_' must separate successive digits")
  return p

private def escapeDigits (d : ByteArray) (radix : Nat) : Nat → Nat → Nat → Except Fault (Nat × Nat)
  | 0, i, x => .ok (x, i)
  | n+1, i, x => do
    let (c, j) ← scalar d i
    if c == 0x110000 then throw (i, "escape sequence not terminated")
    let v := digitVal c
    if v ≥ radix then
      throw (i, "illegal character " ++ displayRune c ++ " in escape sequence")
    escapeDigits d radix n j (x*radix + v)

-- i is the byte immediately following the backslash.
private def escapeEnd (d : ByteArray) (q i : Nat) : Except Fault Nat := do
  let (c, j) ← scalar d i
  if c == 0x110000 then throw (i, "escape sequence not terminated")
  if c == q || c == 92 || c == 97 || c == 98 || c == 102 ||
      c == 110 || c == 114 || c == 116 || c == 118 then return j
  let (n, radix, pos, bound) ←
    if 48 ≤ c && c ≤ 55 then pure (3, 8, i, 255)
    else if c == 120 then pure (2, 16, j, 255)
    else if c == 117 then pure (4, 16, j, 0x10FFFF)
    else if c == 85 then pure (8, 16, j, 0x10FFFF)
    else throw (i, "unknown escape sequence")
  let (v, stop) ← escapeDigits d radix n pos 0
  if v > bound || (0xD800 ≤ v && v < 0xE000) then
    throw (i, "escape sequence is invalid Unicode code point")
  return stop

private def notTerminated (q : Nat) : String :=
  if q == 39 then "rune literal not terminated"
  else if q == 96 then "raw string literal not terminated"
  else "string literal not terminated"

private def quoteAux (d : ByteArray) (start q : Nat) : Nat → Nat → Nat → Except Fault Nat
  | 0, _, _ => .error (start, notTerminated q)
  | fuel+1, i, count => do
    let b := byte d i
    if b == 256 || (b == 10 && q != 96) then throw (start, notTerminated q)
    if b == q then
      if q == 39 && count != 1 then throw (start, "illegal rune literal")
      return i+1
    if b == 92 && q != 96 then
      let j ← escapeEnd d q (i+1)
      quoteAux d start q fuel j (count+1)
    else if 0 < b && b < 128 then quoteAux d start q fuel (i+1) (count+1)
    else
      let (_, j) ← scalar d i
      quoteAux d start q fuel j (count+1)

private def lineEnd (d : ByteArray) : Nat → Nat → Except Fault Nat
  | 0, i => .ok i
  | fuel+1, i => do
    let b := byte d i
    if b == 10 || b == 256 then return i
    if 0 < b && b < 128 then lineEnd d fuel (i+1)
    else
      let (_, j) ← scalar d i
      lineEnd d fuel j

private def blockEnd (d : ByteArray) (start : Nat) :
    Nat → Nat → Option Nat → Except Fault (Nat × Option Nat)
  | 0, _, _ => .error (start, "comment not terminated")
  | fuel+1, i, lf => do
    let b := byte d i
    if b == 256 then throw (start, "comment not terminated")
    if b == 42 && byte d (i+1) == 47 then return (i+2, lf)
    let lf' := if b == 10 && lf.isNone then some i else lf
    if 0 < b && b < 128 then blockEnd d start fuel (i+1) lf'
    else
      let (_, j) ← scalar d i
      blockEnd d start fuel j lf'

private def opWidth (d : ByteArray) (i : Nat) : Nat :=
  let a := Char.ofNat (byte d i)
  let b := Char.ofNat (byte d (i+1))
  let c := Char.ofNat (byte d (i+2))
  match a with
  | '.' => if b == '.' && c == '.' then 3 else 1
  | '&' => if b == '^' then (if c == '=' then 3 else 2)
           else if b == '&' || b == '=' then 2 else 1
  | '<' | '>' => if b == a then (if c == '=' then 3 else 2)
                 else if b == '=' || (a == '<' && b == '-') then 2 else 1
  | '+' | '-' | '|' => if b == a || b == '=' then 2 else 1
  | '*' | '/' | '%' | '^' | '!' | '=' | ':' => if b == '=' then 2 else 1
  | '(' | ')' | '[' | ']' | '{' | '}' | ',' | ';' | '~' => 1
  | _ => 0

private inductive Piece
  | gap (stop : Nat) (firstLF : Option Nat)
  | real (t : Token) (endsLine : Bool)

private def wordPiece (d : ByteArray) (i next : Nat) : Except Fault Piece := do
  let j ← identEnd d (d.size-next) next
  let x := slice d i j
  let kw := keyword x
  return .real ⟨x, (if kw then "kw" else "ident"), i, j⟩ (!kw || endsKeyword x)

private def endOp : String → Bool
  | ")" | "]" | "}" | "++" | "--" => true
  | _ => false

private def nextPiece (d : ByteArray) (i : Nat) : Except Fault Piece := do
  let b := byte d i
  if b == 10 then return .gap (i+1) (some i)
  if b == 9 || b == 32 || b == 13 then return .gap (i+1) none
  if asciiLetter b || b == 95 then return ← wordPiece d i (i+1)
  if decimal b || (b == 46 && decimal (byte d (i+1))) then
    let j ← numberEnd d i
    return .real ⟨slice d i j, "literal", i, j⟩ true
  if b == 34 || b == 39 || b == 96 then
    let j ← quoteAux d i b (d.size-i-1) (i+1) 0
    return .real ⟨slice d i j, "literal", i, j⟩ true
  if b == 47 && byte d (i+1) == 47 then
    let j ← lineEnd d (d.size-i-2) (i+2)
    return .gap j none
  if b == 47 && byte d (i+1) == 42 then
    let (j, lf) ← blockEnd d i (d.size-i-2) (i+2) none
    return .gap j lf
  let w := opWidth d i
  if w > 0 then
    let x := slice d i (i+w)
    return .real ⟨x, "op", i, i+w⟩ (endOp x)
  let (cp, j) ← scalar d i
  if b ≥ 128 && unicodeClass cp == 1 then return ← wordPiece d i j
  if cp == 0x201C || cp == 0x201D then
    throw (i, "curly quotation mark " ++ String.singleton (Char.ofNat cp) ++ " (use neutral \")")
  throw (i, "illegal character " ++ displayRune cp)

private def finishLine (pending : Bool) (p : Nat) (out : Toks) : Toks :=
  if pending then out.push ⟨";", "semi", p, p⟩ else out

-- Each piece consumes at least one byte; semicolons do not require a
-- separate iteration. Only LF (not CR) and EOF can trigger insertion.
private def collect (d : ByteArray) : Nat → Nat → Bool → Toks → Except Fault Toks
  | 0, _, pending, out => .ok (finishLine pending d.size out)
  | fuel+1, i, pending, out => do
    if i ≥ d.size then return finishLine pending d.size out
    match ← nextPiece d i with
    | .gap j none => collect d fuel j pending out
    | .gap j (some lf) => collect d fuel j false (finishLine pending lf out)
    | .real t endsLine => collect d fuel t.hi endsLine (out.push t)

/-- Lex Go source using physical, half-open byte offsets. Real tokens keep
their exact input spelling; an inserted semicolon occupies zero bytes. -/
def scan (s : Source) : Except String Toks :=
  let d := s.data
  let bom := byte d 0 == 0xEF && byte d 1 == 0xBB && byte d 2 == 0xBF
  let start := if bom then 3 else 0
  match collect d (d.size-start) start false #[] with
  | .ok ts => .ok ts
  | .error (p, msg) =>
    .error (s.path ++ ":" ++ toString (lineOf s p) ++ ":" ++ toString (colOf s p) ++ ": " ++ msg)

-- Recovery tokens are used only to order and count diagnostics. A file with
-- scanner faults is never added to the clone index.
structure Problem where
  pos : Nat
  token : Nat
  message : String
  deriving Inhabited

private def badEnd (d : ByteArray) (i : Nat) : Nat := Id.run do
  let b := byte d i
  if b == 34 || b == 39 || b == 96 then
    let mut escaped := false
    for j in [i+1:d.size] do
      let c := byte d j
      if c == 10 && b != 96 then return j
      if escaped then escaped := false; continue
      if c == 92 && b != 96 then escaped := true; continue
      if c == b then return j+1
    return d.size
  if b == 47 && byte d (i+1) == 42 then
    for j in [i+2:d.size] do
      if byte d j == 42 && byte d (j+1) == 47 then return j+2
    return d.size
  if b == 47 && byte d (i+1) == 47 then
    for j in [i+2:d.size] do
      if byte d j == 10 then return j
    return d.size
  if decimal b || (b == 46 && decimal (byte d (i+1))) then
    for j in [i+1:d.size] do
      let c := byte d j
      if !(asciiLetter c || decimal c || c == 95 || c == 46) then return j
    return d.size
  if byte d i == 0xEF && byte d (i+1) == 0xBB && byte d (i+2) == 0xBF then return i+3
  if let .ok (_,j) := scalar d i then return j
  return i+1

def recover (s : Source) : Toks × List Problem := Id.run do
  let d := s.data
  let mut i := if byte d 0 == 0xEF && byte d 1 == 0xBB && byte d 2 == 0xBF then 3 else 0
  let mut pending := false
  let mut out := #[]
  let mut errs := []
  for _ in [:d.size] do
    if i >= d.size then break
    match nextPiece d i with
    | .ok (.gap j none) => i := j
    | .ok (.gap j (some lf)) =>
      out := finishLine pending lf out
      pending := false
      i := j
    | .ok (.real t endsLine) =>
      out := out.push t
      pending := endsLine
      i := t.hi
    | .error (p,msg) =>
      let readFault := msg == "illegal character NUL" || msg == "illegal UTF-8 encoding" || msg == "illegal byte order mark"
      if readFault && p == i then
        -- Decoding one rune of lookahead may already have diagnosed this
        -- while scanning the previous token. Invalid bytes and NUL then also
        -- produce an illegal token; an unexpected BOM is reported just once.
        let predicted := match out.back? with
          | some t => t.hi == i || (t.tag == "semi" && t.lo+1 == i)
          | none => false
        let atIndex := if predicted then out.size-1 else out.size
        errs := ⟨p,atIndex,msg⟩ :: errs
        if msg != "illegal byte order mark" then errs := ⟨p,out.size,msg⟩ :: errs
      else errs := ⟨p,out.size,msg⟩ :: errs
      let b := byte d i
      let j := badEnd d i
      if !(b == 47 && (byte d (i+1) == 42 || byte d (i+1) == 47)) then
        let lit := (b == 34 || b == 39 || b == 96 || decimal b || b == 46)
        out := out.push ⟨slice d i j, if lit then "literal" else "bad", i,j⟩
        if lit then pending := true
      i := j
  return (finishLine pending d.size out, errs.reverse)

end Dupl.Lex
