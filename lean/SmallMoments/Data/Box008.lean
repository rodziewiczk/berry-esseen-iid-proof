module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box008
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨2500,3750,10500,11000⟩
def d : ℤ := 144
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-575), (-42612), (some ⟨3048, (-21674), (-3118), (-26016)⟩)⟩ .empty) ⟨(-470), (-42196), (some ⟨6205, (-43584), (-6375), (-10813)⟩)⟩ (.node .empty ⟨(-425), (-41781), (some ⟨9707, (-58023), (-10191), 0⟩)⟩ .empty)) ⟨(-405), (-41161), (some ⟨11938, (-66763), (-12650), 6621⟩)⟩ (.node (.node .empty ⟨(-396), (-40841), (some ⟨12975, (-71859), (-13815), 10423⟩)⟩ .empty) ⟨(-387), (-40461), (some ⟨14131, (-77521), (-15118), 14654⟩)⟩ (.node .empty ⟨(-378), (-40037), (some ⟨15422, (-84604), (-16499), 19736⟩)⟩ .empty)))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-362), (-39162), (some ⟨18141, (-99520), (-19408), 30440⟩)⟩ .empty) ⟨(-355), (-38708), (some ⟨19533, (-106142), (-20999), 35445⟩)⟩ (.node .empty ⟨(-347), (-38131), (some ⟨21300, (-114662), (-23008), 41856⟩)⟩ .empty)) ⟨(-341), (-37651), (some ⟨22774, (-122598), (-24601), 47588⟩)⟩ (.node (.node .empty ⟨(-335), (-37124), (some ⟨24390, (-131297), (-26346), 53872⟩)⟩ .empty) ⟨(-330), (-36647), (some ⟨25835, (-137788), (-28045), 58899⟩)⟩ (.node .empty ⟨(-324), (-36022), (some ⟨27754, (-148021), (-30127), 66316⟩)⟩ .empty)))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-369), (-39573), (some ⟨16878, (-92589), (-18057), 25466⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-369), (-39573), (some ⟨16878, (-92589), (-18057), 25466⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-309), (-34153), (some ⟨33432, (-176673), (-36468), 87518⟩)⟩ .empty) ⟨(-301), (-32950), (some ⟨37363, (-193881), (-40854), 100433⟩)⟩ (.node .empty ⟨(-296), (-32102), (some ⟨39899, (-205195), (-43842), 109204⟩)⟩ .empty)) ⟨(-292), (-31362), (some ⟨42166, (-216855), (-46333), 117737⟩)⟩ (.node (.node .empty ⟨(-288), (-30571), (some ⟨44504, (-226849), (-49148), 125637⟩)⟩ .empty) ⟨(-285), (-29936), (some ⟨46458, (-236809), (-51306), 132952⟩)⟩ (.node .empty ⟨(-282), (-29256), (some ⟨48402, (-244556), (-53719), 139275⟩)⟩ .empty)))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-276), (-27788), (some ⟨52919, (-267379), (-58733), 156097⟩)⟩ .empty) ⟨(-274), (-27254), (some ⟨54552, (-275632), (-60546), 162179⟩)⟩ (.node .empty ⟨(-272), (-26694), (some ⟨56077, (-280868), (-62554), 166780⟩)⟩ .empty)) ⟨(-270), (-26121), (some ⟨57843, (-289714), (-64525), 173324⟩)⟩ (.node (.node .empty ⟨(-267), (-25206), (some ⟨60433, (-300079), (-67754), 181787⟩)⟩ .empty) ⟨(-264), (-24231), (some ⟨63397, (-314801), (-71078), 192715⟩)⟩ (.node .empty ⟨(-261), (-23191), (some ⟨66565, (-330528), (-74629), 204389⟩)⟩ .empty)))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-279), (-28545), (some ⟨50592, (-255621), (-56150), 147430⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-279), (-28545), (some ⟨50592, (-255621), (-56150), 147430⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-316), (-35081), (some ⟨30588, (-161641), (-33365), 76586⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-316), (-35081), (some ⟨30588, (-161641), (-33365), 76586⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-255), (-20893), (some ⟨72984, (-356259), (-82667), 225423⟩)⟩ .empty) ⟨(-252), (-19623), (some ⟨76821, (-374989), (-87013), 239428⟩)⟩ (.node .empty ⟨(-249), (-18258), (some ⟨80574, (-390002), (-91740), 251735⟩)⟩ .empty)) ⟨(-246), (-16798), (some ⟨84572, (-405947), (-96789), 264833⟩)⟩ (.node (.node .empty ⟨(-243), (-15229), (some ⟨89265, (-428474), (-102160), 281803⟩)⟩ .empty) ⟨(-240), (-13540), (some ⟨93838, (-446694), (-107959), 296797⟩)⟩ (.node .empty ⟨(-237), (-11721), (some ⟨98725, (-466113), (-114176), 312810⟩)⟩ .empty)))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-231), (-7645), (some ⟨110163, (-515875), (-128082), 352083⟩)⟩ .empty) ⟨(-228), (-5359), (some ⟨116209, (-539809), (-135828), 371897⟩)⟩ (.node .empty ⟨(-225), (-2881), (some ⟨122684, (-565320), (-144169), 393097⟩)⟩ .empty)) ⟨(-222), (-197), (some ⟨129651, (-592690), (-153173), 415889⟩)⟩ (.node (.node .empty ⟨(-219), 2720, (some ⟨137132, (-621946), (-162896), 440344⟩)⟩ .empty) ⟨(-216), 5889, (some ⟨145206, (-653425), (-173421), 466715⟩)⟩ (.node .empty ⟨(-213), 9342, (some ⟨153901, (-687178), (-184822), 495097⟩)⟩ .empty)))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-234), (-9762), (some ⟨104527, (-493506), (-120886), 333602⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-234), (-9762), (some ⟨104527, (-493506), (-120886), 333602⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-209), 14435, (some ⟨165730, (-728694), (-201239), 532130⟩)⟩ .empty) ⟨(-207), 17212, (some ⟨172086, (-750920), (-210119), 552040⟩)⟩ (.node .empty ⟨(-205), 20167, (some ⟨178736, (-774066), (-219475), 572876⟩)⟩ .empty)) ⟨(-203), 23300, (some ⟨185740, (-798403), (-229358), 594828⟩)⟩ (.node (.node .empty ⟨(-201), 26634, (some ⟨193076, (-823780), (-239785), 617831⟩)⟩ .empty) ⟨(-198), 32036, (some ⟨205775, (-871519), (-257013), 658979⟩)⟩ (.node .empty ⟨(-195), 37965, (some ⟨218732, (-906413), (-275699), 693081⟩)⟩ .empty)))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-189), 51670, (some ⟨242266, (-969062), (-314528), 761590⟩)⟩ .empty) ⟨(-186), 59581, (some ⟨256511, (-1011989), (-337073), 804918⟩)⟩ (.node .empty ⟨(-183), 68305, (some ⟨268767, (-1039007), (-359735), 839878⟩)⟩ .empty)) ⟨(-180), 77936, (some ⟨281572, (-1067009), (-384042), 876906⟩)⟩ (.node (.node .empty ⟨(-177), 88560, (some ⟨295042, (-1096426), (-410193), 916419⟩)⟩ .empty) ⟨(-174), 100282, (some ⟨305236, (-1105775), (-435636), 944702⟩)⟩ (.node .empty ⟨(-171), 113202, (some ⟨316930, (-1113119), (-463617), 972640⟩)⟩ .empty)))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-192), 44488, (some ⟨231333, (-945030), (-295013), 731143⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-192), 44488, (some ⟨231333, (-945030), (-295013), 731143⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-211), 11811, (some ⟨159685, (-707528), (-192821), 513205⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-211), 11811, (some ⟨159685, (-707528), (-192821), 513205⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-258), (-22078), (some ⟨69678, (-343026), (-78521), 214595⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-258), (-22078), (some ⟨69678, (-343026), (-78521), 214595⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-167), 132470, (some ⟨327689, (-1110287), (-499888), 1004777⟩)⟩ .empty) ⟨(-165), 143034, (some ⟨328204, (-1086468), (-515409), 1006805⟩)⟩ (.node .empty ⟨(-163), 154254, (some ⟨328309, (-1062392), (-531220), 1009074⟩)⟩ .empty)) ⟨(-161), 166144, (some ⟨323099, (-1016957), (-543444), 997023⟩)⟩ (.node (.node .empty ⟨(-159), 178706, (some ⟨317394, (-972441), (-555752), 985688⟩)⟩ .empty) ⟨(-157), 191947, (some ⟨306259, (-909304), (-564058), 961181⟩)⟩ (.node .empty ⟨(-155), 205848, (some ⟨294630, (-848535), (-572287), 938043⟩)⟩ .empty)))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-153), 220378, (some ⟨273271, (-756751), (-572413), 891689⟩)⟩ .empty) ⟨(-152), 227865, (some ⟨263389, (-712270), (-573028), 868869⟩)⟩ (.node .empty ⟨(-151), 235491, (some ⟨252725, (-670835), (-573112), 848264⟩)⟩ .empty)) ⟨(-150), 243244, (some ⟨237808, (-617015), (-569369), 817900⟩)⟩ (.node (.node .empty ⟨(-149), 251113, (some ⟨223256, (-566506), (-565870), 789548⟩)⟩ .empty) ⟨(-148), 259087, (some ⟨205073, (-506967), (-558939), 753562⟩)⟩ (.node .empty ⟨(-147), 267153, (some ⟨187969, (-451126), (-552732), 719636⟩)⟩ .empty)))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-154), 213036, (some ⟨283941, (-801715), (-572343), 914341⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-154), 213036, (some ⟨283941, (-801715), (-572343), 914341⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-145), 283490, (some ⟨144912, (-327327), (-531635), 639501⟩)⟩ .empty) ⟨(-144), 291727, (some ⟨120922, (-263829), (-518286), 596317⟩)⟩ (.node .empty ⟨(-143), 299987, (some ⟨98836, (-208531), (-506458), 558786⟩)⟩ .empty)) ⟨(-142), 308248, (some ⟨74192, (-149948), (-491707), 516953⟩)⟩ (.node (.node .empty ⟨(-141), 316497, (some ⟨50567, (-97741), (-477606), 479195⟩)⟩ .empty) ⟨(-140), 324724, (some ⟨26167, (-48153), (-462340), 442047⟩)⟩ (.node .empty ⟨(-139), 332943, (some ⟨6227, (-10771), (-451271), 414822⟩)⟩ .empty)))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-137), 349759, (some ⟨0, 0, (-464500), 423530⟩)⟩ .empty) ⟨(-136), 358532, (some ⟨0, 0, (-474822), 433852⟩)⟩ (.node .empty ⟨(-135), 367568, (some ⟨0, 0, (-485452), 444482⟩)⟩ .empty)) ⟨(-134), 376875, (some ⟨0, 0, (-496401), 455431⟩)⟩ (.node (.node .empty ⟨(-133), 386464, (some ⟨0, 0, (-507683), 466713⟩)⟩ .empty) ⟨(-132), 390179, (some ⟨(-398930), 182949, (-40970), 0⟩)⟩ (.node .empty ⟨(-131), 394716, none⟩ .empty)))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-138), 341238, (some ⟨0, 0, (-454475), 413505⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-138), 341238, (some ⟨0, 0, (-454475), 413505⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-146), 275292, (some ⟨164104, (-381144), (-540105), 673525⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-146), 275292, (some ⟨164104, (-381144), (-540105), 673525⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-129), 400806, none⟩ .empty) ⟨(-128), 403879, none⟩ (.node .empty ⟨(-127), 406970, none⟩ .empty)) ⟨(-126), 410080, none⟩ (.node (.node .empty ⟨(-125), 413208, none⟩ .empty) ⟨(-124), 416353, none⟩ (.node .empty ⟨(-123), 419517, none⟩ .empty)))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-121), 425897, none⟩ .empty) ⟨(-120), 429114, none⟩ (.node .empty ⟨(-119), 432347, none⟩ .empty)) ⟨(-118), 434156, (some ⟨(-484426), 47951, 40970, 0⟩)⟩ (.node (.node .empty ⟨(-117), 436399, (some ⟨(-490213), 0, 54077, 13107⟩)⟩ .empty) ⟨(-116), 437811, (some ⟨(-502739), (-197238), 97747, 79177⟩)⟩ (.node .empty ⟨(-115), 438746, (some ⟨(-503775), (-224079), 101686, 90024⟩)⟩ .empty)))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-122), 422698, none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-122), 422698, none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-113), 440068, (some ⟨(-501397), (-308686), 109232, 126750⟩)⟩ .empty) ⟨(-112), 440540, (some ⟨(-500023), (-337654), 110617, 140732⟩)⟩ (.node .empty ⟨(-111), 440935, (some ⟨(-497152), (-360463), 110301, 151592⟩)⟩ .empty)) ⟨(-109), 441565, (some ⟨(-494141), (-396585), 110126, 170591⟩)⟩ (.node (.node .empty ⟨(-107), 442053, (some ⟨(-491256), (-424347), 109147, 185914⟩)⟩ .empty) ⟨(-105), 442449, (some ⟨(-488700), (-445848), 107888, 198211⟩)⟩ (.node .empty ⟨(-102), 442939, (some ⟨(-485393), (-470802), 105891, 212946⟩)⟩ .empty)))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-95), 443810, (some ⟨(-479086), (-512363), 101314, 238562⟩)⟩ .empty) ⟨(-89), 444412, (some ⟨(-473221), (-536327), 96792, 253344⟩)⟩ (.node .empty ⟨(-84), 444869, (some ⟨(-469887), (-554960), 93933, 265501⟩)⟩ .empty)) ⟨(-76), 445569, (some ⟨(-464950), (-581628), 89531, 283174⟩)⟩ (.node (.node .empty ⟨(-70), 446095, (some ⟨(-460053), (-597479), 85509, 293201⟩)⟩ .empty) ⟨(-63), 446726, (some ⟨(-455592), (-620025), 81345, 308494⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-99), 443346, (some ⟨(-482360), (-491397), 103791, 225491⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-99), 443346, (some ⟨(-482360), (-491397), 103791, 225491⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-114), 439487, (some ⟨(-502430), (-272070), 106427, 109978⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-114), 439487, (some ⟨(-502430), (-272070), 106427, 109978⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-130), 397752, none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-130), 397752, none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-169), 122535, (some ⟨322330, (-1111737), (-481420), 988390⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-169), 122535, (some ⟨322330, (-1111737), (-481420), 988390⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-53), 447696, (some ⟨(-449982), (-650278), 76141, 328713⟩)⟩ .empty) ⟨(-49), 448115, (some ⟨(-447265), (-664003), 73558, 338072⟩)⟩ (.node .empty ⟨(-45), 448553, (some ⟨(-444336), (-678499), 70744, 348027⟩)⟩ .empty)) ⟨(-41), 449018, (some ⟨(-441675), (-692645), 68239, 357545⟩)⟩ (.node (.node .empty ⟨(-37), 449509, (some ⟨(-437153), (-704983), 64506, 365346⟩)⟩ .empty) ⟨(-34), 449896, (some ⟨(-434718), (-717148), 62171, 373664⟩)⟩ (.node .empty ⟨(-30), 450442, (some ⟨(-431446), (-733889), 59056, 385031⟩)⟩ .empty)))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-22), 451651, (some ⟨(-422372), (-768004), 50947, 407792⟩)⟩ .empty) ⟨(-19), 452150, (some ⟨(-419782), (-782349), 48570, 417266⟩)⟩ (.node .empty ⟨(-15), 452864, (some ⟨(-415352), (-804190), 44299, 432240⟩)⟩ .empty)) ⟨(-11), 453635, (some ⟨(-410519), (-827850), 39623, 448504⟩)⟩ (.node (.node .empty ⟨(-7), 454475, (some ⟨(-406037), (-852207), 35474, 464688⟩)⟩ .empty) ⟨(-3), 455391, (some ⟨(-399397), (-875074), 29918, 479262⟩)⟩ (.node .empty ⟨0, 456134, (some ⟨(-394472), (-898101), 25085, 495298⟩)⟩ .empty)))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-26), 451026, (some ⟨(-427902), (-751831), 55663, 397259⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-26), 451026, (some ⟨(-427902), (-751831), 55663, 397259⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨6, 457783, (some ⟨(-383702), (-941926), 15723, 523847⟩)⟩ .empty) ⟨9, 458694, (some ⟨(-377637), (-969930), 9766, 543377⟩)⟩ (.node .empty ⟨11, 459334, (some ⟨(-374079), (-988557), 6460, 555812⟩)⟩ .empty)) ⟨13, 460001, (some ⟨(-368621), (-1003244), 2051, 564969⟩)⟩ (.node (.node .empty ⟨15, 460699, (some ⟨(-366037), (-1021984), 0, 576511⟩)⟩ .empty) ⟨17, 461462, (some ⟨(-365935), (-1044515), 0, 590233⟩)⟩ (.node .empty ⟨19, 462309, (some ⟨(-365259), (-1064473), 0, 601391⟩)⟩ .empty)))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨23, 464255, (some ⟨(-364817), (-1113454), 0, 630700⟩)⟩ .empty) ⟨24, 464796, (some ⟨(-364303), (-1123600), 0, 636001⟩)⟩ (.node .empty ⟨25, 465365, (some ⟨(-363792), (-1133964), 0, 641420⟩)⟩ .empty)) ⟨26, 465957, (some ⟨(-363542), (-1146480), 0, 648619⟩)⟩ (.node (.node .empty ⟨27, 466577, (some ⟨(-363747), (-1162651), 0, 658875⟩)⟩ .empty) ⟨28, 467218, (some ⟨(-363237), (-1173814), 0, 664736⟩)⟩ (.node .empty ⟨29, 467890, (some ⟨(-362731), (-1185215), 0, 670725⟩)⟩ .empty)))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨21, 463238, (some ⟨(-364863), (-1087210), 0, 614681⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨21, 463238, (some ⟨(-364863), (-1087210), 0, 614681⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨3, 456930, (some ⟨(-388379), (-917211), 20050, 507398⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨3, 456930, (some ⟨(-388379), (-917211), 20050, 507398⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨31, 469310, (some ⟨(-362691), (-1216565), 0, 689731⟩)⟩ .empty) ⟨32, 470062, (some ⟨(-362187), (-1228850), 0, 696210⟩)⟩ (.node .empty ⟨33, 470847, (some ⟨(-361686), (-1241401), 0, 702834⟩)⟩ .empty)) ⟨34, 471660, (some ⟨(-361186), (-1254228), 0, 709605⟩)⟩ (.node (.node .empty ⟨35, 472506, (some ⟨(-361652), (-1275759), 0, 723613⟩)⟩ .empty) ⟨36, 473379, (some ⟨(-358361), (-1283040), (-2005), 726452⟩)⟩ (.node .empty ⟨37, 474267, (some ⟨(-355996), (-1299065), (-4036), 736568⟩)⟩ .empty)))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨39, 476101, (some ⟨(-349346), (-1334347), (-10175), 760195⟩)⟩ .empty) ⟨40, 477046, (some ⟨(-344748), (-1343717), (-13532), 765171⟩)⟩ (.node .empty ⟨41, 478008, (some ⟨(-342133), (-1361033), (-15783), 776120⟩)⟩ .empty)) ⟨42, 478987, (some ⟨(-337422), (-1370709), (-19218), 781276⟩)⟩ (.node (.node .empty ⟨43, 479986, (some ⟨(-334686), (-1388613), (-21565), 792589⟩)⟩ .empty) ⟨44, 481006, (some ⟨(-331891), (-1406907), (-23964), 804148⟩)⟩ (.node .empty ⟨45, 482048, (some ⟨(-327005), (-1417157), (-27519), 809654⟩)⟩ .empty)))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨38, 475175, (some ⟨(-351847), (-1317598), (-8018), 749595⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨38, 475175, (some ⟨(-351847), (-1317598), (-8018), 749595⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨47, 484189, (some ⟨(-319069), (-1446663), (-33664), 827303⟩)⟩ .empty) ⟨48, 485291, (some ⟨(-316010), (-1466239), (-36276), 839653⟩)⟩ (.node .empty ⟨49, 486417, (some ⟨(-312884), (-1486251), (-38946), 852277⟩)⟩ .empty)) ⟨50, 487566, (some ⟨(-307677), (-1497468), (-42722), 858365⟩)⟩ (.node (.node .empty ⟨51, 488738, (some ⟨(-304405), (-1518180), (-45509), 871420⟩)⟩ .empty) ⟨53, 491147, (some ⟨(-295634), (-1551207), (-52291), 891230⟩)⟩ (.node .empty ⟨55, 493660, (some ⟨(-286568), (-1585424), (-59289), 911773⟩)⟩ .empty)))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨59, 498995, (some ⟨(-267470), (-1657546), (-74002), 955106⟩)⟩ .empty) ⟨61, 501826, (some ⟨(-254827), (-1698390), (-84614), 981785⟩)⟩ (.node .empty ⟨63, 504776, (some ⟨(-242461), (-1726208), (-93502), 997261⟩)⟩ .empty)) ⟨65, 507849, (some ⟨(-233420), (-1778811), (-101103), 1030333⟩)⟩ (.node (.node .empty ⟨67, 511047, (some ⟨(-220326), (-1808696), (-110485), 1047054⟩)⟩ .empty) ⟨69, 514384, (some ⟨(-208638), (-1852283), (-119434), 1073386⟩)⟩ (.node .empty ⟨71, 517858, (some ⟨(-196500), (-1897494), (-128718), 1100703⟩)⟩ .empty)))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨57, 496271, (some ⟨(-277181), (-1620837), (-66526), 933040⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨57, 496271, (some ⟨(-277181), (-1620837), (-66526), 933040⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨46, 483108, (some ⟨(-324081), (-1436079), (-30022), 821601⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨46, 483108, (some ⟨(-324081), (-1436079), (-30022), 821601⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨30, 468586, (some ⟨(-363196), (-1204542), 0, 683391⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨30, 468586, (some ⟨(-363196), (-1204542), 0, 683391⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨75, 525253, (some ⟨(-167609), (-1964309), (-149215), 1138421⟩)⟩ .empty) ⟨77, 529185, (some ⟨(-150795), (-2017172), (-163159), 1173113⟩)⟩ (.node .empty ⟨79, 533283, (some ⟨(-135196), (-2053285), (-174178), 1193692⟩)⟩ .empty)) ⟨81, 537552, (some ⟨(-120516), (-2106234), (-185297), 1225792⟩)⟩ (.node (.node .empty ⟨83, 542002, (some ⟨(-103955), (-2144770), (-196934), 1247840⟩)⟩ .empty) ⟨85, 546636, (some ⟨(-86925), (-2184351), (-208851), 1270528⟩)⟩ (.node .empty ⟨87, 551465, (some ⟨(-69409), (-2225014), (-221062), 1293877⟩)⟩ .empty)))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨91, 561726, (some ⟨(-31977), (-2291339), (-246052), 1330247⟩)⟩ .empty) ⟨93, 567168, (some ⟨(-12260), (-2316156), (-258624), 1342800⟩)⟩ (.node .empty ⟨95, 572826, (some ⟨7166, (-2360391), (-271894), 1368354⟩)⟩ .empty)) ⟨97, 578706, (some ⟨27643, (-2386231), (-284785), 1381604⟩)⟩ (.node (.node .empty ⟨99, 584806, (some ⟨48451, (-2412368), (-297786), 1395081⟩)⟩ .empty) ⟨101, 591134, (some ⟨69590, (-2438892), (-310895), 1408851⟩)⟩ (.node .empty ⟨103, 597684, (some ⟨91092, (-2445294), (-322999), 1409454⟩)⟩ .empty)))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨89, 556494, (some ⟨(-51387), (-2266798), (-233577), 1317910⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨89, 556494, (some ⟨(-51387), (-2266798), (-233577), 1317910⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨107, 611446, (some ⟨134191, (-2457835), (-346775), 1410942⟩)⟩ .empty) ⟨109, 618647, (some ⟨155786, (-2463977), (-358455), 1411820⟩)⟩ (.node .empty ⟨111, 626047, (some ⟨176783, (-2449503), (-368378), 1399568⟩)⟩ .empty)) ⟨112, 629819, (some ⟨187525, (-2452462), (-374041), 1400083⟩)⟩ (.node (.node .empty ⟨113, 633633, (some ⟨202097, (-2438885), (-383180), 1393859⟩)⟩ .empty) ⟨114, 637487, (some ⟨211893, (-2421612), (-386922), 1381532⟩)⟩ (.node .empty ⟨115, 641382, (some ⟨221540, (-2404548), (-390529), 1369430⟩)⟩ .empty)))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨117, 649274, (some ⟨239292, (-2351652), (-395423), 1333563⟩)⟩ .empty) ⟨118, 653264, (some ⟨248442, (-2335293), (-398616), 1322190⟩)⟩ (.node .empty ⟨119, 657278, (some ⟨257455, (-2319058), (-401693), 1310969⟩)⟩ .empty)) ⟨120, 661312, (some ⟨265034, (-2284651), (-402626), 1288374⟩)⟩ (.node (.node .empty ⟨121, 665361, (some ⟨272365, (-2251027), (-403400), 1266401⟩)⟩ .empty) ⟨122, 669417, (some ⟨278069, (-2200889), (-401981), 1234213⟩)⟩ (.node .empty ⟨123, 673475, (some ⟨284885, (-2169152), (-402454), 1213691⟩)⟩ .empty)))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨116, 645311, (some ⟨231043, (-2387612), (-394008), 1357494⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨116, 645311, (some ⟨231043, (-2387612), (-394008), 1357494⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨105, 604456, (some ⟨112768, (-2472125), (-336211), 1423543⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨105, 604456, (some ⟨112768, (-2472125), (-336211), 1423543⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨125, 681576, (some ⟨294862, (-2076053), (-398925), 1154582⟩)⟩ .empty) ⟨126, 685605, (some ⟨297937, (-2016779), (-394982), 1117392⟩)⟩ (.node .empty ⟨127, 689607, (some ⟨302244, (-1974494), (-392966), 1090872⟩)⟩ .empty)) ⟨128, 693576, (some ⟨303255, (-1905927), (-386950), 1048333⟩)⟩ (.node (.node .empty ⟨129, 697505, (some ⟨304022, (-1841011), (-380983), 1008259⟩)⟩ .empty) ⟨130, 701379, (some ⟨308145, (-1782031), (-379176), 975151⟩)⟩ (.node .empty ⟨131, 705195, (some ⟨306887, (-1711997), (-371398), 932270⟩)⟩ .empty)))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨133, 712604, (some ⟨302546, (-1574106), (-354718), 848492⟩)⟩ .empty) ⟨134, 716180, (some ⟨298168, (-1497471), (-344331), 802291⟩)⟩ (.node .empty ⟨135, 719653, (some ⟨291181, (-1409379), (-331350), 749472⟩)⟩ .empty)) ⟨136, 723017, (some ⟨284474, (-1329157), (-319115), 701653⟩)⟩ (.node (.node .empty ⟨137, 726258, (some ⟨276835, (-1248819), (-306242), 654029⟩)⟩ .empty) ⟨138, 729368, (some ⟨267309, (-1163146), (-291706), 603521⟩)⟩ (.node .empty ⟨139, 732335, (some ⟨257338, (-1080708), (-277115), 555214⟩)⟩ .empty)))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨132, 708939, (some ⟨305495, (-1646194), (-363809), 892181⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨132, 708939, (some ⟨305495, (-1646194), (-363809), 892181⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨141, 737801, (some ⟨232246, (-905907), (-243734), 453706⟩)⟩ .empty) ⟨142, 740280, (some ⟨218182, (-819761), (-226128), 404180⟩)⟩ (.node .empty ⟨143, 742580, (some ⟨202810, (-733328), (-207629), 354841⟩)⟩ .empty)) ⟨144, 744689, (some ⟨186251, (-647479), (-188384), 306207⟩)⟩ (.node (.node .empty ⟨145, 746605, (some ⟨168844, (-563854), (-168755), 259225⟩)⟩ .empty) ⟨146, 748319, (some ⟨151071, (-484373), (-149228), 214970⟩)⟩ (.node .empty ⟨147, 749829, (some ⟨132776, (-408302), (-129641), 173015⟩)⟩ .empty)))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨149, 752228, (some ⟨95567, (-267749), (-91330), 97305⟩)⟩ .empty) ⟨150, 753121, (some ⟨78066, (-209324), (-73771), 66062⟩)⟩ (.node .empty ⟨151, 753931, (some ⟨79470, (-210238), (-74311), 66726⟩)⟩ .empty)) ⟨152, 754746, (some ⟨80884, (-211158), (-74854), 67392⟩)⟩ (.node (.node .empty ⟨154, 755475, (some ⟨31288, (-78852), (-28480), 1⟩)⟩ .empty) ⟨156, 756071, (some ⟨31965, (-77523), (-28715), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨148, 751135, (some ⟨114067, (-335981), (-110102), 133541⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨148, 751135, (some ⟨114067, (-335981), (-110102), 133541⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨140, 735150, (some ⟨245151, (-992182), (-260577), 503638⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨140, 735150, (some ⟨245151, (-992182), (-260577), 503638⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨124, 677530, (some ⟨290014, (-2121788), (-400749), 1183549⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨124, 677530, (some ⟨290014, (-2121788), (-400749), 1183549⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨73, 521477, (some ⟨(-182243), (-1930473), (-138856), 1119299⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨73, 521477, (some ⟨(-182243), (-1930473), (-138856), 1119299⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-58), 447199, (some ⟨(-452910), (-634668), 78870, 318244⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-58), 447199, (some ⟨(-452910), (-634668), 78870, 318244⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2llllll : Staircase := (.node (.node (.node .empty ⟨(-741), (-85226), (some ⟨3028, (-21534), (-3098), (-26112)⟩)⟩ .empty) ⟨(-602), (-84442), (some ⟨3209, (-22933), (-3572), (-24870)⟩)⟩ .empty) ⟨(-540), (-83754), (some ⟨5214, (-35377), (-6288), (-15423)⟩)⟩ (.node (.node .empty ⟨(-513), (-83099), (some ⟨6253, (-45757), (-7976), (-7960)⟩)⟩ .empty) ⟨(-496), (-82497), (some ⟨7171, (-53491), (-9495), (-2173)⟩)⟩ .empty))
private theorem g2llllll_ok : g2llllll.pass checker2 = true := by decide +kernel
def g2lllllr : Staircase := (.node (.node (.node .empty ⟨(-471), (-80722), (some ⟨9938, (-58119), (-14056), 3613⟩)⟩ .empty) ⟨(-462), (-80002), (some ⟨10820, (-63685), (-15558), 8054⟩)⟩ .empty) ⟨(-452), (-78974), (some ⟨11961, (-71470), (-17432), 14063⟩)⟩ (.node .empty ⟨(-438), (-76734), (some ⟨13828, (-82138), (-20771), 22995⟩)⟩ .empty))
private theorem g2lllllr_ok : g2lllllr.pass checker2 = true := by decide +kernel
def g2lllll : Staircase := .node g2llllll ⟨(-484), (-81867), (some ⟨8605, (-54919), (-11695), 0⟩)⟩ g2lllllr
private theorem g2lllll_point : checker2 ⟨(-484), (-81867), (some ⟨8605, (-54919), (-11695), 0⟩)⟩ = true := by decide +kernel
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllll_point,g2llllll_ok⟩,g2lllllr_ok⟩
def g2llllrl : Staircase := (.node (.node (.node .empty ⟨(-410), (-71852), (some ⟨19151, (-110259), (-30430), 47144⟩)⟩ .empty) ⟨(-397), (-68616), (some ⟨22532, (-128381), (-36743), 62881⟩)⟩ .empty) ⟨(-385), (-64651), (some ⟨26299, (-147216), (-44138), 80012⟩)⟩ (.node .empty ⟨(-376), (-60763), (some ⟨29547, (-162211), (-50927), 94492⟩)⟩ .empty))
private theorem g2llllrl_ok : g2llllrl.pass checker2 = true := by decide +kernel
def g2llllrr : Staircase := (.node (.node (.node .empty ⟨(-364), (-54461), (some ⟨35460, (-188037), (-62449), 118692⟩)⟩ .empty) ⟨(-359), (-51349), (some ⟨37531, (-197357), (-67763), 128974⟩)⟩ .empty) ⟨(-355), (-48590), (some ⟨39622, (-202913), (-72730), 136263⟩)⟩ (.node .empty ⟨(-351), (-45514), (some ⟨42346, (-215492), (-78153), 147962⟩)⟩ .empty))
private theorem g2llllrr_ok : g2llllrr.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := .node g2llllrl ⟨(-369), (-57300), (some ⟨32351, (-174641), (-57084), 106997⟩)⟩ g2llllrr
private theorem g2llllr_point : checker2 ⟨(-369), (-57300), (some ⟨32351, (-174641), (-57084), 106997⟩)⟩ = true := by decide +kernel
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llllr_point,g2llllrl_ok⟩,g2llllrr_ok⟩
def g2llll : Staircase := .node g2lllll ⟨(-423), (-74074), (some ⟨16518, (-97327), (-25340), 35380⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-423), (-74074), (some ⟨16518, (-97327), (-25340), 35380⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrll : Staircase := (.node (.node (.node .empty ⟨(-343), (-38580), (some ⟨46254, (-230242), (-89547), 166963⟩)⟩ .empty) ⟨(-340), (-35647), (some ⟨47867, (-234495), (-94393), 173697⟩)⟩ .empty) ⟨(-337), (-32460), (some ⟨49971, (-244428), (-99646), 184124⟩)⟩ (.node .empty ⟨(-334), (-29065), (some ⟨51737, (-249456), (-105111), 191885⟩)⟩ .empty))
private theorem g2lllrll_ok : g2lllrll.pass checker2 = true := by decide +kernel
def g2lllrlr : Staircase := (.node (.node (.node .empty ⟨(-328), (-21522), (some ⟨54320, (-257736), (-116345), 207547⟩)⟩ .empty) ⟨(-325), (-17343), (some ⟨55895, (-262251), (-122635), 216007⟩)⟩ .empty) ⟨(-322), (-12809), (some ⟨57477, (-266359), (-129295), 224555⟩)⟩ (.node .empty ⟨(-319), (-8048), (some ⟨57926, (-262539), (-135681), 228525⟩)⟩ .empty))
private theorem g2lllrlr_ok : g2lllrlr.pass checker2 = true := by decide +kernel
def g2lllrl : Staircase := .node g2lllrll ⟨(-331), (-25412), (some ⟨52456, (-254335), (-110157), 200265⟩)⟩ g2lllrlr
private theorem g2lllrl_point : checker2 ⟨(-331), (-25412), (some ⟨52456, (-254335), (-110157), 200265⟩)⟩ = true := by decide +kernel
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrl_point,g2lllrll_ok⟩,g2lllrlr_ok⟩
def g2lllrrl : Staircase := (.node (.node (.node .empty ⟨(-313), 2757, (some ⟨60849, (-269866), (-150805), 246942⟩)⟩ .empty) ⟨(-310), 8655, (some ⟨60565, (-264317), (-157879), 250956⟩)⟩ .empty) ⟨(-307), 14961, (some ⟨60344, (-259746), (-165414), 255935⟩)⟩ (.node .empty ⟨(-304), 21692, (some ⟨59894, (-254487), (-173240), 260838⟩)⟩ .empty))
private theorem g2lllrrl_ok : g2lllrrl.pass checker2 = true := by decide +kernel
def g2lllrrr : Staircase := (.node (.node (.node .empty ⟨(-299), 33976, (some ⟨55697, (-232905), (-184781), 261399⟩)⟩ .empty) ⟨(-297), 39281, (some ⟨53793, (-224045), (-189569), 261663⟩)⟩ .empty) ⟨(-295), 44822, (some ⟨51730, (-215088), (-194439), 261992⟩)⟩ (.node .empty ⟨(-293), 50596, (some ⟨48312, (-198489), (-198378), 256934⟩)⟩ .empty))
private theorem g2lllrrr_ok : g2lllrrr.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := .node g2lllrrl ⟨(-301), 28897, (some ⟨57436, (-241681), (-180069), 261203⟩)⟩ g2lllrrr
private theorem g2lllrr_point : checker2 ⟨(-301), 28897, (some ⟨57436, (-241681), (-180069), 261203⟩)⟩ = true := by decide +kernel
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrr_point,g2lllrrl_ok⟩,g2lllrrr_ok⟩
def g2lllr : Staircase := .node g2lllrl ⟨(-316), (-2836), (some ⟨59130, (-266854), (-142836), 238060⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-316), (-2836), (some ⟨59130, (-266854), (-142836), 238060⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-347), (-42201), (some ⟨44225, (-224181), (-83552), 158085⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-347), (-42201), (some ⟨44225, (-224181), (-83552), 158085⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrlll : Staircase := (.node (.node (.node .empty ⟨(-289), 62800, (some ⟨40085, (-168345), (-205731), 249342⟩)⟩ .empty) ⟨(-287), 69220, (some ⟨35072, (-153388), (-208965), 245765⟩)⟩ .empty) ⟨(-285), 75758, (some ⟨27621, (-126479), (-210030), 232927⟩)⟩ (.node (.node .empty ⟨(-283), 82537, (some ⟨19088, (-102876), (-210379), 222510⟩)⟩ .empty) ⟨(-281), 89495, (some ⟨9616, (-75185), (-209741), 208326⟩)⟩ .empty))
private theorem g2llrlll_ok : g2llrlll.pass checker2 = true := by decide +kernel
def g2llrllr : Staircase := (.node (.node (.node .empty ⟨(-278), 100225, (some ⟨(-6996), (-32171), (-206461), 184651⟩)⟩ .empty) ⟨(-277), 103859, (some ⟨(-13853), (-16407), (-204057), 175094⟩)⟩ .empty) ⟨(-276), 107525, (some ⟨(-20709), (-1126), (-201563), 165618⟩)⟩ (.node .empty ⟨(-275), 111224, (some ⟨(-26850), 10787, (-199813), 158843⟩)⟩ .empty))
private theorem g2llrllr_ok : g2llrllr.pass checker2 = true := by decide +kernel
def g2llrll : Staircase := .node g2llrlll ⟨(-279), 96607, (some ⟨(-1232), (-46663), (-207808), 192876⟩)⟩ g2llrllr
private theorem g2llrll_point : checker2 ⟨(-279), 96607, (some ⟨(-1232), (-46663), (-207808), 192876⟩)⟩ = true := by decide +kernel
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrll_point,g2llrlll_ok⟩,g2llrllr_ok⟩
def g2llrlrl : Staircase := (.node (.node (.node .empty ⟨(-273), 119137, (some ⟨(-28323), 11614, (-207378), 166408⟩)⟩ .empty) ⟨(-272), 123256, (some ⟨(-28785), 11742, (-211588), 170618⟩)⟩ .empty) ⟨(-271), 127469, (some ⟨(-29580), 12200, (-215598), 174628⟩)⟩ (.node .empty ⟨(-270), 131783, (some ⟨(-30355), 12633, (-219745), 178775⟩)⟩ .empty))
private theorem g2llrlrl_ok : g2llrlrl.pass checker2 = true := by decide +kernel
def g2llrlrr : Staircase := (.node (.node (.node .empty ⟨(-268), 140781, (some ⟨(-31407), 12951, (-228917), 187947⟩)⟩ .empty) ⟨(-267), 144795, (some ⟨(-33161), 13661, (-232262), 191292⟩)⟩ .empty) ⟨(-266), 147009, (some ⟨(-197297), 88679, (-40970), 0⟩)⟩ (.node .empty ⟨(-265), 149162, (some ⟨(-199304), 89031, (-40970), 0⟩)⟩ .empty))
private theorem g2llrlrr_ok : g2llrlrr.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := .node g2llrlrl ⟨(-269), 136230, (some ⟨(-30878), 12791, (-224268), 183298⟩)⟩ g2llrlrr
private theorem g2llrlr_point : checker2 ⟨(-269), 136230, (some ⟨(-30878), 12791, (-224268), 183298⟩)⟩ = true := by decide +kernel
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrlr_point,g2llrlrl_ok⟩,g2llrlrr_ok⟩
def g2llrl : Staircase := .node g2llrll ⟨(-274), 115142, (some ⟨(-27297), 10918, (-203808), 162838⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-274), 115142, (some ⟨(-27297), 10918, (-203808), 162838⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrll : Staircase := (.node (.node (.node .empty ⟨(-263), 153675, (some ⟨(-209928), 92688, (-32627), (-8343)⟩)⟩ .empty) ⟨(-262), 155913, (some ⟨(-217763), 95815, (-25194), (-15776)⟩)⟩ .empty) ⟨(-261), 157898, (some ⟨(-219991), 96814, (-24839), (-16131)⟩)⟩ (.node .empty ⟨(-260), 159786, (some ⟨(-225056), 98634, (-20777), (-20193)⟩)⟩ .empty))
private theorem g2llrrll_ok : g2llrrll.pass checker2 = true := by decide +kernel
def g2llrrlr : Staircase := (.node (.node (.node .empty ⟨(-258), 163029, (some ⟨(-243070), 106780, (-2624), (-38346)⟩)⟩ .empty) ⟨(-257), 164709, (some ⟨(-245566), 108546, (-1818), (-39152)⟩)⟩ .empty) ⟨(-256), 166442, (some ⟨(-247310), 108940, (-1653), (-39317)⟩)⟩ (.node .empty ⟨(-255), 168165, (some ⟨(-249310), 109773, (-1270), (-39700)⟩)⟩ .empty))
private theorem g2llrrlr_ok : g2llrrlr.pass checker2 = true := by decide +kernel
def g2llrrl : Staircase := .node g2llrrll ⟨(-259), 161299, (some ⟨(-241549), 106744, (-2606), (-38364)⟩)⟩ g2llrrlr
private theorem g2llrrl_point : checker2 ⟨(-259), 161299, (some ⟨(-241549), 106744, (-2606), (-38364)⟩)⟩ = true := by decide +kernel
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrl_point,g2llrrll_ok⟩,g2llrrlr_ok⟩
def g2llrrrl : Staircase := (.node (.node (.node .empty ⟨(-253), 171632, (some ⟨(-253310), 111374, (-505), (-40465)⟩)⟩ .empty) ⟨(-252), 173367, (some ⟨(-255452), 112388, 0, (-40970)⟩)⟩ .empty) ⟨(-251), 175146, (some ⟨(-257013), 112388, 0, (-40970)⟩)⟩ (.node .empty ⟨(-250), 176937, (some ⟨(-258574), 112388, 0, (-40970)⟩)⟩ .empty))
private theorem g2llrrrl_ok : g2llrrrl.pass checker2 = true := by decide +kernel
def g2llrrrr : Staircase := (.node (.node (.node .empty ⟨(-248), 180550, (some ⟨(-261696), 112388, 0, (-40970)⟩)⟩ .empty) ⟨(-247), 182373, (some ⟨(-263257), 112388, 0, (-40970)⟩)⟩ .empty) ⟨(-246), 184206, (some ⟨(-264818), 112388, 0, (-40970)⟩)⟩ (.node .empty ⟨(-245), 186051, (some ⟨(-266379), 112388, 0, (-40970)⟩)⟩ .empty))
private theorem g2llrrrr_ok : g2llrrrr.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := .node g2llrrrl ⟨(-249), 178738, (some ⟨(-260135), 112388, 0, (-40970)⟩)⟩ g2llrrrr
private theorem g2llrrr_point : checker2 ⟨(-249), 178738, (some ⟨(-260135), 112388, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrr_point,g2llrrrl_ok⟩,g2llrrrr_ok⟩
def g2llrr : Staircase := .node g2llrrl ⟨(-254), 169889, (some ⟨(-251427), 110787, (-787), (-40183)⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-254), 169889, (some ⟨(-251427), 110787, (-787), (-40183)⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-264), 151323, (some ⟨(-201309), 89378, (-40970), 0⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-264), 151323, (some ⟨(-201309), 89378, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-291), 56614, (some ⟨46084, (-189158), (-203504), 257148⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-291), 56614, (some ⟨46084, (-189158), (-203504), 257148⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrllll : Staircase := (.node (.node (.node .empty ⟨(-243), 189772, (some ⟨(-269501), 112388, 0, (-40970)⟩)⟩ .empty) ⟨(-242), 191685, (some ⟨(-270775), 111562, 0, (-40970)⟩)⟩ .empty) ⟨(-241), 193571, (some ⟨(-272325), 111562, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-240), 195449, (some ⟨(-272077), 26391, 5744, 0⟩)⟩ .empty) ⟨(-239), 196954, (some ⟨(-280708), 6583, 18752, 0⟩)⟩ .empty))
private theorem g2lrllll_ok : g2lrllll.pass checker2 = true := by decide +kernel
def g2lrlllr : Staircase := (.node (.node (.node .empty ⟨(-237), 199215, (some ⟨(-293607), (-25638), 38833, 0⟩)⟩ .empty) ⟨(-236), 200284, (some ⟨(-293866), (-26858), 38732, 1⟩)⟩ .empty) ⟨(-235), 201352, (some ⟨(-294102), (-28078), 38630, 0⟩)⟩ (.node .empty ⟨(-234), 202335, (some ⟨(-295400), (-47135), 42727, 5685⟩)⟩ .empty))
private theorem g2lrlllr_ok : g2lrlllr.pass checker2 = true := by decide +kernel
def g2lrlll : Staircase := .node g2lrllll ⟨(-238), 198219, (some ⟨(-284427), 794, 22941, 0⟩)⟩ g2lrlllr
private theorem g2lrlll_point : checker2 ⟨(-238), 198219, (some ⟨(-284427), 794, 22941, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlll_point,g2lrllll_ok⟩,g2lrlllr_ok⟩
def g2lrllrl : Staircase := (.node (.node (.node .empty ⟨(-231), 205048, (some ⟨(-297112), (-75891), 45657, 18557⟩)⟩ .empty) ⟨(-228), 206726, (some ⟨(-293926), (-206212), 56877, 77507⟩)⟩ .empty) ⟨(-225), 207573, (some ⟨(-292020), (-245304), 59271, 95136⟩)⟩ (.node .empty ⟨(-221), 208311, (some ⟨(-291445), (-268281), 60674, 106160⟩)⟩ .empty))
private theorem g2lrllrl_ok : g2lrllrl.pass checker2 = true := by decide +kernel
def g2lrllrr : Staircase := (.node (.node (.node .empty ⟨(-210), 210003, (some ⟨(-290777), (-283911), 60315, 114826⟩)⟩ .empty) ⟨(-202), 211136, (some ⟨(-286329), (-297567), 56989, 122379⟩)⟩ .empty) ⟨(-196), 211952, (some ⟨(-284245), (-312172), 55066, 131892⟩)⟩ (.node .empty ⟨(-188), 213079, (some ⟨(-281257), (-328435), 52296, 142574⟩)⟩ .empty))
private theorem g2lrllrr_ok : g2lrllrr.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := .node g2lrllrl ⟨(-216), 209091, (some ⟨(-290984), (-277012), 60602, 110759⟩)⟩ g2lrllrr
private theorem g2lrllr_point : checker2 ⟨(-216), 209091, (some ⟨(-290984), (-277012), 60602, 110759⟩)⟩ = true := by decide +kernel
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrllr_point,g2lrllrl_ok⟩,g2lrllrr_ok⟩
def g2lrll : Staircase := .node g2lrlll ⟨(-233), 203276, (some ⟨(-296122), (-47549), 42791, 5784⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-233), 203276, (some ⟨(-296122), (-47549), 42791, 5784⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrll : Staircase := (.node (.node (.node .empty ⟨(-175), 215079, (some ⟨(-276168), (-354079), 47343, 159933⟩)⟩ .empty) ⟨(-168), 216151, (some ⟨(-272899), (-367806), 44174, 169338⟩)⟩ .empty) ⟨(-161), 217386, (some ⟨(-267762), (-380113), 39646, 177490⟩)⟩ (.node .empty ⟨(-152), 219148, (some ⟨(-263001), (-400523), 34752, 191970⟩)⟩ .empty))
private theorem g2lrlrll_ok : g2lrlrll.pass checker2 = true := by decide +kernel
def g2lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-135), 223426, (some ⟨(-252060), (-445369), 23370, 224093⟩)⟩ .empty) ⟨(-127), 226052, (some ⟨(-244108), (-466447), 15916, 238646⟩)⟩ .empty) ⟨(-122), 227363, (some ⟨(-239005), (-484740), 10496, 252193⟩)⟩ (.node .empty ⟨(-119), 228464, (some ⟨(-236116), (-496035), 7494, 260254⟩)⟩ .empty))
private theorem g2lrlrlr_ok : g2lrlrlr.pass checker2 = true := by decide +kernel
def g2lrlrl : Staircase := .node g2lrlrll ⟨(-144), 221242, (some ⟨(-258150), (-419736), 29822, 205578⟩)⟩ g2lrlrlr
private theorem g2lrlrl_point : checker2 ⟨(-144), 221242, (some ⟨(-258150), (-419736), 29822, 205578⟩)⟩ = true := by decide +kernel
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrl_point,g2lrlrll_ok⟩,g2lrlrlr_ok⟩
def g2lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-113), 230787, (some ⟨(-229672), (-520873), 786, 278040⟩)⟩ .empty) ⟨(-110), 232244, (some ⟨(-230188), (-540480), 0, 292186⟩)⟩ .empty) ⟨(-107), 234023, (some ⟨(-232276), (-565083), 0, 310380⟩)⟩ (.node .empty ⟨(-105), 235678, (some ⟨(-232977), (-580040), (-424), 321203⟩)⟩ .empty))
private theorem g2lrlrrl_ok : g2lrlrrl.pass checker2 = true := by decide +kernel
def g2lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-101), 239104, (some ⟨(-225716), (-598008), (-7850), 333979⟩)⟩ .empty) ⟨(-99), 240925, (some ⟨(-223443), (-609315), (-10555), 341947⟩)⟩ .empty) ⟨(-97), 242790, (some ⟨(-219793), (-622440), (-14716), 351925⟩)⟩ (.node .empty ⟨(-95), 244690, (some ⟨(-215640), (-629651), (-18661), 356569⟩)⟩ .empty))
private theorem g2lrlrrr_ok : g2lrlrrr.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := .node g2lrlrrl ⟨(-103), 237354, (some ⟨(-227806), (-586933), (-5316), 326173⟩)⟩ g2lrlrrr
private theorem g2lrlrr_point : checker2 ⟨(-103), 237354, (some ⟨(-227806), (-586933), (-5316), 326173⟩)⟩ = true := by decide +kernel
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrr_point,g2lrlrrl_ok⟩,g2lrlrrr_ok⟩
def g2lrlr : Staircase := .node g2lrlrl ⟨(-116), 229573, (some ⟨(-233166), (-508276), 4379, 269009⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-116), 229573, (some ⟨(-233166), (-508276), 4379, 269009⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-181), 214086, (some ⟨(-278389), (-342486), 49554, 152031⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-181), 214086, (some ⟨(-278389), (-342486), 49554, 152031⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrlll : Staircase := (.node (.node (.node .empty ⟨(-91), 249103, (some ⟨(-208425), (-649362), (-26080), 370070⟩)⟩ .empty) ⟨(-89), 251732, (some ⟨(-203464), (-658223), (-30747), 375878⟩)⟩ .empty) ⟨(-87), 254322, (some ⟨(-200134), (-673894), (-34534), 386806⟩)⟩ (.node .empty ⟨(-85), 256878, (some ⟨(-195174), (-683591), (-39239), 393165⟩)⟩ .empty))
private theorem g2lrrlll_ok : g2lrrlll.pass checker2 = true := by decide +kernel
def g2lrrllr : Staircase := (.node (.node (.node .empty ⟨(-80), 263735, (some ⟨(-180806), (-714581), (-53437), 415299⟩)⟩ .empty) ⟨(-77), 268212, (some ⟨(-173055), (-734360), (-61145), 428860⟩)⟩ .empty) ⟨(-74), 272915, (some ⟨(-166486), (-764437), (-68609), 450002⟩)⟩ (.node .empty ⟨(-71), 277917, (some ⟨(-157977), (-786897), (-77229), 465702⟩)⟩ .empty))
private theorem g2lrrllr_ok : g2lrrllr.pass checker2 = true := by decide +kernel
def g2lrrll : Staircase := .node g2lrrlll ⟨(-83), 259535, (some ⟨(-188079), (-695203), (-46191), 402121⟩)⟩ g2lrrllr
private theorem g2lrrll_point : checker2 ⟨(-83), 259535, (some ⟨(-188079), (-695203), (-46191), 402121⟩)⟩ = true := by decide +kernel
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrll_point,g2lrrlll_ok⟩,g2lrrllr_ok⟩
def g2lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-63), 292702, (some ⟨(-132983), (-846145), (-102307), 507514⟩)⟩ .empty) ⟨(-59), 300981, (some ⟨(-120413), (-883746), (-115507), 534143⟩)⟩ .empty) ⟨(-55), 309905, (some ⟨(-105615), (-911339), (-130113), 554198⟩)⟩ (.node .empty ⟨(-51), 319528, (some ⟨(-90216), (-939618), (-145399), 575045⟩)⟩ .empty))
private theorem g2lrrlrl_ok : g2lrrlrl.pass checker2 = true := by decide +kernel
def g2lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-45), 335369, (some ⟨(-66520), (-984409), (-169150), 608211⟩)⟩ .empty) ⟨(-42), 343933, (some ⟨(-53831), (-1000958), (-181526), 621172⟩)⟩ .empty) ⟨(-39), 352914, (some ⟨(-38026), (-1020275), (-197465), 638502⟩)⟩ (.node .empty ⟨(-36), 362455, (some ⟨(-25110), (-1037530), (-210236), 652281⟩)⟩ .empty))
private theorem g2lrrlrr_ok : g2lrrlrr.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := .node g2lrrlrl ⟨(-48), 327210, (some ⟨(-78939), (-968860), (-157179), 596250⟩)⟩ g2lrrlrr
private theorem g2lrrlr_point : checker2 ⟨(-48), 327210, (some ⟨(-78939), (-968860), (-157179), 596250⟩)⟩ = true := by decide +kernel
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrlr_point,g2lrrlrl_ok⟩,g2lrrlrr_ok⟩
def g2lrrl : Staircase := .node g2lrrll ⟨(-67), 285034, (some ⟨(-146600), (-820332), (-88999), 489113⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-67), 285034, (some ⟨(-146600), (-820332), (-88999), 489113⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrll : Staircase := (.node (.node (.node .empty ⟨(-31), 379307, (some ⟨(-3902), (-1055563), (-230672), 668059⟩)⟩ .empty) ⟨(-29), 386416, (some ⟨4324, (-1057021), (-238321), 670592⟩)⟩ .empty) ⟨(-27), 393730, (some ⟨12209, (-1058171), (-245640), 672828⟩)⟩ (.node .empty ⟨(-25), 401229, (some ⟨19727, (-1059001), (-252596), 674728⟩)⟩ .empty))
private theorem g2lrrrll_ok : g2lrrrll.pass checker2 = true := by decide +kernel
def g2lrrrlr : Staircase := (.node (.node (.node .empty ⟨(-21), 415386, (some ⟨32911, (-1045790), (-263964), 668378⟩)⟩ .empty) ⟨(-19), 421984, (some ⟨38180, (-1031023), (-267964), 659592⟩)⟩ .empty) ⟨(-17), 429990, (some ⟨42576, (-1016548), (-271104), 650606⟩)⟩ (.node .empty ⟨(-16), 434039, (some ⟨44063, (-1002493), (-271674), 641673⟩)⟩ .empty))
private theorem g2lrrrlr_ok : g2lrrrlr.pass checker2 = true := by decide +kernel
def g2lrrrl : Staircase := .node g2lrrrll ⟨(-23), 408466, (some ⟨26818, (-1059471), (-259114), 676208⟩)⟩ g2lrrrlr
private theorem g2lrrrl_point : checker2 ⟨(-23), 408466, (some ⟨26818, (-1059471), (-259114), 676208⟩)⟩ = true := by decide +kernel
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrl_point,g2lrrrll_ok⟩,g2lrrrlr_ok⟩
def g2lrrrrl : Staircase := (.node (.node (.node .empty ⟨(-14), 442114, (some ⟨46031, (-973864), (-271789), 623086⟩)⟩ .empty) ⟨(-13), 446214, (some ⟨46592, (-960201), (-271446), 614002⟩)⟩ .empty) ⟨(-12), 450251, (some ⟨46898, (-946689), (-270850), 604905⟩)⟩ (.node .empty ⟨(-11), 454351, (some ⟨46907, (-933127), (-269947), 595637⟩)⟩ .empty))
private theorem g2lrrrrl_ok : g2lrrrrl.pass checker2 = true := by decide +kernel
def g2lrrrrr : Staircase := (.node (.node (.node .empty ⟨(-9), 462476, (some ⟨44608, (-893300), (-265311), 568546⟩)⟩ .empty) ⟨(-8), 466489, (some ⟨42412, (-868566), (-261774), 551775⟩)⟩ .empty) ⟨(-7), 470538, (some ⟨39848, (-844171), (-257879), 535077⟩)⟩ (.node .empty ⟨(-6), 474500, (some ⟨36736, (-820715), (-253430), 518570⟩)⟩ .empty))
private theorem g2lrrrrr_ok : g2lrrrrr.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := .node g2lrrrrl ⟨(-10), 458388, (some ⟨45493, (-907692), (-267176), 578778⟩)⟩ g2lrrrrr
private theorem g2lrrrr_point : checker2 ⟨(-10), 458388, (some ⟨45493, (-907692), (-267176), 578778⟩)⟩ = true := by decide +kernel
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrr_point,g2lrrrrl_ok⟩,g2lrrrrr_ok⟩
def g2lrrr : Staircase := .node g2lrrrl ⟨(-15), 438049, (some ⟨45315, (-989300), (-272051), 633183⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-15), 438049, (some ⟨45315, (-989300), (-272051), 633183⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-33), 372398, (some ⟨(-12329), (-1053908), (-222855), 665423⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-33), 372398, (some ⟨(-12329), (-1053908), (-222855), 665423⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-93), 246916, (some ⟨(-212855), (-642232), (-21906), 365503⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-93), 246916, (some ⟨(-212855), (-642232), (-21906), 365503⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-244), 187906, (some ⟨(-267940), 112388, 0, (-40970)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-244), 187906, (some ⟨(-267940), 112388, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlllll : Staircase := (.node (.node (.node .empty ⟨(-4), 482290, (some ⟨28424, (-765484), (-242180), 480070⟩)⟩ .empty) ⟨(-3), 486115, (some ⟨23088, (-734259), (-235258), 458319⟩)⟩ .empty) ⟨(-2), 489873, (some ⟨17443, (-704705), (-228062), 437368⟩)⟩ (.node (.node .empty ⟨(-1), 493579, (some ⟨10085, (-667433), (-218931), 411418⟩)⟩ .empty) ⟨0, 496893, (some ⟨2504, (-631824), (-209636), 386403⟩)⟩ .empty))
private theorem g2rlllll_ok : g2rlllll.pass checker2 = true := by decide +kernel
def g2rllllr : Staircase := (.node (.node (.node .empty ⟨2, 504092, (some ⟨(-14285), (-562193), (-189413), 336537⟩)⟩ .empty) ⟨3, 507550, (some ⟨(-24694), (-520471), (-177146), 307179⟩)⟩ .empty) ⟨4, 510974, (some ⟨(-33757), (-489900), (-166424), 284256⟩)⟩ (.node .empty ⟨5, 514091, (some ⟨(-39072), (-482995), (-159740), 274957⟩)⟩ .empty))
private theorem g2rllllr_ok : g2rllllr.pass checker2 = true := by decide +kernel
def g2rllll : Staircase := .node g2rlllll ⟨1, 500624, (some ⟨(-5240), (-599647), (-200230), 363116⟩)⟩ g2rllllr
private theorem g2rllll_point : checker2 ⟨1, 500624, (some ⟨(-5240), (-599647), (-200230), 363116⟩)⟩ = true := by decide +kernel
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllll_point,g2rlllll_ok⟩,g2rllllr_ok⟩
def g2rlllrl : Staircase := (.node (.node (.node .empty ⟨7, 520123, (some ⟨(-55800), (-438662), (-139552), 237799⟩)⟩ .empty) ⟨8, 522920, (some ⟨(-61715), (-431949), (-131947), 227844⟩)⟩ .empty) ⟨9, 525536, (some ⟨(-70244), (-411245), (-121453), 209682⟩)⟩ (.node .empty ⟨10, 528165, (some ⟨(-77338), (-399213), (-112390), 196334⟩)⟩ .empty))
private theorem g2rlllrl_ok : g2rlllrl.pass checker2 = true := by decide +kernel
def g2rlllrr : Staircase := (.node (.node (.node .empty ⟨12, 532694, (some ⟨(-93188), (-330970), (-93330), 151889⟩)⟩ .empty) ⟨13, 534828, (some ⟨(-99286), (-324624), (-85157), 141740⟩)⟩ .empty) ⟨14, 536832, (some ⟨(-105530), (-318249), (-76687), 131309⟩)⟩ (.node .empty ⟨15, 538722, (some ⟨(-111131), (-312455), (-68836), 121652⟩)⟩ .empty))
private theorem g2rlllrr_ok : g2rlllrr.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := .node g2rlllrl ⟨11, 530433, (some ⟨(-90865), (-355074), (-96486), 164341⟩)⟩ g2rlllrr
private theorem g2rlllr_point : checker2 ⟨11, 530433, (some ⟨(-90865), (-355074), (-96486), 164341⟩)⟩ = true := by decide +kernel
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlllr_point,g2rlllrl_ok⟩,g2rlllrr_ok⟩
def g2rlll : Staircase := .node g2rllll ⟨6, 517233, (some ⟨(-50159), (-445244), (-146730), 247322⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨6, 517233, (some ⟨(-50159), (-445244), (-146730), 247322⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrll : Staircase := (.node (.node (.node .empty ⟨17, 542395, (some ⟨(-110553), (-310114), (-66644), 118028⟩)⟩ .empty) ⟨18, 543955, (some ⟨(-122647), (-299544), (-51004), 99540⟩)⟩ .empty) ⟨19, 545506, (some ⟨(-124825), (-296605), (-46747), 94194⟩)⟩ (.node .empty ⟨20, 547077, (some ⟨(-122895), (-296792), (-47235), 94309⟩)⟩ .empty))
private theorem g2rllrll_ok : g2rllrll.pass checker2 = true := by decide +kernel
def g2rllrlr : Staircase := (.node (.node (.node .empty ⟨22, 550274, (some ⟨(-121062), (-287833), (-46143), 89280⟩)⟩ .empty) ⟨23, 551790, (some ⟨(-128699), (-247340), (-36951), 66168⟩)⟩ .empty) ⟨25, 554411, (some ⟨(-142256), (-206805), (-19392), 35637⟩)⟩ (.node .empty ⟨27, 556699, (some ⟨(-154595), (-150664), (-4493), 3335⟩)⟩ .empty))
private theorem g2rllrlr_ok : g2rllrlr.pass checker2 = true := by decide +kernel
def g2rllrl : Staircase := .node g2rllrll ⟨21, 548668, (some ⟨(-120930), (-297004), (-47763), 94473⟩)⟩ g2rllrlr
private theorem g2rllrl_point : checker2 ⟨21, 548668, (some ⟨(-120930), (-297004), (-47763), 94473⟩)⟩ = true := by decide +kernel
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrl_point,g2rllrll_ok⟩,g2rllrlr_ok⟩
def g2rllrrl : Staircase := (.node (.node (.node .empty ⟨29, 558811, (some ⟨(-153282), (-143638), (-3612), 0⟩)⟩ .empty) ⟨30, 559867, (some ⟨(-151888), (-143406), (-3875), 0⟩)⟩ .empty) ⟨31, 560918, (some ⟨(-150501), (-143167), (-4137), 0⟩)⟩ (.node .empty ⟨32, 561962, (some ⟨(-149121), (-142922), (-4397), 0⟩)⟩ .empty))
private theorem g2rllrrl_ok : g2rllrrl.pass checker2 = true := by decide +kernel
def g2rllrrr : Staircase := (.node (.node (.node .empty ⟨34, 564033, (some ⟨(-146381), (-142415), (-4916), 0⟩)⟩ .empty) ⟨35, 565058, (some ⟨(-145021), (-142152), (-5174), 0⟩)⟩ .empty) ⟨36, 566078, (some ⟨(-143668), (-141884), (-5431), 0⟩)⟩ (.node .empty ⟨37, 567093, (some ⟨(-142323), (-141611), (-5687), 0⟩)⟩ .empty))
private theorem g2rllrrr_ok : g2rllrrr.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := .node g2rllrrl ⟨33, 563001, (some ⟨(-147748), (-142671), (-4657), 0⟩)⟩ g2rllrrr
private theorem g2rllrr_point : checker2 ⟨33, 563001, (some ⟨(-147748), (-142671), (-4657), 0⟩)⟩ = true := by decide +kernel
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrr_point,g2rllrrl_ok⟩,g2rllrrr_ok⟩
def g2rllr : Staircase := .node g2rllrl ⟨28, 557785, (some ⟨(-152954), (-151171), (-4961), 3738⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨28, 557785, (some ⟨(-152954), (-151171), (-4961), 3738⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨16, 540565, (some ⟨(-112429), (-310054), (-65905), 117717⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨16, 540565, (some ⟨(-112429), (-310054), (-65905), 117717⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrlll : Staircase := (.node (.node (.node .empty ⟨39, 569102, (some ⟨(-139654), (-141047), (-6195), 0⟩)⟩ .empty) ⟨40, 570096, (some ⟨(-138329), (-140757), (-6448), 0⟩)⟩ .empty) ⟨41, 571084, (some ⟨(-137011), (-140461), (-6700), 0⟩)⟩ (.node .empty ⟨42, 572065, (some ⟨(-135700), (-140161), (-6951), 0⟩)⟩ .empty))
private theorem g2rlrlll_ok : g2rlrlll.pass checker2 = true := by decide +kernel
def g2rlrllr : Staircase := (.node (.node (.node .empty ⟨44, 573987, (some ⟨(-133740), (-137756), (-6924), (-998)⟩)⟩ .empty) ⟨45, 575021, (some ⟨(-133245), (-135282), (-6533), (-2199)⟩)⟩ .empty) ⟨46, 576042, (some ⟨(-132600), (-133309), (-6281), (-3121)⟩)⟩ (.node .empty ⟨47, 577041, (some ⟨(-131961), (-131397), (-6040), (-4008)⟩)⟩ .empty))
private theorem g2rlrllr_ok : g2rlrllr.pass checker2 = true := by decide +kernel
def g2rlrll : Staircase := .node g2rlrlll ⟨43, 573041, (some ⟨(-134397), (-139855), (-7201), 0⟩)⟩ g2rlrllr
private theorem g2rlrll_point : checker2 ⟨43, 573041, (some ⟨(-134397), (-139855), (-7201), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrll_point,g2rlrlll_ok⟩,g2rlrllr_ok⟩
def g2rlrlrl : Staircase := (.node (.node (.node .empty ⟨49, 578447, (some ⟨(-138247), (-131738), 0, 0⟩)⟩ .empty) ⟨50, 579291, (some ⟨(-137418), (-131389), 0, 0⟩)⟩ .empty) ⟨51, 580125, (some ⟨(-136600), (-131044), 0, 0⟩)⟩ (.node .empty ⟨52, 580949, (some ⟨(-135791), (-130704), 0, 0⟩)⟩ .empty))
private theorem g2rlrlrl_ok : g2rlrlrl.pass checker2 = true := by decide +kernel
def g2rlrlrr : Staircase := (.node (.node (.node .empty ⟨54, 582567, (some ⟨(-134204), (-130039), 0, 0⟩)⟩ .empty) ⟨55, 583361, (some ⟨(-133426), (-129713), 0, 0⟩)⟩ .empty) ⟨56, 584147, (some ⟨(-132657), (-129392), 0, 0⟩)⟩ (.node .empty ⟨57, 584923, (some ⟨(-131897), (-129076), 0, 0⟩)⟩ .empty))
private theorem g2rlrlrr_ok : g2rlrlrr.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := .node g2rlrlrl ⟨53, 581763, (some ⟨(-134993), (-130369), 0, 0⟩)⟩ g2rlrlrr
private theorem g2rlrlr_point : checker2 ⟨53, 581763, (some ⟨(-134993), (-130369), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrlr_point,g2rlrlrl_ok⟩,g2rlrlrr_ok⟩
def g2rlrl : Staircase := .node g2rlrll ⟨48, 577558, (some ⟨(-136017), (-133931), (-2281), 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨48, 577558, (some ⟨(-136017), (-133931), (-2281), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrll : Staircase := (.node (.node (.node .empty ⟨59, 586435, (some ⟨(-130416), (-130233), 0, 1214⟩)⟩ .empty) ⟨61, 587775, (some ⟨(-141294), (-147310), 7904, 16895⟩)⟩ .empty) ⟨64, 588860, (some ⟨(-168425), (-181985), 26133, 49158⟩)⟩ (.node .empty ⟨68, 589683, (some ⟨(-176606), (-198230), 31704, 63096⟩)⟩ .empty))
private theorem g2rlrrll_ok : g2rlrrll.pass checker2 = true := by decide +kernel
def g2rlrrlr : Staircase := (.node (.node (.node .empty ⟨87, 591488, (some ⟨(-177283), (-228956), 31817, 85776⟩)⟩ .empty) ⟨102, 592706, (some ⟨(-173538), (-246037), 28814, 97467⟩)⟩ .empty) ⟨114, 593508, (some ⟨(-167968), (-260746), 24395, 107278⟩)⟩ (.node .empty ⟨123, 594313, (some ⟨(-164446), (-274277), 21534, 116373⟩)⟩ .empty))
private theorem g2rlrrlr_ok : g2rlrrlr.pass checker2 = true := by decide +kernel
def g2rlrrl : Staircase := .node g2rlrrll ⟨75, 590462, (some ⟨(-178981), (-212849), 33251, 74362⟩)⟩ g2rlrrlr
private theorem g2rlrrl_point : checker2 ⟨75, 590462, (some ⟨(-178981), (-212849), 33251, 74362⟩)⟩ = true := by decide +kernel
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrl_point,g2rlrrll_ok⟩,g2rlrrlr_ok⟩
def g2rlrrrl : Staircase := (.node (.node (.node .empty ⟨137, 595742, (some ⟨(-156548), (-297011), 15282, 131383⟩)⟩ .empty) ⟨144, 596610, (some ⟨(-152417), (-311888), 11902, 141372⟩)⟩ .empty) ⟨149, 597442, (some ⟨(-148927), (-324664), 8966, 150056⟩)⟩ (.node .empty ⟨154, 598278, (some ⟨(-143835), (-336275), 4977, 157595⟩)⟩ .empty))
private theorem g2rlrrrl_ok : g2rlrrrl.pass checker2 = true := by decide +kernel
def g2rlrrrr : Staircase := (.node (.node (.node .empty ⟨164, 600223, (some ⟨(-136830), (-366081), 0, 175961⟩)⟩ .empty) ⟨168, 601285, (some ⟨(-136085), (-381182), 0, 184555⟩)⟩ .empty) ⟨172, 602530, (some ⟨(-135291), (-397703), 0, 193925⟩)⟩ (.node .empty ⟨176, 603683, (some ⟨(-134147), (-413251), 0, 202021⟩)⟩ .empty))
private theorem g2rlrrrr_ok : g2rlrrrr.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := .node g2rlrrrl ⟨159, 599063, (some ⟨(-139761), (-351484), 1680, 167658⟩)⟩ g2rlrrrr
private theorem g2rlrrr_point : checker2 ⟨159, 599063, (some ⟨(-139761), (-351484), 1680, 167658⟩)⟩ = true := by decide +kernel
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrr_point,g2rlrrrl_ok⟩,g2rlrrrr_ok⟩
def g2rlrr : Staircase := .node g2rlrrl ⟨130, 594984, (some ⟨(-161218), (-286379), 18835, 124635⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨130, 594984, (some ⟨(-161218), (-286379), 18835, 124635⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨58, 585689, (some ⟨(-131148), (-128764), 0, 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨58, 585689, (some ⟨(-131148), (-128764), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨38, 568101, (some ⟨(-140985), (-141332), (-5942), 0⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨38, 568101, (some ⟨(-140985), (-141332), (-5942), 0⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrllll : Staircase := (.node (.node (.node .empty ⟨183, 606573, (some ⟨(-126711), (-441956), (-4936), 218710⟩)⟩ .empty) ⟨186, 607940, (some ⟨(-121966), (-452600), (-8192), 224741⟩)⟩ .empty) ⟨189, 609210, (some ⟨(-118083), (-468348), (-11005), 234496⟩)⟩ (.node (.node .empty ⟨192, 610543, (some ⟨(-112927), (-480005), (-14523), 241133⟩)⟩ .empty) ⟨195, 612124, (some ⟨(-107650), (-492602), (-18124), 248396⟩)⟩ .empty))
private theorem g2rrllll_ok : g2rrllll.pass checker2 = true := by decide +kernel
def g2rrlllr : Staircase := (.node (.node (.node .empty ⟨200, 614993, (some ⟨(-97793), (-511233), (-24665), 258690⟩)⟩ .empty) ⟨202, 616217, (some ⟨(-92722), (-518589), (-28299), 263242⟩)⟩ .empty) ⟨204, 617504, (some ⟨(-88237), (-524682), (-31167), 266380⟩)⟩ (.node .empty ⟨206, 618849, (some ⟨(-84142), (-534042), (-33879), 271841⟩)⟩ .empty))
private theorem g2rrlllr_ok : g2rrlllr.pass checker2 = true := by decide +kernel
def g2rrlll : Staircase := .node g2rrllll ⟨198, 613808, (some ⟨(-101759), (-503483), (-22039), 254363⟩)⟩ g2rrlllr
private theorem g2rrlll_point : checker2 ⟨198, 613808, (some ⟨(-101759), (-503483), (-22039), 254363⟩)⟩ = true := by decide +kernel
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlll_point,g2rrllll_ok⟩,g2rrlllr_ok⟩
def g2rrllrl : Staircase := (.node (.node (.node .empty ⟨210, 621568, (some ⟨(-74557), (-545032), (-39844), 277271⟩)⟩ .empty) ⟨212, 622969, (some ⟨(-69577), (-549868), (-42876), 279540⟩)⟩ .empty) ⟨214, 624383, (some ⟨(-63752), (-556313), (-46867), 283585⟩)⟩ (.node .empty ⟨216, 625672, (some ⟨(-59086), (-565735), (-49843), 289078⟩)⟩ .empty))
private theorem g2rrllrl_ok : g2rrllrl.pass checker2 = true := by decide +kernel
def g2rrllrr : Staircase := (.node (.node (.node .empty ⟨219, 628015, (some ⟨(-51077), (-571015), (-54522), 291192⟩)⟩ .empty) ⟨220, 628852, (some ⟨(-48308), (-571720), (-56079), 291186⟩)⟩ .empty) ⟨221, 629702, (some ⟨(-45852), (-576678), (-57623), 294100⟩)⟩ (.node .empty ⟨222, 630562, (some ⟨(-43066), (-577372), (-59173), 294099⟩)⟩ .empty))
private theorem g2rrllrr_ok : g2rrllrr.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := .node g2rrllrl ⟨218, 627281, (some ⟨(-53579), (-567153), (-52986), 289033⟩)⟩ g2rrllrr
private theorem g2rrllr_point : checker2 ⟨218, 627281, (some ⟨(-53579), (-567153), (-52986), 289033⟩)⟩ = true := by decide +kernel
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrllr_point,g2rrllrl_ok⟩,g2rrllrr_ok⟩
def g2rrll : Staircase := .node g2rrlll ⟨208, 620197, (some ⟨(-79343), (-539129), (-36865), 274267⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨208, 620197, (some ⟨(-79343), (-539129), (-36865), 274267⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrll : Staircase := (.node (.node (.node .empty ⟨224, 632325, (some ⟨(-37722), (-582430), (-62276), 296620⟩)⟩ .empty) ⟨225, 633224, (some ⟨(-35138), (-586834), (-63849), 299159⟩)⟩ .empty) ⟨226, 634137, (some ⟨(-32323), (-587501), (-65383), 299167⟩)⟩ (.node .empty ⟨227, 635063, (some ⟨(-29658), (-591109), (-66957), 301170⟩)⟩ .empty))
private theorem g2rrlrll_ok : g2rrlrll.pass checker2 = true := by decide +kernel
def g2rrlrlr : Staircase := (.node (.node (.node .empty ⟨229, 636953, (some ⟨(-24005), (-592413), (-69994), 301203⟩)⟩ .empty) ⟨230, 637917, (some ⟨(-21175), (-593071), (-71499), 301239⟩)⟩ .empty) ⟨231, 638895, (some ⟨(-18347), (-593724), (-72995), 301281⟩)⟩ (.node .empty ⟨232, 639885, (some ⟨(-15624), (-598207), (-74613), 303883⟩)⟩ .empty))
private theorem g2rrlrlr_ok : g2rrlrlr.pass checker2 = true := by decide +kernel
def g2rrlrl : Staircase := .node g2rrlrll ⟨228, 636000, (some ⟨(-26832), (-591760), (-68480), 301181⟩)⟩ g2rrlrlr
private theorem g2rrlrl_point : checker2 ⟨228, 636000, (some ⟨(-26832), (-591760), (-68480), 301181⟩)⟩ = true := by decide +kernel
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrl_point,g2rrlrll_ok⟩,g2rrlrlr_ok⟩
def g2rrlrrl : Staircase := (.node (.node (.node .empty ⟨234, 641901, (some ⟨(-9939), (-599480), (-77579), 303979⟩)⟩ .empty) ⟨235, 642928, (some ⟨(-7097), (-600108), (-79047), 304035⟩)⟩ .empty) ⟨236, 643967, (some ⟨(-4293), (-603724), (-80644), 306073⟩)⟩ (.node .empty ⟨237, 645017, (some ⟨(-1441), (-604335), (-82102), 306131⟩)⟩ .empty))
private theorem g2rrlrrl_ok : g2rrlrrl.pass checker2 = true := by decide +kernel
def g2rrlrrr : Staircase := (.node (.node (.node .empty ⟨239, 647152, (some ⟨4261, (-605541), (-84990), 306263⟩)⟩ .empty) ⟨240, 648238, (some ⟨7111, (-606135), (-86420), 306336⟩)⟩ .empty) ⟨241, 649333, (some ⟨9961, (-606723), (-87840), 306415⟩)⟩ (.node .empty ⟨242, 650440, (some ⟨12809, (-607307), (-89252), 306498⟩)⟩ .empty))
private theorem g2rrlrrr_ok : g2rrlrrr.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := .node g2rrlrrl ⟨238, 646080, (some ⟨1410, (-604941), (-83551), 306194⟩)⟩ g2rrlrrr
private theorem g2rrlrr_point : checker2 ⟨238, 646080, (some ⟨1410, (-604941), (-83551), 306194⟩)⟩ = true := by decide +kernel
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrr_point,g2rrlrrl_ok⟩,g2rrlrrr_ok⟩
def g2rrlr : Staircase := .node g2rrlrl ⟨233, 640887, (some ⟨(-12781), (-598847), (-76101), 303928⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨233, 640887, (some ⟨(-12781), (-598847), (-76101), 303928⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨223, 631437, (some ⟨(-40522), (-581750), (-60733), 296617⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨223, 631437, (some ⟨(-40522), (-581750), (-60733), 296617⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrlll : Staircase := (.node (.node (.node .empty ⟨244, 652686, (some ⟨18504, (-608457), (-92049), 306679⟩)⟩ .empty) ⟨245, 653823, (some ⟨21350, (-609024), (-93434), 306777⟩)⟩ .empty) ⟨246, 654972, (some ⟨24195, (-609586), (-94811), 306879⟩)⟩ (.node .empty ⟨247, 656132, (some ⟨27039, (-610143), (-96179), 306985⟩)⟩ .empty))
private theorem g2rrrlll_ok : g2rrrlll.pass checker2 = true := by decide +kernel
def g2rrrllr : Staircase := (.node (.node (.node .empty ⟨249, 658478, (some ⟨33734, (-609234), (-99916), 306853⟩)⟩ .empty) ⟨250, 659665, (some ⟨36398, (-605968), (-100912), 304544⟩)⟩ .empty) ⟨251, 660860, (some ⟨39219, (-606511), (-102236), 304685⟩)⟩ (.node .empty ⟨252, 662064, (some ⟨41885, (-604181), (-103273), 303004⟩)⟩ .empty))
private theorem g2rrrllr_ok : g2rrrllr.pass checker2 = true := by decide +kernel
def g2rrrll : Staircase := .node g2rrrlll ⟨248, 657300, (some ⟨29781, (-607762), (-97298), 305214⟩)⟩ g2rrrllr
private theorem g2rrrll_point : checker2 ⟨248, 657300, (some ⟨29781, (-607762), (-97298), 305214⟩)⟩ = true := by decide +kernel
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrll_point,g2rrrlll_ok⟩,g2rrrllr_ok⟩
def g2rrrlrl : Staircase := (.node (.node (.node .empty ⟨254, 664495, (some ⟨47269, (-601517), (-105482), 300951⟩)⟩ .empty) ⟨255, 665721, (some ⟨49816, (-598359), (-106364), 298788⟩)⟩ .empty) ⟨256, 666987, (some ⟨52284, (-594538), (-107143), 296225⟩)⟩ (.node .empty ⟨257, 668340, (some ⟨54813, (-592006), (-108037), 294489⟩)⟩ .empty))
private theorem g2rrrlrl_ok : g2rrrlrl.pass checker2 = true := by decide +kernel
def g2rrrlrr : Staircase := (.node (.node (.node .empty ⟨260, 672424, (some ⟨61635, (-577625), (-109728), 285141⟩)⟩ .empty) ⟨262, 674954, (some ⟨66067, (-569202), (-110822), 279728⟩)⟩ .empty) ⟨263, 676202, (some ⟨68597, (-568591), (-111810), 279270⟩)⟩ (.node .empty ⟨264, 677432, (some ⟨70577, (-562826), (-112082), 275640⟩)⟩ .empty))
private theorem g2rrrlrr_ok : g2rrrlrr.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := .node g2rrrlrl ⟨258, 669729, (some ⟨57177, (-587757), (-108704), 291693⟩)⟩ g2rrrlrr
private theorem g2rrrlr_point : checker2 ⟨258, 669729, (some ⟨57177, (-587757), (-108704), 291693⟩)⟩ = true := by decide +kernel
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrlr_point,g2rrrlrl_ok⟩,g2rrrlrr_ok⟩
def g2rrrl : Staircase := .node g2rrrll ⟨253, 663276, (some ⟨44693, (-604719), (-104575), 303159⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨253, 663276, (some ⟨44693, (-604719), (-104575), 303159⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrll : Staircase := (.node (.node (.node .empty ⟨266, 679863, (some ⟨73829, (-546636), (-111822), 265586⟩)⟩ .empty) ⟨267, 681054, (some ⟨75477, (-531903), (-111690), 257459⟩)⟩ .empty) ⟨268, 682292, (some ⟨77623, (-529729), (-112306), 256111⟩)⟩ (.node .empty ⟨270, 685043, (some ⟨79064, (-504604), (-110166), 240807⟩)⟩ .empty))
private theorem g2rrrrll_ok : g2rrrrll.pass checker2 = true := by decide +kernel
def g2rrrrlr : Staircase := (.node (.node (.node .empty ⟨274, 689800, (some ⟨80142, (-451554), (-104447), 208933⟩)⟩ .empty) ⟨276, 692161, (some ⟨81547, (-434613), (-102867), 198918⟩)⟩ .empty) ⟨278, 694289, (some ⟨81090, (-408819), (-99412), 183718⟩)⟩ (.node .empty ⟨281, 697329, (some ⟨78868, (-366592), (-92960), 159063⟩)⟩ .empty))
private theorem g2rrrrlr_ok : g2rrrrlr.pass checker2 = true := by decide +kernel
def g2rrrrl : Staircase := .node g2rrrrll ⟨272, 687413, (some ⟨81477, (-489464), (-109384), 231671⟩)⟩ g2rrrrlr
private theorem g2rrrrl_point : checker2 ⟨272, 687413, (some ⟨81477, (-489464), (-109384), 231671⟩)⟩ = true := by decide +kernel
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrl_point,g2rrrrll_ok⟩,g2rrrrlr_ok⟩
def g2rrrrrl : Staircase := (.node (.node (.node .empty ⟨285, 700967, (some ⟨69492, (-288944), (-78479), 114306⟩)⟩ .empty) ⟨287, 702796, (some ⟨66001, (-260866), (-72914), 98412⟩)⟩ .empty) ⟨289, 704437, (some ⟨62166, (-233876), (-67254), 83259⟩)⟩ (.node .empty ⟨291, 705790, (some ⟨57139, (-204460), (-60653), 66851⟩)⟩ .empty))
private theorem g2rrrrrl_ok : g2rrrrrl.pass checker2 = true := by decide +kernel
def g2rrrrrr : Staircase := (.node (.node (.node .empty ⟨296, 707915, (some ⟨35402, (-106181), (-36369), 12359⟩)⟩ .empty) ⟨299, 709181, (some ⟨37503, (-106871), (-37183), 13244⟩)⟩ .empty) ⟨303, 710789, (some ⟨35451, (-96088), (-33785), 8092⟩)⟩ (.node .empty ⟨310, 713003, (some ⟨31793, (-76541), (-28876), 1⟩)⟩ .empty))
private theorem g2rrrrrr_ok : g2rrrrrr.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := .node g2rrrrrl ⟨293, 706569, (some ⟨42476, (-140350), (-44777), 31153⟩)⟩ g2rrrrrr
private theorem g2rrrrr_point : checker2 ⟨293, 706569, (some ⟨42476, (-140350), (-44777), 31153⟩)⟩ = true := by decide +kernel
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrr_point,g2rrrrrl_ok⟩,g2rrrrrr_ok⟩
def g2rrrr : Staircase := .node g2rrrrl ⟨283, 699141, (some ⟨74622, (-327978), (-86032), 136693⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨283, 699141, (some ⟨74622, (-327978), (-86032), 136693⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨265, 678649, (some ⟨72247, (-554769), (-111987), 270623⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨265, 678649, (some ⟨72247, (-554769), (-111987), 270623⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨243, 651556, (some ⟨15657, (-607885), (-90655), 306587⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨243, 651556, (some ⟨15657, (-607885), (-90655), 306587⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨180, 605253, (some ⟨(-130789), (-429794), (-2062), 211476⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨180, 605253, (some ⟨(-130789), (-429794), (-2062), 211476⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-5), 478416, (some ⟨33464, (-797962), (-248849), 502470⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-5), 478416, (some ⟨33464, (-797962), (-248849), 502470⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-809), (-127063), (some ⟨3074, (-20841), (-3219), (-26405)⟩)⟩ .empty) ⟨(-661), (-126051), (some ⟨2969, (-19501), (-3968), (-26410)⟩)⟩ .empty) ⟨(-594), (-123310), (some ⟨4759, (-34537), (-8064), (-14073)⟩)⟩ (.node (.node .empty ⟨(-557), (-118692), (some ⟨6140, (-50552), (-12575), (-621)⟩)⟩ .empty) ⟨(-521), (-112248), (some ⟨8758, (-58066), (-21901), 11607⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-464), (-88356), (some ⟨12519, (-86638), (-51734), 56378⟩)⟩ .empty) ⟨(-444), (-70490), (some ⟨9778, (-79662), (-69309), 70564⟩)⟩ .empty) ⟨(-429), (-52151), (some ⟨1880, (-54915), (-83355), 72389⟩)⟩ (.node .empty ⟨(-418), (-35565), (some ⟨(-11153), (-19351), (-90711), 62871⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-490), (-102078), (some ⟨11618, (-76511), (-34850), 33906⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-490), (-102078), (some ⟨11618, (-76511), (-34850), 33906⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-405), (-11645), (some ⟨(-27644), 11598, (-101990), 61020⟩)⟩ .empty) ⟨(-401), (-2562), (some ⟨(-30753), 13548, (-108758), 67788⟩)⟩ .empty) ⟨(-397), 210, (some ⟨(-104950), 46697, (-26646), (-14324)⟩)⟩ (.node (.node .empty ⟨(-394), 3890, (some ⟨(-111470), 48842, (-22697), (-18273)⟩)⟩ .empty) ⟨(-391), 7436, (some ⟨(-121533), 53155, (-14217), (-26753)⟩)⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-385), 13566, (some ⟨(-136973), 59766, (-2158), (-38812)⟩)⟩ .empty) ⟨(-382), 16621, (some ⟨(-140201), 60964, (-1671), (-39299)⟩)⟩ .empty) ⟨(-379), 19686, (some ⟨(-143651), 62438, (-1007), (-39963)⟩)⟩ (.node .empty ⟨(-376), 22748, (some ⟨(-146820), 63337, (-586), (-40384)⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-388), 10545, (some ⟨(-133962), 58868, (-2475), (-38495)⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-388), 10545, (some ⟨(-133962), 58868, (-2475), (-38495)⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-410), (-21476), (some ⟨(-24540), 9930, (-93858), 52888⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-410), (-21476), (some ⟨(-24540), 9930, (-93858), 52888⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-370), 28966, (some ⟨(-152867), 64476, 0, (-40970)⟩)⟩ .empty) ⟨(-367), 32179, (some ⟨(-155554), 64476, 0, (-40970)⟩)⟩ .empty) ⟨(-364), 35431, (some ⟨(-158302), 63758, 0, (-40394)⟩)⟩ (.node (.node .empty ⟨(-361), 38573, (some ⟨(-158201), 15954, 0, (-14171)⟩)⟩ .empty) ⟨(-358), 41066, (some ⟨(-165671), (-30438), 12788, 0⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-352), 44823, (some ⟨(-174808), (-44129), 22726, 0⟩)⟩ .empty) ⟨(-348), 47179, (some ⟨(-174561), (-46192), 21639, 0⟩)⟩ .empty) ⟨(-340), 49902, (some ⟨(-170990), (-164227), 29601, 54721⟩)⟩ (.node .empty ⟨(-321), 52972, (some ⟨(-168803), (-192953), 28194, 70931⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-355), 43036, (some ⟨(-172942), (-42717), 21847, 0⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-355), 43036, (some ⟨(-172942), (-42717), 21847, 0⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-276), 61441, (some ⟨(-158505), (-232124), 16046, 99730⟩)⟩ .empty) ⟨(-251), 72330, (some ⟨(-147298), (-262372), 2816, 124183⟩)⟩ .empty) ⟨(-233), 79359, (some ⟨(-137583), (-306966), (-12605), 163667⟩)⟩ (.node .empty ⟨(-217), 94636, (some ⟨(-122369), (-345115), (-34617), 198285⟩)⟩ .empty))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-191), 134347, (some ⟨(-83738), (-410578), (-85556), 257143⟩)⟩ .empty) ⟨(-180), 155310, (some ⟨(-65428), (-446786), (-111985), 291125⟩)⟩ .empty) ⟨(-170), 179465, (some ⟨(-47225), (-467279), (-138545), 315932⟩)⟩ (.node .empty ⟨(-161), 201617, (some ⟨(-34574), (-472714), (-159357), 328812⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-203), 113854, (some ⟨(-102231), (-372189), (-60124), 223045⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-203), 113854, (some ⟨(-102231), (-372189), (-60124), 223045⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-306), 55053, (some ⟨(-166250), (-205040), 25176, 79231⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-306), 55053, (some ⟨(-166250), (-205040), 25176, 79231⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-373), 25810, (some ⟨(-150181), 64476, 0, (-40970)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-373), 25810, (some ⟨(-150181), 64476, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-148), 237054, (some ⟨(-32677), (-428146), (-171742), 306359⟩)⟩ .empty) ⟨(-143), 252707, (some ⟨(-42190), (-387896), (-164918), 277574⟩)⟩ .empty) ⟨(-138), 268221, (some ⟨(-60839), (-325853), (-147426), 230453⟩)⟩ (.node (.node .empty ⟨(-133), 282244, (some ⟨(-89632), (-252381), (-118131), 169951⟩)⟩ .empty) ⟨(-129), 292344, (some ⟨(-110349), (-220114), (-96703), 136224⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-121), 310052, (some ⟨(-154687), (-144110), (-47987), 59941⟩)⟩ .empty) ⟨(-117), 315860, (some ⟨(-170258), (-99361), (-30662), 26494⟩)⟩ .empty) ⟨(-114), 320686, (some ⟨(-172330), (-96745), (-27878), 22572⟩)⟩ (.node .empty ⟨(-111), 325607, (some ⟨(-177585), (-91782), (-21258), 14314⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-125), 301452, (some ⟨(-132964), (-178309), (-72342), 96247⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-125), 301452, (some ⟨(-132964), (-178309), (-72342), 96247⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-106), 332612, (some ⟨(-186083), (-84125), (-9427), 0⟩)⟩ .empty) ⟨(-104), 335397, (some ⟨(-185109), (-84421), (-9650), 0⟩)⟩ .empty) ⟨(-102), 338146, (some ⟨(-184188), (-84675), (-9783), (-95)⟩)⟩ (.node (.node .empty ⟨(-100), 340831, (some ⟨(-183486), (-84768), (-9617), (-520)⟩)⟩ .empty) ⟨(-98), 343448, (some ⟨(-182793), (-84856), (-9415), (-977)⟩)⟩ .empty))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-94), 348656, (some ⟨(-180898), (-85388), (-9591), (-1223)⟩)⟩ .empty) ⟨(-93), 350021, (some ⟨(-180268), (-85627), (-9820), (-1075)⟩)⟩ .empty) ⟨(-92), 351391, (some ⟨(-180401), (-85338), (-9093), (-1992)⟩)⟩ (.node .empty ⟨(-91), 352739, (some ⟨(-179568), (-85716), (-9560), (-1575)⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-96), 346037, (some ⟨(-181906), (-85081), (-9436), (-1178)⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-96), 346037, (some ⟨(-181906), (-85081), (-9436), (-1178)⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-108), 329799, (some ⟨(-187042), (-83836), (-9199), 0⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-108), 329799, (some ⟨(-187042), (-83836), (-9199), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-89), 355464, (some ⟨(-178558), (-86015), (-9673), (-1656)⟩)⟩ .empty) ⟨(-88), 356806, (some ⟨(-177967), (-86222), (-9830), (-1582)⟩)⟩ .empty) ⟨(-87), 358164, (some ⟨(-177124), (-86597), (-10304), (-1157)⟩)⟩ (.node (.node .empty ⟨(-86), 359523, (some ⟨(-177255), (-86317), (-9557), (-2085)⟩)⟩ .empty) ⟨(-85), 360624, (some ⟨(-185217), (-59971), (-1832), (-17825)⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-83), 362983, (some ⟨(-186232), (-55867), 0, (-21010)⟩)⟩ .empty) ⟨(-82), 364285, (some ⟨(-185690), (-57167), 0, (-20716)⟩)⟩ .empty) ⟨(-81), 365484, (some ⟨(-185350), (-56665), 0, (-20968)⟩)⟩ (.node .empty ⟨(-80), 366655, (some ⟨(-185013), (-56182), 0, (-21211)⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-84), 361776, (some ⟨(-186565), (-56381), 0, (-20753)⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-84), 361776, (some ⟨(-186565), (-56381), 0, (-20753)⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-78), 369282, (some ⟨(-183626), (-60199), 0, (-20213)⟩)⟩ .empty) ⟨(-77), 370485, (some ⟨(-182967), (-61605), 0, (-19898)⟩)⟩ .empty) ⟨(-76), 371704, (some ⟨(-182593), (-61129), 0, (-20144)⟩)⟩ (.node .empty ⟨(-75), 372896, (some ⟨(-181861), (-62798), 0, (-19755)⟩)⟩ .empty))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-73), 375261, (some ⟨(-180902), (-62933), 0, (-19924)⟩)⟩ .empty) ⟨(-72), 376462, (some ⟨(-180514), (-62484), 0, (-20159)⟩)⟩ .empty) ⟨(-71), 377623, (some ⟨(-180127), (-62051), 0, (-20386)⟩)⟩ (.node .empty ⟨(-70), 378799, (some ⟨(-179560), (-62534), 0, (-20348)⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-74), 374090, (some ⟨(-181476), (-62331), 0, (-19997)⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-74), 374090, (some ⟨(-181476), (-62331), 0, (-19997)⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-79), 368049, (some ⟨(-184087), (-60011), 0, (-20165)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-79), 368049, (some ⟨(-184087), (-60011), 0, (-20165)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-90), 354098, (some ⟨(-179068), (-85862), (-9611), (-1622)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-90), 354098, (some ⟨(-179068), (-85862), (-9611), (-1622)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-154), 220641, (some ⟨(-29920), (-458001), (-170053), 324468⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-154), 220641, (some ⟨(-29920), (-458001), (-170053), 324468⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-68), 380755, (some ⟨(-180384), (-89406), 0, 0⟩)⟩ .empty) ⟨(-67), 381885, (some ⟨(-180272), (-89732), 311, 0⟩)⟩ .empty) ⟨(-65), 384082, (some ⟨(-193564), (-85916), 11204, 0⟩)⟩ (.node (.node .empty ⟨(-63), 385958, (some ⟨(-199658), (-84721), 16439, 0⟩)⟩ .empty) ⟨(-61), 387868, (some ⟨(-204487), (-84579), 20842, 0⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-55), 392664, (some ⟨(-206189), (-86634), 23573, 0⟩)⟩ .empty) ⟨(-47), 395519, (some ⟨(-225766), (-197560), 44878, 64497⟩)⟩ .empty) ⟨(-37), 397556, (some ⟨(-224401), (-214532), 44409, 74337⟩)⟩ (.node .empty ⟨(-25), 399316, (some ⟨(-219848), (-237944), 41091, 89071⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-58), 390401, (some ⟨(-203877), (-89316), 22261, 0⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-58), 390401, (some ⟨(-203877), (-89316), 22261, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-1), 403116, (some ⟨(-211643), (-273571), 33989, 113398⟩)⟩ .empty) ⟨11, 405496, (some ⟨(-205181), (-288740), 28491, 123820⟩)⟩ .empty) ⟨22, 408016, (some ⟨(-199711), (-304820), 23451, 135420⟩)⟩ (.node (.node .empty ⟨32, 411332, (some ⟨(-187453), (-332841), 12428, 155424⟩)⟩ .empty) ⟨41, 415130, (some ⟨(-174501), (-371037), 263, 182774⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨55, 423515, (some ⟨(-164425), (-445180), (-9002), 229422⟩)⟩ .empty) ⟨60, 427140, (some ⟨(-154216), (-465879), (-17731), 243072⟩)⟩ .empty) ⟨65, 431375, (some ⟨(-145117), (-492938), (-25765), 260941⟩)⟩ (.node .empty ⟨69, 435234, (some ⟨(-136440), (-508621), (-32846), 270731⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨48, 419318, (some ⟨(-174239), (-411047), (-260), 207205⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨48, 419318, (some ⟨(-174239), (-411047), (-260), 207205⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-13), 401082, (some ⟨(-216076), (-256543), 37898, 101605⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-13), 401082, (some ⟨(-216076), (-256543), 37898, 101605⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨77, 444160, (some ⟨(-117707), (-537897), (-47819), 288973⟩)⟩ .empty) ⟨80, 447733, (some ⟨(-109646), (-541070), (-53698), 290437⟩)⟩ .empty) ⟨83, 451513, (some ⟨(-101433), (-543947), (-59667), 291929⟩)⟩ (.node (.node .empty ⟨86, 455491, (some ⟨(-93483), (-546365), (-65295), 293067⟩)⟩ .empty) ⟨89, 459456, (some ⟨(-86034), (-554791), (-70817), 298378⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨93, 465175, (some ⟨(-75830), (-563240), (-78169), 303620⟩)⟩ .empty) ⟨95, 468206, (some ⟨(-70817), (-570194), (-81904), 308108⟩)⟩ .empty) ⟨97, 471307, (some ⟨(-63760), (-573145), (-87531), 311350⟩)⟩ (.node .empty ⟨99, 474513, (some ⟨(-58675), (-579966), (-91284), 315784⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨91, 462333, (some ⟨(-80831), (-556165), (-74407), 299023⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨91, 462333, (some ⟨(-80831), (-556165), (-74407), 299023⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨103, 481095, (some ⟨(-48452), (-582162), (-98068), 316950⟩)⟩ .empty) ⟨105, 484494, (some ⟨(-43373), (-583210), (-101407), 317565⟩)⟩ .empty) ⟨107, 487961, (some ⟨(-38400), (-584152), (-104616), 318084⟩)⟩ (.node .empty ⟨108, 489721, (some ⟨(-35800), (-584715), (-106347), 318518⟩)⟩ .empty))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨110, 493289, (some ⟨(-30948), (-585534), (-109405), 318943⟩)⟩ .empty) ⟨111, 495100, (some ⟨(-28480), (-585974), (-110980), 319231⟩)⟩ .empty) ⟨112, 496923, (some ⟨(-26127), (-586315), (-112420), 319373⟩)⟩ (.node .empty ⟨113, 498731, (some ⟨(-23918), (-580960), (-113449), 315917⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨109, 491498, (some ⟨(-33461), (-585052), (-107779), 318606⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨109, 491498, (some ⟨(-33461), (-585052), (-107779), 318606⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨101, 477766, (some ⟨(-53529), (-581099), (-94721), 316388⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨101, 477766, (some ⟨(-53529), (-581099), (-94721), 316388⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨73, 439657, (some ⟨(-128036), (-530282), (-40047), 284860⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨73, 439657, (some ⟨(-128036), (-530282), (-40047), 284860⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨115, 502447, (some ⟨(-19516), (-575806), (-115759), 312545⟩)⟩ .empty) ⟨116, 504327, (some ⟨(-17198), (-576139), (-117169), 312754⟩)⟩ .empty) ⟨117, 506364, (some ⟨(-15237), (-570547), (-117954), 309167⟩)⟩ (.node (.node .empty ⟨118, 508271, (some ⟨(-13026), (-570806), (-119248), 309288⟩)⟩ .empty) ⟨119, 510320, (some ⟨(-11088), (-566711), (-120083), 306656⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨121, 514202, (some ⟨(-6807), (-566472), (-122489), 306430⟩)⟩ .empty) ⟨122, 516156, (some ⟨(-4701), (-566699), (-123662), 306499⟩)⟩ .empty) ⟨123, 518143, (some ⟨(-2703), (-566842), (-124706), 306431⟩)⟩ (.node .empty ⟨124, 520114, (some ⟨(-670), (-567016), (-125785), 306417⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨120, 512265, (some ⟨(-8952), (-566214), (-121269), 306316⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨120, 512265, (some ⟨(-8952), (-566214), (-121269), 306316⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨126, 524115, (some ⟨3273, (-566433), (-127769), 305798⟩)⟩ .empty) ⟨127, 526040, (some ⟨4125, (-554804), (-127261), 298497⟩)⟩ .empty) ⟨128, 527899, (some ⟨5985, (-553811), (-128130), 297796⟩)⟩ (.node .empty ⟨130, 531707, (some ⟨7457, (-534266), (-127033), 285339⟩)⟩ .empty))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨134, 540188, (some ⟨8454, (-492607), (-122955), 258524⟩)⟩ .empty) ⟨136, 544181, (some ⟨9205, (-479361), (-121404), 249531⟩)⟩ .empty) ⟨138, 548882, (some ⟨7892, (-455717), (-117555), 233967⟩)⟩ (.node .empty ⟨141, 554589, (some ⟨6531, (-426195), (-112693), 214651⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨132, 536083, (some ⟨8470, (-517343), (-125575), 274170⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨132, 536083, (some ⟨8470, (-517343), (-125575), 274170⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨125, 522124, (some ⟨1352, (-566705), (-126835), 306138⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨125, 522124, (some ⟨1352, (-566705), (-126835), 306138⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨146, 562821, (some ⟨(-930), (-360255), (-99292), 171976⟩)⟩ .empty) ⟨148, 565765, (some ⟨(-5031), (-333662), (-92900), 154518⟩)⟩ .empty) ⟨150, 568570, (some ⟨(-9529), (-309467), (-86177), 138072⟩)⟩ (.node (.node .empty ⟨152, 571181, (some ⟨(-17206), (-272078), (-76232), 113941⟩)⟩ .empty) ⟨154, 573986, (some ⟨(-19821), (-247217), (-72120), 100333⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨158, 579104, (some ⟨(-33339), (-196523), (-54584), 65282⟩)⟩ .empty) ⟨160, 581088, (some ⟨(-37973), (-186901), (-47735), 55318⟩)⟩ .empty) ⟨163, 584583, (some ⟨(-46984), (-141738), (-36696), 29603⟩)⟩ (.node .empty ⟨166, 587499, (some ⟨(-45021), (-140505), (-36901), 29050⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨156, 576555, (some ⟨(-26084), (-222824), (-63844), 83446⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨156, 576555, (some ⟨(-26084), (-222824), (-63844), 83446⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨178, 597243, (some ⟨(-52166), (-92790), (-23124), 0⟩)⟩ .empty) ⟨187, 602761, (some ⟨(-66775), (-58149), (-3319), (-26568)⟩)⟩ .empty) ⟨198, 607769, (some ⟨(-61764), (-55842), (-2969), (-27407)⟩)⟩ (.node .empty ⟨211, 612582, (some ⟨(-56156), (-59114), (-2932), (-23445)⟩)⟩ .empty))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨307, 625210, (some ⟨(-55549), (-125681), 1754, 32356⟩)⟩ .empty) ⟨342, 631963, (some ⟨(-41435), (-173337), (-6636), 59265⟩)⟩ .empty) ⟨367, 639128, (some ⟨(-18727), (-195144), (-20342), 70355⟩)⟩ (.node .empty ⟨392, 648686, (some ⟨6080, (-200030), (-32749), 71378⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨244, 621509, (some ⟨(-66216), (-84792), 9809, 3752⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨244, 621509, (some ⟨(-66216), (-84792), 9809, 3752⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨171, 591948, (some ⟨(-56417), (-93794), (-22349), 0⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨171, 591948, (some ⟨(-56417), (-93794), (-22349), 0⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨144, 559591, (some ⟨933, (-380348), (-103295), 184897⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨144, 559591, (some ⟨933, (-380348), (-103295), 184897⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨114, 500584, (some ⟨(-21565), (-581311), (-114894), 316117⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨114, 500584, (some ⟨(-21565), (-581311), (-114894), 316117⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-69), 379602, (some ⟨(-179180), (-62253), 0, (-20464)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-69), 379602, (some ⟨(-179180), (-62253), 0, (-20464)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4ll : Staircase := (.node (.node (.node (.node .empty ⟨(-427), (-42144), (some ⟨(-96008), (-136036), 9544, 42448⟩)⟩ .empty) ⟨(-349), (-6362), (some ⟨(-76152), (-180921), (-26412), 95264⟩)⟩ .empty) ⟨(-306), 46298, (some ⟨(-47257), (-217678), (-84100), 148840⟩)⟩ (.node .empty ⟨(-279), 87670, (some ⟨(-53866), (-189948), (-103512), 143605⟩)⟩ .empty)) ⟨(-259), 119936, (some ⟨(-120274), (-74633), (-44304), 36208⟩)⟩ (.node (.node .empty ⟨(-244), 140000, (some ⟨(-145633), (-40027), (-20695), 0⟩)⟩ .empty) ⟨(-232), 151943, (some ⟨(-161127), (-8356), (-6390), (-25079)⟩)⟩ (.node .empty ⟨(-223), 162640, (some ⟨(-163853), (-7418), (-4871), (-27158)⟩)⟩ .empty)))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node .empty ⟨(-208), 179981, (some ⟨(-169433), (-5415), 0, (-32954)⟩)⟩ .empty) ⟨(-202), 186166, (some ⟨(-169794), (-6049), 0, (-32963)⟩)⟩ (.node .empty ⟨(-197), 191282, (some ⟨(-169649), (-11807), 0, (-30269)⟩)⟩ .empty)) ⟨(-193), 195693, (some ⟨(-169381), (-16196), 0, (-28358)⟩)⟩ (.node (.node .empty ⟨(-189), 199681, (some ⟨(-171105), (-45598), 0, (-6655)⟩)⟩ .empty) ⟨(-184), 204051, (some ⟨(-187338), (-65549), 16955, 0⟩)⟩ (.node .empty ⟨(-179), 208210, (some ⟨(-191910), (-69746), 21840, 0⟩)⟩ .empty)))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-215), 171972, (some ⟨(-168575), (-5135), (-399), (-32379)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-215), 171972, (some ⟨(-168575), (-5135), (-399), (-32379)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node (.node .empty ⟨(-151), 219692, (some ⟨(-200083), (-209214), 35419, 76741⟩)⟩ .empty) ⟨(-110), 235718, (some ⟨(-186642), (-254203), 22269, 108466⟩)⟩ .empty) ⟨(-73), 256723, (some ⟨(-153488), (-334137), (-14438), 172330⟩)⟩ (.node .empty ⟨(-44), 298039, (some ⟨(-102211), (-410719), (-63992), 228104⟩)⟩ .empty)) ⟨(-23), 335039, (some ⟨(-65854), (-424615), (-96436), 241684⟩)⟩ (.node (.node .empty ⟨(-7), 364955, (some ⟨(-48730), (-397325), (-108891), 225371⟩)⟩ .empty) ⟨6, 385417, (some ⟨(-56919), (-308046), (-94171), 163446⟩)⟩ (.node .empty ⟨16, 400869, (some ⟨(-80475), (-203624), (-64488), 89680⟩)⟩ .empty)))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node .empty ⟨36, 425042, (some ⟨(-116533), (-82296), (-17904), 0⟩)⟩ .empty) ⟨47, 437206, (some ⟨(-114859), (-71745), (-15976), (-6155)⟩)⟩ (.node .empty ⟨60, 451263, (some ⟨(-119487), (-59480), (-4203), (-21958)⟩)⟩ .empty)) ⟨75, 464751, (some ⟨(-117277), (-44501), (-247), (-30862)⟩)⟩ (.node (.node .empty ⟨96, 480596, (some ⟨(-108491), (-52672), 0, (-26495)⟩)⟩ .empty) ⟨159, 502353, (some ⟨(-124226), (-147753), 20359, 40491⟩)⟩ (.node .empty ⟨230, 530541, (some ⟨(-61813), (-293377), (-28228), 133436⟩)⟩ .empty)))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨26, 414374, (some ⟨(-104480), (-122574), (-34787), 30506⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨26, 414374, (some ⟨(-104480), (-122574), (-34787), 30506⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-172), 213334, (some ⟨(-190502), (-74764), 20949, 1576⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-172), 213334, (some ⟨(-190502), (-74764), 20949, 1576⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box008
