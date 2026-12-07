module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box014
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨5000,6250,11000,12000⟩
def d : ℤ := 208
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1llllll : Staircase := (.node (.node (.node .empty ⟨(-833), (-44959), (some ⟨4311, (-16920), (-4505), (-28563)⟩)⟩ .empty) ⟨(-685), (-44859), (some ⟨8362, (-32662), (-8769), (-16955)⟩)⟩ (.node .empty ⟨(-617), (-44766), (some ⟨12068, (-47137), (-12655), (-6312)⟩)⟩ .empty)) ⟨(-587), (-44696), (some ⟨14469, (-55397), (-15254), 0⟩)⟩ (.node (.node .empty ⟨(-573), (-44514), (some ⟨15930, (-52496), (-17648), 0⟩)⟩ .empty) ⟨(-565), (-44290), (some ⟨16672, (-52541), (-18832), 887⟩)⟩ .empty))
private theorem g1llllll_ok : g1llllll.pass checker1 = true := by decide +kernel
def g1lllllr : Staircase := (.node (.node (.node .empty ⟨(-551), (-43836), (some ⟨18276, (-57379), (-20615), 4738⟩)⟩ .empty) ⟨(-543), (-43548), (some ⟨19253, (-60448), (-21717), 7183⟩)⟩ (.node .empty ⟨(-536), (-43276), (some ⟨20100, (-62870), (-22767), 9278⟩)⟩ .empty)) ⟨(-532), (-43119), (some ⟨20647, (-64579), (-23386), 10644⟩)⟩ (.node (.node .empty ⟨(-528), (-42959), (some ⟨21142, (-65881), (-24047), 11859⟩)⟩ .empty) ⟨(-524), (-42777), (some ⟨21727, (-67705), (-24712), 13321⟩)⟩ .empty))
private theorem g1lllllr_ok : g1lllllr.pass checker1 = true := by decide +kernel
def g1lllll : Staircase := .node g1llllll ⟨(-558), (-44070), (some ⟨17424, (-54912), (-19682), 2776⟩)⟩ g1lllllr
private theorem g1lllll_point : checker1 ⟨(-558), (-44070), (some ⟨17424, (-54912), (-19682), 2776⟩)⟩ = true := by decide +kernel
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllll_point,g1llllll_ok⟩,g1lllllr_ok⟩
def g1llllrl : Staircase := (.node (.node (.node .empty ⟨(-516), (-42417), (some ⟨22965, (-71562), (-26120), 16414⟩)⟩ .empty) ⟨(-512), (-42230), (some ⟨23620, (-73602), (-26865), 18050⟩)⟩ (.node .empty ⟨(-508), (-42024), (some ⟨24300, (-75722), (-27638), 19750⟩)⟩ .empty)) ⟨(-504), (-41825), (some ⟨24917, (-77355), (-28460), 21268⟩)⟩ (.node (.node .empty ⟨(-500), (-41604), (some ⟨25649, (-79627), (-29295), 23095⟩)⟩ .empty) ⟨(-496), (-41385), (some ⟨26314, (-81387), (-30180), 24731⟩)⟩ .empty))
private theorem g1llllrl_ok : g1llllrl.pass checker1 = true := by decide +kernel
def g1llllrr : Staircase := (.node (.node (.node .empty ⟨(-485), (-40722), (some ⟨28559, (-88333), (-32756), 30338⟩)⟩ .empty) ⟨(-479), (-40322), (some ⟨29978, (-92378), (-34335), 33600⟩)⟩ .empty) ⟨(-472), (-39836), (some ⟨31526, (-96787), (-36261), 37424⟩)⟩ (.node (.node .empty ⟨(-466), (-39384), (some ⟨32921, (-100700), (-38026), 40870⟩)⟩ .empty) ⟨(-460), (-38903), (some ⟨34541, (-105655), (-39897), 44897⟩)⟩ .empty))
private theorem g1llllrr_ok : g1llllrr.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := .node g1llllrl ⟨(-491), (-41094), (some ⟨27304, (-84449), (-31316), 27203⟩)⟩ g1llllrr
private theorem g1llllr_point : checker1 ⟨(-491), (-41094), (some ⟨27304, (-84449), (-31316), 27203⟩)⟩ = true := by decide +kernel
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llllr_point,g1llllrl_ok⟩,g1llllrr_ok⟩
def g1llll : Staircase := .node g1lllll ⟨(-520), (-42610), (some ⟨22335, (-69597), (-25403), 14839⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-520), (-42610), (some ⟨22335, (-69597), (-25403), 14839⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrll : Staircase := (.node (.node (.node .empty ⟨(-448), (-37838), (some ⟨37960, (-115686), (-44033), 53372⟩)⟩ .empty) ⟨(-442), (-37254), (some ⟨39758, (-120726), (-46316), 57820⟩)⟩ (.node .empty ⟨(-436), (-36622), (some ⟨41856, (-127095), (-48759), 63032⟩)⟩ .empty)) ⟨(-429), (-35836), (some ⟨44299, (-134023), (-51828), 69083⟩)⟩ (.node (.node .empty ⟨(-423), (-35101), (some ⟨46521, (-140236), (-54661), 74584⟩)⟩ .empty) ⟨(-417), (-34315), (some ⟨49123, (-148081), (-57719), 81048⟩)⟩ .empty))
private theorem g1lllrll_ok : g1lllrll.pass checker1 = true := by decide +kernel
def g1lllrlr : Staircase := (.node (.node (.node .empty ⟨(-409), (-33175), (some ⟨52408, (-156848), (-62116), 89182⟩)⟩ .empty) ⟨(-404), (-32402), (some ⟨54947, (-164445), (-65125), 95487⟩)⟩ (.node .empty ⟨(-398), (-31404), (some ⟨57930, (-172751), (-68962), 102889⟩)⟩ .empty)) ⟨(-393), (-30511), (some ⟨60538, (-179884), (-72382), 109362⟩)⟩ (.node (.node .empty ⟨(-389), (-29753), (some ⟨62998, (-187193), (-75323), 115470⟩)⟩ .empty) ⟨(-386), (-29156), (some ⟨64932, (-192942), (-77636), 120274⟩)⟩ .empty))
private theorem g1lllrlr_ok : g1lllrlr.pass checker1 = true := by decide +kernel
def g1lllrl : Staircase := .node g1lllrll ⟨(-413), (-33758), (some ⟨50729, (-152369), (-59865), 85023⟩)⟩ g1lllrlr
private theorem g1lllrl_point : checker1 ⟨(-413), (-33758), (some ⟨50729, (-152369), (-59865), 85023⟩)⟩ = true := by decide +kernel
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllrl_point,g1lllrll_ok⟩,g1lllrlr_ok⟩
def g1lllrrl : Staircase := (.node (.node (.node .empty ⟨(-380), (-27889), (some ⟨68501, (-201388), (-82516), 128548⟩)⟩ .empty) ⟨(-377), (-27216), (some ⟨70669, (-207764), (-85129), 133915⟩)⟩ (.node .empty ⟨(-374), (-26513), (some ⟨72933, (-214419), (-87855), 139517⟩)⟩ .empty)) ⟨(-370), (-25530), (some ⟨75687, (-221731), (-91581), 146353⟩)⟩ (.node (.node .empty ⟨(-366), (-24487), (some ⟨78588, (-229422), (-95515), 153557⟩)⟩ .empty) ⟨(-361), (-23097), (some ⟨82545, (-240130), (-100778), 163388⟩)⟩ .empty))
private theorem g1lllrrl_ok : g1lllrrl.pass checker1 = true := by decide +kernel
def g1lllrrr : Staircase := (.node (.node (.node .empty ⟨(-345), (-17876), (some ⟨97568, (-279920), (-120584), 199928⟩)⟩ .empty) ⟨(-338), (-15153), (some ⟨104742, (-298444), (-130643), 217818⟩)⟩ .empty) ⟨(-333), (-13014), (some ⟨110618, (-314109), (-138614), 232446⟩)⟩ (.node (.node .empty ⟨(-328), (-10692), (some ⟨116962, (-330995), (-147242), 248248⟩)⟩ .empty) ⟨(-323), (-8169), (some ⟨122975, (-345658), (-156265), 263409⟩)⟩ .empty))
private theorem g1lllrrr_ok : g1lllrrr.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := .node g1lllrrl ⟨(-353), (-20645), (some ⟨89787, (-260289), (-110113), 181361⟩)⟩ g1lllrrr
private theorem g1lllrr_point : checker1 ⟨(-353), (-20645), (some ⟨89787, (-260289), (-110113), 181361⟩)⟩ = true := by decide +kernel
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllrr_point,g1lllrrl_ok⟩,g1lllrrr_ok⟩
def g1lllr : Staircase := .node g1lllrl ⟨(-383), (-28536), (some ⟨66771, (-196998), (-80079), 124257⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-383), (-28536), (some ⟨66771, (-196998), (-80079), 124257⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-454), (-38390), (some ⟨36121, (-110081), (-41900), 48802⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-454), (-38390), (some ⟨36121, (-110081), (-41900), 48802⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrlll : Staircase := (.node (.node (.node .empty ⟨(-315), (-3655), (some ⟨134636, (-375896), (-172705), 292640⟩)⟩ .empty) ⟨(-312), (-1791), (some ⟨139148, (-387192), (-179345), 304031⟩)⟩ (.node .empty ⟨(-309), 168, (some ⟨143877, (-399019), (-186325), 315984⟩)⟩ .empty)) ⟨(-306), 2239, (some ⟨147729, (-406988), (-193163), 326050⟩)⟩ (.node (.node .empty ⟨(-303), 4426, (some ⟨154011, (-424294), (-201376), 341656⟩)⟩ .empty) ⟨(-300), 6734, (some ⟨158236, (-433067), (-208920), 352758⟩)⟩ .empty))
private theorem g1llrlll_ok : g1llrlll.pass checker1 = true := by decide +kernel
def g1llrllr : Staircase := (.node (.node (.node .empty ⟨(-294), 11756, (some ⟨170178, (-461201), (-226605), 381851⟩)⟩ .empty) ⟨(-291), 14487, (some ⟨175002, (-471205), (-235349), 394646⟩)⟩ (.node .empty ⟨(-288), 17382, (some ⟨181472, (-487048), (-245276), 411200⟩)⟩ .empty)) ⟨(-285), 20448, (some ⟨188290, (-503722), (-255765), 428662⟩)⟩ (.node (.node .empty ⟨(-282), 23695, (some ⟨193822, (-515210), (-265956), 443505⟩)⟩ .empty) ⟨(-279), 27145, (some ⟨199570, (-527120), (-276653), 459023⟩)⟩ .empty))
private theorem g1llrllr_ok : g1llrllr.pass checker1 = true := by decide +kernel
def g1llrll : Staircase := .node g1llrlll ⟨(-297), 9175, (some ⟨163872, (-447019), (-217427), 367120⟩)⟩ g1llrllr
private theorem g1llrll_point : checker1 ⟨(-297), 9175, (some ⟨163872, (-447019), (-217427), 367120⟩)⟩ = true := by decide +kernel
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrll_point,g1llrlll_ok⟩,g1llrllr_ok⟩
def g1llrlrl : Staircase := (.node (.node (.node .empty ⟨(-273), 34693, (some ⟨214078, (-558346), (-301024), 495785⟩)⟩ .empty) ⟨(-270), 38823, (some ⟨220639, (-571872), (-313519), 513741⟩)⟩ (.node .empty ⟨(-267), 43216, (some ⟨227470, (-585925), (-326666), 532560⟩)⟩ .empty)) ⟨(-264), 47888, (some ⟨234584, (-600533), (-340507), 552294⟩)⟩ (.node (.node .empty ⟨(-260), 54588, (some ⟨243771, (-618347), (-359636), 578516⟩)⟩ .empty) ⟨(-256), 61875, (some ⟨253411, (-636970), (-380096), 606385⟩)⟩ .empty))
private theorem g1llrlrl_ok : g1llrlrl.pass checker1 = true := by decide +kernel
def g1llrlrr : Staircase := (.node (.node (.node .empty ⟨(-248), 78431, (some ⟨271464, (-668219), (-423619), 662001⟩)⟩ .empty) ⟨(-244), 87828, (some ⟨277141, (-670294), (-444783), 682750⟩)⟩ .empty) ⟨(-240), 98057, (some ⟨282280, (-672946), (-466864), 705205⟩)⟩ (.node (.node .empty ⟨(-236), 109192, (some ⟨291060, (-684074), (-492842), 734650⟩)⟩ .empty) ⟨(-233), 118181, (some ⟨290728, (-673774), (-508168), 744989⟩)⟩ .empty))
private theorem g1llrlrr_ok : g1llrlrr.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := .node g1llrlrl ⟨(-252), 69802, (some ⟨260931, (-648040), (-400262), 630631⟩)⟩ g1llrlrr
private theorem g1llrlr_point : checker1 ⟨(-252), 69802, (some ⟨260931, (-648040), (-400262), 630631⟩)⟩ = true := by decide +kernel
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrlr_point,g1llrlrl_ok⟩,g1llrlrr_ok⟩
def g1llrl : Staircase := .node g1llrll ⟨(-276), 30806, (some ⟨207772, (-545319), (-289143), 478641⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-276), 30806, (some ⟨207772, (-545319), (-289143), 478641⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrll : Staircase := (.node (.node (.node .empty ⟨(-227), 137929, (some ⟨292747, (-661863), (-543107), 773728⟩)⟩ .empty) ⟨(-224), 148746, (some ⟨288134, (-640983), (-557275), 778496⟩)⟩ (.node .empty ⟨(-221), 160227, (some ⟨283553, (-619205), (-572033), 783053⟩)⟩ .empty)) ⟨(-218), 172390, (some ⟨278142, (-597972), (-586976), 788582⟩)⟩ (.node (.node .empty ⟨(-215), 185253, (some ⟨265631, (-558094), (-596411), 780443⟩)⟩ .empty) ⟨(-212), 198824, (some ⟨252432, (-519860), (-605912), 773636⟩)⟩ .empty))
private theorem g1llrrll_ok : g1llrrll.pass checker1 = true := by decide +kernel
def g1llrrlr : Staircase := (.node (.node (.node .empty ⟨(-208), 218016, (some ⟨226687, (-452285), (-611976), 751308⟩)⟩ .empty) ⟨(-206), 228071, (some ⟨212575, (-416148), (-613936), 737924⟩)⟩ (.node .empty ⟨(-204), 238424, (some ⟨195512, (-374807), (-613214), 719893⟩)⟩ .empty)) ⟨(-202), 249060, (some ⟨178632, (-336249), (-612793), 703709⟩)⟩ (.node (.node .empty ⟨(-200), 259967, (some ⟨156738, (-288509), (-607439), 679015⟩)⟩ .empty) ⟨(-198), 271126, (some ⟨133555, (-239477), (-600520), 652234⟩)⟩ .empty))
private theorem g1llrrlr_ok : g1llrrlr.pass checker1 = true := by decide +kernel
def g1llrrl : Staircase := .node g1llrrll ⟨(-210), 208265, (some ⟨241226, (-489513), (-610381), 765290⟩)⟩ g1llrrlr
private theorem g1llrrl_point : checker1 ⟨(-210), 208265, (some ⟨241226, (-489513), (-610381), 765290⟩)⟩ = true := by decide +kernel
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrrl_point,g1llrrll_ok⟩,g1llrrlr_ok⟩
def g1llrrrl : Staircase := (.node (.node (.node .empty ⟨(-194), 294114, (some ⟨85495, (-144873), (-584173), 598301⟩)⟩ .empty) ⟨(-193), 299984, (some ⟨71600, (-119142), (-577867), 581926⟩)⟩ (.node .empty ⟨(-192), 305899, (some ⟨58696, (-96132), (-572535), 567735⟩)⟩ .empty)) ⟨(-191), 311856, (some ⟨45368, (-72869), (-566588), 552849⟩)⟩ (.node (.node .empty ⟨(-190), 317857, (some ⟨32198, (-50641), (-560683), 538497⟩)⟩ .empty) ⟨(-189), 323900, (some ⟨19911, (-30678), (-555636), 525975⟩)⟩ .empty))
private theorem g1llrrrl_ok : g1llrrrl.pass checker1 = true := by decide +kernel
def g1llrrrr : Staircase := (.node (.node (.node .empty ⟨(-187), 336154, (some ⟨2137, (-3131), (-552930), 513092⟩)⟩ .empty) ⟨(-186), 342407, (some ⟨0, 0, (-559385), 518415⟩)⟩ .empty) ⟨(-185), 348791, (some ⟨0, 0, (-568506), 527536⟩)⟩ (.node (.node .empty ⟨(-184), 355314, (some ⟨0, 0, (-577825), 536855⟩)⟩ .empty) ⟨(-183), 361981, (some ⟨0, 0, (-587350), 546380⟩)⟩ .empty))
private theorem g1llrrrr_ok : g1llrrrr.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := .node g1llrrrl ⟨(-188), 329995, (some ⟨10190, (-15330), (-553352), 517978⟩)⟩ g1llrrrr
private theorem g1llrrr_point : checker1 ⟨(-188), 329995, (some ⟨10190, (-15330), (-553352), 517978⟩)⟩ = true := by decide +kernel
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrrr_point,g1llrrrl_ok⟩,g1llrrrr_ok⟩
def g1llrr : Staircase := .node g1llrrl ⟨(-196), 282517, (some ⟨109573, (-191120), (-592543), 624919⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-196), 282517, (some ⟨109573, (-191120), (-592543), 624919⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-230), 127751, (some ⟨293533, (-672779), (-526631), 762459⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-230), 127751, (some ⟨293533, (-672779), (-526631), 762459⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-319), (-5988), (some ⟨128620, (-360309), (-164213), 277555⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-319), (-5988), (some ⟨128620, (-360309), (-164213), 277555⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrllll : Staircase := (.node (.node (.node .empty ⟨(-181), 375762, (some ⟨0, 0, (-607036), 566066⟩)⟩ .empty) ⟨(-180), 382883, (some ⟨0, 0, (-617209), 576239⟩)⟩ (.node .empty ⟨(-179), 390165, (some ⟨0, 0, (-627612), 586642⟩)⟩ .empty)) ⟨(-178), 397611, (some ⟨0, 0, (-638249), 597279⟩)⟩ (.node (.node .empty ⟨(-177), 405226, (some ⟨0, 0, (-649128), 608158⟩)⟩ .empty) ⟨(-176), 413016, (some ⟨0, 0, (-660255), 619285⟩)⟩ .empty))
private theorem g1lrllll_ok : g1lrllll.pass checker1 = true := by decide +kernel
def g1lrlllr : Staircase := (.node (.node (.node .empty ⟨(-174), 421940, (some ⟨(-435514), 182267, (-40970), 0⟩)⟩ .empty) ⟨(-173), 424524, (some ⟨(-437586), 182036, (-40970), 0⟩)⟩ (.node .empty ⟨(-172), 427115, (some ⟨(-439647), 181802, (-40970), 0⟩)⟩ .empty)) ⟨(-171), 429711, (some ⟨(-441697), 181567, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-170), 432314, (some ⟨(-443736), 181330, (-40970), 0⟩)⟩ .empty) ⟨(-169), 434924, (some ⟨(-445765), 181092, (-40970), 0⟩)⟩ .empty))
private theorem g1lrlllr_ok : g1lrlllr.pass checker1 = true := by decide +kernel
def g1lrlll : Staircase := .node g1lrllll ⟨(-175), 419363, (some ⟨(-433432), 182498, (-40970), 0⟩)⟩ g1lrlllr
private theorem g1lrlll_point : checker1 ⟨(-175), 419363, (some ⟨(-433432), 182498, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlll_point,g1lrllll_ok⟩,g1lrlllr_ok⟩
def g1lrllrl : Staircase := (.node (.node (.node .empty ⟨(-167), 440163, (some ⟨(-449789), 180610, (-40970), 0⟩)⟩ .empty) ⟨(-166), 443654, none⟩ (.node .empty ⟨(-165), 445949, none⟩ .empty)) ⟨(-164), 448252, none⟩ (.node (.node .empty ⟨(-163), 450562, none⟩ .empty) ⟨(-162), 452879, none⟩ .empty))
private theorem g1lrllrl_ok : g1lrllrl.pass checker1 = true := by decide +kernel
def g1lrllrr : Staircase := (.node (.node (.node .empty ⟨(-160), 457536, none⟩ .empty) ⟨(-159), 459875, none⟩ .empty) ⟨(-158), 462221, none⟩ (.node (.node .empty ⟨(-157), 464574, none⟩ .empty) ⟨(-156), 465978, (some ⟨(-479268), 97629, 0, 0⟩)⟩ .empty))
private theorem g1lrllrr_ok : g1lrllrr.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := .node g1lrllrl ⟨(-161), 455204, none⟩ g1lrllrr
private theorem g1lrllr_point : checker1 ⟨(-161), 455204, none⟩ = true := by decide +kernel
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrllr_point,g1lrllrl_ok⟩,g1lrllrr_ok⟩
def g1lrll : Staircase := .node g1lrlll ⟨(-168), 437540, (some ⟨(-447782), 180852, (-40970), 0⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-168), 437540, (some ⟨(-447782), 180852, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrll : Staircase := (.node (.node (.node .empty ⟨(-154), 470257, (some ⟨(-480850), 94943, 0, 0⟩)⟩ .empty) ⟨(-153), 472396, (some ⟨(-481413), 93301, 0, 0⟩)⟩ (.node .empty ⟨(-152), 474017, (some ⟨(-487576), 10121, 40970, 0⟩)⟩ .empty)) ⟨(-151), 475588, (some ⟨(-487030), 7497, 40970, 0⟩)⟩ (.node (.node .empty ⟨(-150), 477152, (some ⟨(-486435), 4875, 40970, 0⟩)⟩ .empty) ⟨(-149), 478584, (some ⟨(-475377), (-118844), 64601, 33535⟩)⟩ .empty))
private theorem g1lrlrll_ok : g1lrlrll.pass checker1 = true := by decide +kernel
def g1lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-147), 480271, (some ⟨(-466460), (-198115), 75481, 58708⟩)⟩ .empty) ⟨(-146), 480911, (some ⟨(-460782), (-233450), 77929, 71742⟩)⟩ (.node .empty ⟨(-145), 481444, (some ⟨(-456352), (-262048), 79273, 83312⟩)⟩ .empty)) ⟨(-144), 481910, (some ⟨(-452392), (-285627), 79748, 93433⟩)⟩ (.node (.node .empty ⟨(-143), 482306, (some ⟨(-448790), (-305692), 79676, 102481⟩)⟩ .empty) ⟨(-142), 482659, (some ⟨(-444779), (-322081), 78857, 109922⟩)⟩ .empty))
private theorem g1lrlrlr_ok : g1lrlrlr.pass checker1 = true := by decide +kernel
def g1lrlrl : Staircase := .node g1lrlrll ⟨(-148), 479524, (some ⟨(-467965), (-187933), 74701, 55304⟩)⟩ g1lrlrlr
private theorem g1lrlrl_point : checker1 ⟨(-148), 479524, (some ⟨(-467965), (-187933), 74701, 55304⟩)⟩ = true := by decide +kernel
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlrl_point,g1lrlrll_ok⟩,g1lrlrlr_ok⟩
def g1lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-139), 483511, (some ⟨(-435692), (-361281), 76094, 129292⟩)⟩ .empty) ⟨(-137), 483959, (some ⟨(-431197), (-381162), 74180, 139914⟩)⟩ (.node .empty ⟨(-135), 484342, (some ⟨(-427296), (-397613), 72213, 149055⟩)⟩ .empty)) ⟨(-133), 484677, (some ⟨(-423732), (-412007), 70197, 157325⟩)⟩ (.node (.node .empty ⟨(-130), 485114, (some ⟨(-419204), (-429647), 67361, 167794⟩)⟩ .empty) ⟨(-127), 485493, (some ⟨(-414465), (-443300), 64280, 175971⟩)⟩ .empty))
private theorem g1lrlrrl_ok : g1lrlrrl.pass checker1 = true := by decide +kernel
def g1lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-119), 486329, (some ⟨(-405072), (-472658), 57433, 194568⟩)⟩ .empty) ⟨(-114), 486775, (some ⟨(-400614), (-487802), 53803, 204637⟩)⟩ .empty) ⟨(-107), 487345, (some ⟨(-395382), (-505322), 49356, 216518⟩)⟩ (.node (.node .empty ⟨(-100), 487884, (some ⟨(-389354), (-520794), 44356, 227199⟩)⟩ .empty) ⟨(-93), 488408, (some ⟨(-384683), (-535714), 40103, 237738⟩)⟩ .empty))
private theorem g1lrlrrr_ok : g1lrlrrr.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := .node g1lrlrrl ⟨(-123), 485937, (some ⟨(-409949), (-459633), 60979, 186276⟩)⟩ g1lrlrrr
private theorem g1lrlrr_point : checker1 ⟨(-123), 485937, (some ⟨(-409949), (-459633), 60979, 186276⟩)⟩ = true := by decide +kernel
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlrr_point,g1lrlrrl_ok⟩,g1lrlrrr_ok⟩
def g1lrlr : Staircase := .node g1lrlrl ⟨(-141), 482971, (some ⟨(-441813), (-336931), 78210, 117151⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-141), 482971, (some ⟨(-441813), (-336931), 78210, 117151⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-155), 468117, (some ⟨(-480252), 96586, 0, 0⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-155), 468117, (some ⟨(-480252), 96586, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrlll : Staircase := (.node (.node (.node .empty ⟨(-79), 489465, (some ⟨(-375165), (-561962), 31660, 256349⟩)⟩ .empty) ⟨(-74), 489856, (some ⟨(-371912), (-572089), 28566, 263689⟩)⟩ (.node .empty ⟨(-69), 490258, (some ⟨(-368786), (-581962), 25604, 270799⟩)⟩ .empty)) ⟨(-64), 490675, (some ⟨(-364594), (-590868), 22025, 277205⟩)⟩ (.node (.node .empty ⟨(-60), 491018, (some ⟨(-361938), (-599163), 19480, 283224⟩)⟩ .empty) ⟨(-56), 491374, (some ⟨(-359154), (-607782), 16791, 289519⟩)⟩ .empty))
private theorem g1lrrlll_ok : g1lrrlll.pass checker1 = true := by decide +kernel
def g1lrrllr : Staircase := (.node (.node (.node .empty ⟨(-48), 492123, (some ⟨(-352675), (-623822), 11032, 301069⟩)⟩ .empty) ⟨(-44), 492523, (some ⟨(-349462), (-633512), 7865, 308269⟩)⟩ (.node .empty ⟨(-41), 492830, (some ⟨(-347551), (-639976), 6138, 312727⟩)⟩ .empty)) ⟨(-38), 493150, (some ⟨(-345153), (-647406), 3815, 318154⟩)⟩ (.node (.node .empty ⟨(-35), 493478, (some ⟨(-341795), (-653431), 1034, 322501⟩)⟩ .empty) ⟨(-32), 493824, (some ⟨(-340945), (-661585), 0, 327955⟩)⟩ .empty))
private theorem g1lrrllr_ok : g1lrrllr.pass checker1 = true := by decide +kernel
def g1lrrll : Staircase := .node g1lrrlll ⟨(-52), 491742, (some ⟨(-355730), (-614528), 14018, 294209⟩)⟩ g1lrrllr
private theorem g1lrrll_point : checker1 ⟨(-52), 491742, (some ⟨(-355730), (-614528), 14018, 294209⟩)⟩ = true := by decide +kernel
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrll_point,g1lrrlll_ok⟩,g1lrrllr_ok⟩
def g1lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-26), 494630, (some ⟨(-340194), (-673881), 0, 334365⟩)⟩ .empty) ⟨(-23), 495098, (some ⟨(-340087), (-681607), 0, 338740⟩)⟩ (.node .empty ⟨(-20), 495616, (some ⟨(-339963), (-689695), 0, 343301⟩)⟩ .empty)) ⟨(-17), 496182, (some ⟨(-339820), (-698159), 0, 348052⟩)⟩ (.node (.node .empty ⟨(-14), 496806, (some ⟨(-339073), (-704663), 0, 351015⟩)⟩ .empty) ⟨(-12), 497255, (some ⟨(-339153), (-711581), 0, 355091⟩)⟩ .empty))
private theorem g1lrrlrl_ok : g1lrrlrl.pass checker1 = true := by decide +kernel
def g1lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-8), 498237, (some ⟨(-338703), (-723619), 0, 361529⟩)⟩ .empty) ⟨(-6), 498775, (some ⟨(-338538), (-730244), 0, 365155⟩)⟩ .empty) ⟨(-4), 499345, (some ⟨(-338423), (-737337), 0, 369100⟩)⟩ (.node (.node .empty ⟨(-2), 499949, (some ⟨(-338263), (-744498), 0, 373024⟩)⟩ .empty) ⟨0, 500584, (some ⟨(-336320), (-752199), (-1620), 377994⟩)⟩ .empty))
private theorem g1lrrlrr_ok : g1lrrlrr.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := .node g1lrrlrl ⟨(-10), 497732, (some ⟨(-339225), (-718714), 0, 359281⟩)⟩ g1lrrlrr
private theorem g1lrrlr_point : checker1 ⟨(-10), 497732, (some ⟨(-339225), (-718714), 0, 359281⟩)⟩ = true := by decide +kernel
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrlr_point,g1lrrlrl_ok⟩,g1lrrlrr_ok⟩
def g1lrrl : Staircase := .node g1lrrll ⟨(-29), 494206, (some ⟨(-340283), (-666492), 0, 330159⟩)⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-29), 494206, (some ⟨(-340283), (-666492), 0, 330159⟩)⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrll : Staircase := (.node (.node (.node .empty ⟨4, 501913, (some ⟨(-330446), (-763952), (-5741), 385083⟩)⟩ .empty) ⟨6, 502605, (some ⟨(-327760), (-773085), (-8168), 391405⟩)⟩ (.node .empty ⟨7, 502959, (some ⟨(-326680), (-777342), (-9063), 394145⟩)⟩ .empty)) ⟨8, 503318, (some ⟨(-324987), (-782482), (-10679), 397921⟩)⟩ (.node (.node .empty ⟨9, 503680, (some ⟨(-322948), (-784629), (-11989), 399079⟩)⟩ .empty) ⟨10, 504048, (some ⟨(-321814), (-789057), (-12931), 401934⟩)⟩ .empty))
private theorem g1lrrrll_ok : g1lrrrll.pass checker1 = true := by decide +kernel
def g1lrrrlr : Staircase := (.node (.node (.node .empty ⟨12, 504797, (some ⟨(-318580), (-795806), (-15228), 406059⟩)⟩ .empty) ⟨13, 505179, (some ⟨(-317398), (-800401), (-16208), 409021⟩)⟩ .empty) ⟨14, 505566, (some ⟨(-316200), (-805060), (-17201), 412024⟩)⟩ (.node (.node .empty ⟨15, 505959, (some ⟨(-313426), (-808288), (-19346), 414397⟩)⟩ .empty) ⟨16, 506355, (some ⟨(-312188), (-813058), (-20374), 417478⟩)⟩ .empty))
private theorem g1lrrrlr_ok : g1lrrrlr.pass checker1 = true := by decide +kernel
def g1lrrrl : Staircase := .node g1lrrrll ⟨11, 504420, (some ⟨(-319746), (-791274), (-14261), 403137⟩)⟩ g1lrrrlr
private theorem g1lrrrl_point : checker1 ⟨11, 504420, (some ⟨(-319746), (-791274), (-14261), 403137⟩)⟩ = true := by decide +kernel
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrrl_point,g1lrrrll_ok⟩,g1lrrrlr_ok⟩
def g1lrrrrl : Staircase := (.node (.node (.node .empty ⟨18, 507163, (some ⟨(-308753), (-820378), (-22829), 421981⟩)⟩ .empty) ⟨19, 507574, (some ⟨(-306793), (-826190), (-24705), 426279⟩)⟩ (.node .empty ⟨20, 507991, (some ⟨(-305480), (-831201), (-25798), 429522⟩)⟩ .empty)) ⟨21, 508412, (some ⟨(-304149), (-836279), (-26905), 432809⟩)⟩ (.node (.node .empty ⟨22, 508838, (some ⟨(-301901), (-838925), (-28367), 434298⟩)⟩ .empty) ⟨23, 509270, (some ⟨(-300535), (-844112), (-29502), 437655⟩)⟩ .empty))
private theorem g1lrrrrl_ok : g1lrrrrl.pass checker1 = true := by decide +kernel
def g1lrrrrr : Staircase := (.node (.node (.node .empty ⟨25, 510147, (some ⟨(-296855), (-852121), (-32147), 442613⟩)⟩ .empty) ⟨26, 510596, (some ⟨(-295437), (-857486), (-33324), 446083⟩)⟩ .empty) ⟨27, 511047, (some ⟨(-292376), (-861231), (-35732), 448894⟩)⟩ (.node (.node .empty ⟨28, 511505, (some ⟨(-290913), (-866713), (-36948), 452447⟩)⟩ .empty) ⟨29, 511968, (some ⟨(-288548), (-869612), (-38493), 454106⟩)⟩ .empty))
private theorem g1lrrrrr_ok : g1lrrrrr.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := .node g1lrrrrl ⟨24, 509706, (some ⟨(-298256), (-846825), (-30985), 439187⟩)⟩ g1lrrrrr
private theorem g1lrrrr_point : checker1 ⟨24, 509706, (some ⟨(-298256), (-846825), (-30985), 439187⟩)⟩ = true := by decide +kernel
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrrr_point,g1lrrrrl_ok⟩,g1lrrrrr_ok⟩
def g1lrrr : Staircase := .node g1lrrrl ⟨17, 506757, (some ⟨(-310933), (-817892), (-21417), 420600⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨17, 506757, (some ⟨(-310933), (-817892), (-21417), 420600⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨2, 501239, (some ⟨(-333413), (-757986), (-3659), 381482⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨2, 501239, (some ⟨(-333413), (-757986), (-3659), 381482⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-86), 488931, (some ⟨(-379524), (-548189), 35741, 246482⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-86), 488931, (some ⟨(-379524), (-548189), 35741, 246482⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-182), 368796, (some ⟨0, 0, (-597085), 556115⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-182), 368796, (some ⟨0, 0, (-597085), 556115⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlllll : Staircase := (.node (.node (.node .empty ⟨31, 512908, (some ⟨(-285529), (-880874), (-40997), 461404⟩)⟩ .empty) ⟨32, 513387, (some ⟨(-283218), (-887556), (-43220), 466385⟩)⟩ (.node .empty ⟨33, 513871, (some ⟨(-280779), (-890618), (-44821), 468156⟩)⟩ .empty)) ⟨34, 514360, (some ⟨(-278324), (-893705), (-46429), 469943⟩)⟩ (.node (.node .empty ⟨35, 514853, (some ⟨(-276720), (-899610), (-47761), 473777⟩)⟩ .empty) ⟨36, 515354, (some ⟨(-275096), (-905589), (-49109), 477659⟩)⟩ .empty))
private theorem g1rlllll_ok : g1rlllll.pass checker1 = true := by decide +kernel
def g1rllllr : Staircase := (.node (.node (.node .empty ⟨38, 516373, (some ⟨(-270927), (-914893), (-52131), 483482⟩)⟩ .empty) ⟨39, 516891, (some ⟨(-268387), (-918167), (-53798), 485391⟩)⟩ (.node .empty ⟨40, 517413, (some ⟨(-266682), (-924387), (-55209), 489427⟩)⟩ .empty)) ⟨41, 517943, (some ⟨(-264957), (-930685), (-56637), 493513⟩)⟩ (.node (.node .empty ⟨42, 518478, (some ⟨(-262346), (-938069), (-59152), 499050⟩)⟩ .empty) ⟨43, 519018, (some ⟨(-259725), (-941515), (-60879), 501077⟩)⟩ .empty))
private theorem g1rllllr_ok : g1rllllr.pass checker1 = true := by decide +kernel
def g1rllll : Staircase := .node g1rlllll ⟨37, 515861, (some ⟨(-273452), (-911643), (-50474), 481589⟩)⟩ g1rllllr
private theorem g1rllll_point : checker1 ⟨37, 515861, (some ⟨(-273452), (-911643), (-50474), 481589⟩)⟩ = true := by decide +kernel
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllll_point,g1rlllll_ok⟩,g1rllllr_ok⟩
def g1rlllrl : Staircase := (.node (.node (.node .empty ⟨45, 520117, (some ⟨(-255268), (-951541), (-64122), 507381⟩)⟩ .empty) ⟨46, 520676, (some ⟨(-253425), (-958179), (-65648), 511697⟩)⟩ (.node .empty ⟨47, 521241, (some ⟨(-249827), (-962809), (-68548), 515282⟩)⟩ .empty)) ⟨48, 521812, (some ⟨(-247110), (-966432), (-70341), 517433⟩)⟩ (.node (.node .empty ⟨49, 522388, (some ⟨(-245190), (-973257), (-71931), 521878⟩)⟩ .empty) ⟨50, 522971, (some ⟨(-243247), (-980166), (-73541), 526379⟩)⟩ .empty))
private theorem g1rlllrl_ok : g1rlllrl.pass checker1 = true := by decide +kernel
def g1rlllrr : Staircase := (.node (.node (.node .empty ⟨52, 524158, (some ⟨(-238482), (-990963), (-77019), 533202⟩)⟩ .empty) ⟨53, 524760, (some ⟨(-235666), (-994789), (-78878), 535484⟩)⟩ .empty) ⟨54, 525370, (some ⟨(-233629), (-1001972), (-80561), 540160⟩)⟩ (.node (.node .empty ⟨55, 525987, (some ⟨(-230776), (-1005882), (-82444), 542498⟩)⟩ .empty) ⟨56, 526608, (some ⟨(-228690), (-1013204), (-84164), 547265⟩)⟩ .empty))
private theorem g1rlllrr_ok : g1rlllrr.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := .node g1rlllrl ⟨51, 523562, (some ⟨(-240472), (-983919), (-75373), 528614⟩)⟩ g1rlllrr
private theorem g1rlllr_point : checker1 ⟨51, 523562, (some ⟨(-240472), (-983919), (-75373), 528614⟩)⟩ = true := by decide +kernel
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlllr_point,g1rlllrl_ok⟩,g1rlllrr_ok⟩
def g1rlll : Staircase := .node g1rllll ⟨44, 519565, (some ⟨(-257088), (-944985), (-62615), 503119⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨44, 519565, (some ⟨(-257088), (-944985), (-62615), 503119⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrll : Staircase := (.node (.node (.node .empty ⟨58, 527873, (some ⟨(-223660), (-1024655), (-87834), 554510⟩)⟩ .empty) ⟨59, 528516, (some ⟨(-220725), (-1028727), (-89770), 556953⟩)⟩ (.node .empty ⟨60, 529166, (some ⟨(-217502), (-1037463), (-92877), 563567⟩)⟩ .empty)) ⟨61, 529822, (some ⟨(-214516), (-1041617), (-94852), 566072⟩)⟩ (.node (.node .empty ⟨62, 530487, (some ⟨(-212265), (-1049387), (-96707), 571139⟩)⟩ .empty) ⟨63, 531157, (some ⟨(-209238), (-1053629), (-98710), 573703⟩)⟩ .empty))
private theorem g1rllrll_ok : g1rllrll.pass checker1 = true := by decide +kernel
def g1rllrlr : Staircase := (.node (.node (.node .empty ⟨65, 532521, (some ⟨(-203862), (-1065874), (-102638), 581483⟩)⟩ .empty) ⟨66, 533215, (some ⟨(-201503), (-1073952), (-104577), 586748⟩)⟩ (.node .empty ⟨67, 533914, (some ⟨(-198387), (-1078367), (-106637), 589425⟩)⟩ .empty)) ⟨68, 534621, (some ⟨(-194135), (-1083983), (-110127), 593900⟩)⟩ (.node (.node .empty ⟨69, 535336, (some ⟨(-191680), (-1092286), (-112146), 599323⟩)⟩ .empty) ⟨70, 536060, (some ⟨(-188490), (-1096826), (-114259), 602092⟩)⟩ .empty))
private theorem g1rllrlr_ok : g1rllrlr.pass checker1 = true := by decide +kernel
def g1rllrl : Staircase := .node g1rllrll ⟨64, 531836, (some ⟨(-206192), (-1057897), (-100723), 576284⟩)⟩ g1rllrlr
private theorem g1rllrl_point : checker1 ⟨64, 531836, (some ⟨(-206192), (-1057897), (-100723), 576284⟩)⟩ = true := by decide +kernel
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllrl_point,g1rllrll_ok⟩,g1rllrlr_ok⟩
def g1rllrrl : Staircase := (.node (.node (.node .empty ⟨72, 537527, (some ⟨(-182739), (-1109918), (-118467), 610445⟩)⟩ .empty) ⟨73, 538274, (some ⟨(-179483), (-1114582), (-120622), 613297⟩)⟩ (.node .empty ⟨74, 539029, (some ⟨(-176206), (-1119272), (-122789), 616165⟩)⟩ .empty)) ⟨75, 539790, (some ⟨(-173575), (-1128027), (-124940), 621879⟩)⟩ (.node (.node .empty ⟨76, 540561, (some ⟨(-170250), (-1132816), (-127139), 624814⟩)⟩ .empty) ⟨77, 541340, (some ⟨(-166904), (-1137633), (-129349), 627767⟩)⟩ .empty))
private theorem g1rllrrl_ok : g1rllrrl.pass checker1 = true := by decide +kernel
def g1rllrrr : Staircase := (.node (.node (.node .empty ⟨79, 542923, (some ⟨(-160785), (-1151543), (-133813), 636653⟩)⟩ .empty) ⟨80, 543726, (some ⟨(-157366), (-1156490), (-136069), 639693⟩)⟩ .empty) ⟨81, 544539, (some ⟨(-154547), (-1165724), (-138362), 645714⟩)⟩ (.node (.node .empty ⟨82, 545361, (some ⟨(-151078), (-1170776), (-140651), 648823⟩)⟩ .empty) ⟨83, 546190, (some ⟨(-147586), (-1175857), (-142953), 651951⟩)⟩ .empty))
private theorem g1rllrrr_ok : g1rllrrr.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := .node g1rllrrl ⟨78, 542126, (some ⟨(-164181), (-1146624), (-131570), 633633⟩)⟩ g1rllrrr
private theorem g1rllrr_point : checker1 ⟨78, 542126, (some ⟨(-164181), (-1146624), (-131570), 633633⟩)⟩ = true := by decide +kernel
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllrr_point,g1rllrrl_ok⟩,g1rllrrr_ok⟩
def g1rllr : Staircase := .node g1rllrl ⟨71, 536790, (some ⟨(-185281), (-1101392), (-116383), 604879⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨71, 536790, (some ⟨(-185281), (-1101392), (-116383), 604879⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨57, 527236, (some ⟨(-225795), (-1017189), (-86075), 549651⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨57, 527236, (some ⟨(-225795), (-1017189), (-86075), 549651⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrlll : Staircase := (.node (.node (.node .empty ⟨85, 547877, (some ⟨(-139806), (-1191828), (-149349), 663409⟩)⟩ .empty) ⟨86, 548733, (some ⟨(-136227), (-1197052), (-151714), 666642⟩)⟩ (.node .empty ⟨87, 549598, (some ⟨(-133190), (-1206807), (-154179), 673015⟩)⟩ .empty)) ⟨88, 550473, (some ⟨(-129556), (-1212141), (-156579), 676322⟩)⟩ (.node (.node .empty ⟨89, 551357, (some ⟨(-125898), (-1217506), (-158993), 679649⟩)⟩ .empty) ⟨90, 552251, (some ⟨(-122217), (-1222915), (-161420), 683006⟩)⟩ .empty))
private theorem g1rlrlll_ok : g1rlrlll.pass checker1 = true := by decide +kernel
def g1rlrllr : Staircase := (.node (.node (.node .empty ⟨92, 554065, (some ⟨(-115298), (-1238518), (-166456), 693020⟩)⟩ .empty) ⟨93, 554988, (some ⟨(-111534), (-1244074), (-168936), 696475⟩)⟩ (.node .empty ⟨94, 555919, (some ⟨(-106323), (-1251018), (-173270), 702183⟩)⟩ .empty)) ⟨95, 556861, (some ⟨(-102499), (-1256656), (-175793), 705706⟩)⟩ (.node (.node .empty ⟨96, 557812, (some ⟨(-98648), (-1262326), (-178330), 709250⟩)⟩ .empty) ⟨97, 558773, (some ⟨(-95232), (-1272934), (-181084), 716188⟩)⟩ .empty))
private theorem g1rlrllr_ok : g1rlrllr.pass checker1 = true := by decide +kernel
def g1rlrll : Staircase := .node g1rlrlll ⟨91, 553154, (some ⟨(-118511), (-1228354), (-163862), 686384⟩)⟩ g1rlrllr
private theorem g1rlrll_point : checker1 ⟨91, 553154, (some ⟨(-118511), (-1228354), (-163862), 686384⟩)⟩ = true := by decide +kernel
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrll_point,g1rlrlll_ok⟩,g1rlrllr_ok⟩
def g1rlrlrl : Staircase := (.node (.node (.node .empty ⟨99, 560725, (some ⟨(-87381), (-1284550), (-186256), 723460⟩)⟩ .empty) ⟨100, 561717, (some ⟨(-83417), (-1290423), (-188864), 727140⟩)⟩ (.node .empty ⟨101, 562719, (some ⟨(-79426), (-1296328), (-191488), 730842⟩)⟩ .empty)) ⟨102, 563732, (some ⟨(-75409), (-1302283), (-194127), 734578⟩)⟩ (.node (.node .empty ⟨103, 564755, (some ⟨(-71364), (-1308271), (-196782), 738336⟩)⟩ .empty) ⟨104, 565789, (some ⟨(-67293), (-1314308), (-199453), 742129⟩)⟩ .empty))
private theorem g1rlrlrl_ok : g1rlrlrl.pass checker1 = true := by decide +kernel
def g1rlrlrr : Staircase := (.node (.node (.node .empty ⟨106, 567890, (some ⟨(-59418), (-1331762), (-205151), 753382⟩)⟩ .empty) ⟨107, 568955, (some ⟨(-54913), (-1332658), (-207560), 753668⟩)⟩ .empty) ⟨108, 570035, (some ⟨(-51055), (-1344206), (-210631), 761211⟩)⟩ (.node (.node .empty ⟨109, 571121, (some ⟨(-46519), (-1345109), (-213047), 761509⟩)⟩ .empty) ⟨110, 572222, (some ⟨(-42576), (-1356824), (-216176), 769160⟩)⟩ .empty))
private theorem g1rlrlrr_ok : g1rlrlrr.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := .node g1rlrlrl ⟨105, 566833, (some ⟨(-63194), (-1320380), (-202139), 745945⟩)⟩ g1rlrlrr
private theorem g1rlrlr_point : checker1 ⟨105, 566833, (some ⟨(-63194), (-1320380), (-202139), 745945⟩)⟩ = true := by decide +kernel
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrlr_point,g1rlrlrl_ok⟩,g1rlrlrr_ok⟩
def g1rlrl : Staircase := .node g1rlrll ⟨98, 559744, (some ⟨(-91320), (-1278725), (-183662), 719813⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨98, 559744, (some ⟨(-91320), (-1278725), (-183662), 719813⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrll : Staircase := (.node (.node (.node .empty ⟨112, 574456, (some ⟨(-33712), (-1364117), (-221403), 773497⟩)⟩ .empty) ⟨113, 575588, (some ⟨(-29384), (-1370536), (-224222), 777550⟩)⟩ (.node .empty ⟨114, 576734, (some ⟨(-25026), (-1377009), (-227059), 781639⟩)⟩ .empty)) ⟨115, 577890, (some ⟨(-20638), (-1383520), (-229913), 785753⟩)⟩ (.node (.node .empty ⟨116, 579059, (some ⟨(-16219), (-1390084), (-232786), 789905⟩)⟩ .empty) ⟨117, 580239, (some ⟨(-10058), (-1398193), (-237924), 796739⟩)⟩ .empty))
private theorem g1rlrrll_ok : g1rlrrll.pass checker1 = true := by decide +kernel
def g1rlrrlr : Staircase := (.node (.node (.node .empty ⟨119, 582635, (some ⟨(-1039), (-1411559), (-243794), 805231⟩)⟩ .empty) ⟨120, 583850, (some ⟨3660, (-1412489), (-246250), 805597⟩)⟩ .empty) ⟨121, 585079, (some ⟨8233, (-1419250), (-249218), 809900⟩)⟩ (.node (.node .empty ⟨122, 586318, (some ⟨12839, (-1426051), (-252204), 814229⟩)⟩ .empty) ⟨123, 587571, (some ⟨17571, (-1426984), (-254660), 814612⟩)⟩ .empty))
private theorem g1rlrrlr_ok : g1rlrrlr.pass checker1 = true := by decide +kernel
def g1rlrrl : Staircase := .node g1rlrrll ⟨118, 581433, (some ⟨(-5391), (-1399117), (-240372), 797094⟩)⟩ g1rlrrlr
private theorem g1rlrrl_point : checker1 ⟨118, 581433, (some ⟨(-5391), (-1399117), (-240372), 797094⟩)⟩ = true := by decide +kernel
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrrl_point,g1rlrrll_ok⟩,g1rlrrlr_ok⟩
def g1rlrrrl : Staircase := (.node (.node (.node .empty ⟨125, 590110, (some ⟨26914, (-1440745), (-260698), 823386⟩)⟩ .empty) ⟨126, 591399, (some ⟨31635, (-1447704), (-263746), 827827⟩)⟩ (.node .empty ⟨127, 592701, (some ⟨36391, (-1454703), (-266814), 832294⟩)⟩ .empty)) ⟨128, 594014, (some ⟨41190, (-1455644), (-269279), 832704⟩)⟩ (.node (.node .empty ⟨129, 595341, (some ⟨47830, (-1458131), (-274172), 835962⟩)⟩ .empty) ⟨130, 596678, (some ⟨52667, (-1465202), (-277288), 840501⟩)⟩ .empty))
private theorem g1rlrrrl_ok : g1rlrrrl.pass checker1 = true := by decide +kernel
def g1rlrrrr : Staircase := (.node (.node (.node .empty ⟨132, 599392, (some ⟨62378, (-1473251), (-282890), 845505⟩)⟩ .empty) ⟨133, 600767, (some ⟨67303, (-1480426), (-286052), 850118⟩)⟩ .empty) ⟨134, 602156, (some ⟨72263, (-1487643), (-289234), 854759⟩)⟩ (.node (.node .empty ⟨135, 603556, (some ⟨77136, (-1488581), (-291701), 855213⟩)⟩ .empty) ⟨136, 604972, (some ⟨82008, (-1489515), (-294159), 855671⟩)⟩ .empty))
private theorem g1rlrrrr_ok : g1rlrrrr.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := .node g1rlrrrl ⟨131, 598028, (some ⟨57539, (-1472314), (-280424), 845067⟩)⟩ g1rlrrrr
private theorem g1rlrrr_point : checker1 ⟨131, 598028, (some ⟨57539, (-1472314), (-280424), 845067⟩)⟩ = true := by decide +kernel
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrrr_point,g1rlrrrl_ok⟩,g1rlrrrr_ok⟩
def g1rlrr : Staircase := .node g1rlrrl ⟨124, 588834, (some ⟨22148, (-1439807), (-258233), 822993⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨124, 588834, (some ⟨22148, (-1439807), (-258233), 822993⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨111, 573332, (some ⟨(-38010), (-1357734), (-218601), 769469⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨111, 573332, (some ⟨(-38010), (-1357734), (-218601), 769469⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨84, 547030, (some ⟨(-144667), (-1185342), (-145321), 658134⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨84, 547030, (some ⟨(-144667), (-1185342), (-145321), 658134⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrllll : Staircase := (.node (.node (.node .empty ⟨138, 607836, (some ⟨91930, (-1497731), (-299826), 860834⟩)⟩ .empty) ⟨139, 609287, (some ⟨97016, (-1505061), (-303066), 865562⟩)⟩ (.node .empty ⟨140, 610750, (some ⟨101923, (-1505992), (-305517), 866040⟩)⟩ .empty)) ⟨141, 612226, (some ⟨106829, (-1506918), (-307959), 866524⟩)⟩ (.node (.node .empty ⟨142, 613717, (some ⟨111734, (-1507841), (-310393), 867012⟩)⟩ .empty) ⟨143, 615216, (some ⟨116638, (-1508759), (-312818), 867506⟩)⟩ .empty))
private theorem g1rrllll_ok : g1rrllll.pass checker1 = true := by decide +kernel
def g1rrlllr : Staircase := (.node (.node (.node .empty ⟨145, 618255, (some ⟨126756, (-1517077), (-318523), 872799⟩)⟩ .empty) ⟨146, 619793, (some ⟨131677, (-1517989), (-320937), 873306⟩)⟩ (.node .empty ⟨147, 621343, (some ⟨136597, (-1518897), (-323343), 873818⟩)⟩ .empty)) ⟨148, 622906, (some ⟨141517, (-1519801), (-325741), 874334⟩)⟩ (.node (.node .empty ⟨149, 624480, (some ⟨146435, (-1520700), (-328131), 874855⟩)⟩ .empty) ⟨150, 626066, (some ⟨151353, (-1521596), (-330513), 875380⟩)⟩ .empty))
private theorem g1rrlllr_ok : g1rrlllr.pass checker1 = true := by decide +kernel
def g1rrlll : Staircase := .node g1rrllll ⟨144, 616730, (some ⟨121542, (-1509672), (-315235), 868003⟩)⟩ g1rrlllr
private theorem g1rrlll_point : checker1 ⟨144, 616730, (some ⟨121542, (-1509672), (-315235), 868003⟩)⟩ = true := by decide +kernel
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlll_point,g1rrllll_ok⟩,g1rrlllr_ok⟩
def g1rrllrl : Staircase := (.node (.node (.node .empty ⟨152, 629272, (some ⟨161186, (-1523374), (-335254), 876442⟩)⟩ .empty) ⟨153, 630894, (some ⟨165638, (-1517708), (-336630), 872681⟩)⟩ (.node .empty ⟨154, 632524, (some ⟨170533, (-1518580), (-338968), 873222⟩)⟩ .empty)) ⟨155, 634167, (some ⟨175428, (-1519448), (-341299), 873766⟩)⟩ (.node (.node .empty ⟨156, 635820, (some ⟨180321, (-1520312), (-343622), 874315⟩)⟩ .empty) ⟨157, 637484, (some ⟨187280, (-1522734), (-348715), 878017⟩)⟩ .empty))
private theorem g1rrllrl_ok : g1rrllrl.pass checker1 = true := by decide +kernel
def g1rrllrr : Staircase := (.node (.node (.node .empty ⟨159, 640843, (some ⟨195908, (-1511390), (-351215), 870610⟩)⟩ .empty) ⟨160, 642535, (some ⟨200766, (-1512224), (-353493), 871179⟩)⟩ .empty) ⟨161, 644240, (some ⟨205007, (-1506587), (-354684), 867529⟩)⟩ (.node (.node .empty ⟨162, 645955, (some ⟨209212, (-1500970), (-355848), 863904⟩)⟩ .empty) ⟨163, 647673, (some ⟨214030, (-1501779), (-358080), 864481⟩)⟩ .empty))
private theorem g1rrllrr_ok : g1rrllrr.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := .node g1rrllrl ⟨158, 639158, (some ⟨191612, (-1517052), (-349979), 874301⟩)⟩ g1rrllrr
private theorem g1rrllr_point : checker1 ⟨158, 639158, (some ⟨191612, (-1517052), (-349979), 874301⟩)⟩ = true := by decide +kernel
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrllr_point,g1rrllrl_ok⟩,g1rrllrr_ok⟩
def g1rrll : Staircase := .node g1rrlll ⟨151, 627663, (some ⟨156270, (-1522487), (-332888), 875909⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨151, 627663, (some ⟨156270, (-1522487), (-332888), 875909⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrll : Staircase := (.node (.node (.node .empty ⟨165, 651141, (some ⟨222295, (-1490615), (-360295), 857334⟩)⟩ .empty) ⟨166, 652888, (some ⟨226376, (-1485078), (-361366), 853809⟩)⟩ (.node .empty ⟨167, 654644, (some ⟨230423, (-1479560), (-362413), 850307⟩)⟩ .empty)) ⟨168, 656403, (some ⟨234436, (-1474077), (-363436), 846841⟩)⟩ (.node (.node .empty ⟨169, 658170, (some ⟨238414, (-1468613), (-364435), 843397⟩)⟩ .empty) ⟨170, 659944, (some ⟨242360, (-1463183), (-365413), 839988⟩)⟩ .empty))
private theorem g1rrlrll_ok : g1rrlrll.pass checker1 = true := by decide +kernel
def g1rrlrlr : Staircase := (.node (.node (.node .empty ⟨172, 663510, (some ⟨251398, (-1447749), (-368903), 832388⟩)⟩ .empty) ⟨173, 665300, (some ⟨254431, (-1436415), (-368650), 825192⟩)⟩ (.node .empty ⟨174, 667092, (some ⟨258216, (-1431150), (-369527), 821936⟩)⟩ .empty)) ⟨175, 668886, (some ⟨261149, (-1420008), (-369224), 814895⟩)⟩ (.node (.node .empty ⟨176, 670686, (some ⟨264857, (-1414821), (-370055), 811710⟩)⟩ .empty) ⟨177, 672489, (some ⟨267694, (-1403868), (-369706), 804818⟩)⟩ .empty))
private theorem g1rrlrlr_ok : g1rrlrlr.pass checker1 = true := by decide +kernel
def g1rrlrl : Staircase := .node g1rrlrll ⟨171, 661723, (some ⟨246272, (-1457772), (-366367), 836601⟩)⟩ g1rrlrlr
private theorem g1rrlrl_point : checker1 ⟨171, 661723, (some ⟨246272, (-1457772), (-366367), 836601⟩)⟩ = true := by decide +kernel
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlrl_point,g1rrlrll_ok⟩,g1rrlrlr_ok⟩
def g1rrlrrl : Staircase := (.node (.node (.node .empty ⟨179, 676096, (some ⟨272361, (-1376724), (-367792), 787711⟩)⟩ .empty) ⟨180, 677903, (some ⟨275039, (-1366214), (-367383), 781151⟩)⟩ (.node .empty ⟨181, 679707, (some ⟨276804, (-1350368), (-365813), 771180⟩)⟩ .empty)) ⟨182, 681509, (some ⟨279378, (-1340161), (-365368), 764844⟩)⟩ (.node (.node .empty ⟨183, 683311, (some ⟨281034, (-1324781), (-363777), 755208⟩)⟩ .empty) ⟨184, 685110, (some ⟨282634, (-1309664), (-362179), 745758⟩)⟩ .empty))
private theorem g1rrlrrl_ok : g1rrlrrl.pass checker1 = true := by decide +kernel
def g1rrlrrr : Staircase := (.node (.node (.node .empty ⟨186, 688697, (some ⟨285679, (-1280221), (-358970), 727416⟩)⟩ .empty) ⟨187, 690483, (some ⟨287127, (-1265883), (-357361), 718514⟩)⟩ .empty) ⟨188, 692265, (some ⟨288525, (-1251784), (-355749), 709779⟩)⟩ (.node (.node .empty ⟨189, 694036, (some ⟨288999, (-1233195), (-353060), 698202⟩)⟩ .empty) ⟨190, 695799, (some ⟨289429, (-1215030), (-350393), 686914⟩)⟩ .empty))
private theorem g1rrlrrr_ok : g1rrlrrr.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := .node g1rrlrrl ⟨185, 686906, (some ⟨285059, (-1299921), (-361690), 739760⟩)⟩ g1rrlrrr
private theorem g1rrlrr_point : checker1 ⟨185, 686906, (some ⟨285059, (-1299921), (-361690), 739760⟩)⟩ = true := by decide +kernel
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlrr_point,g1rrlrrl_ok⟩,g1rrlrrr_ok⟩
def g1rrlr : Staircase := .node g1rrlrl ⟨178, 674294, (some ⟨270479, (-1393042), (-369335), 798023⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨178, 674294, (some ⟨270479, (-1393042), (-369335), 798023⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨164, 649407, (some ⟨218180, (-1496188), (-359201), 860895⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨164, 649407, (some ⟨218180, (-1496188), (-359201), 860895⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrlll : Staircase := (.node (.node (.node .empty ⟨192, 699301, (some ⟨290168, (-1179919), (-345123), 665168⟩)⟩ .empty) ⟨193, 701036, (some ⟨289621, (-1158658), (-341505), 651974⟩)⟩ (.node .empty ⟨194, 702759, (some ⟨289049, (-1137980), (-337940), 639171⟩)⟩ .empty)) ⟨195, 704468, (some ⟨288455, (-1117873), (-334427), 626749⟩)⟩ (.node (.node .empty ⟨196, 706164, (some ⟨287839, (-1098307), (-330965), 614687⟩)⟩ .empty) ⟨197, 707844, (some ⟨286379, (-1075446), (-326612), 600567⟩)⟩ .empty))
private theorem g1rrrlll_ok : g1rrrlll.pass checker1 = true := by decide +kernel
def g1rrrllr : Staircase := (.node (.node (.node .empty ⟨199, 711154, (some ⟨284992, (-1032796), (-320285), 576044⟩)⟩ .empty) ⟨200, 712783, (some ⟨282719, (-1008554), (-315263), 561087⟩)⟩ (.node .empty ⟨201, 714387, (some ⟨280475, (-985179), (-310363), 546698⟩)⟩ .empty)) ⟨202, 715974, (some ⟨277502, (-959438), (-304746), 530845⟩)⟩ (.node (.node .empty ⟨203, 717537, (some ⟨275331, (-937797), (-300104), 517587⟩)⟩ .empty) ⟨204, 719078, (some ⟨271733, (-910986), (-293989), 501109⟩)⟩ .empty))
private theorem g1rrrllr_ok : g1rrrllr.pass checker1 = true := by decide +kernel
def g1rrrll : Staircase := .node g1rrrlll ⟨198, 709515, (some ⟨284920, (-1053316), (-322346), 586929⟩)⟩ g1rrrllr
private theorem g1rrrll_point : checker1 ⟨198, 709515, (some ⟨284920, (-1053316), (-322346), 586929⟩)⟩ = true := by decide +kernel
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrll_point,g1rrrlll_ok⟩,g1rrrllr_ok⟩
def g1rrrlrl : Staircase := (.node (.node (.node .empty ⟨206, 722083, (some ⟨264812, (-860807), (-282349), 470380⟩)⟩ .empty) ⟨207, 723552, (some ⟨260812, (-834731), (-276093), 454433⟩)⟩ (.node .empty ⟨208, 724982, (some ⟨256931, (-809858), (-270059), 439259⟩)⟩ .empty)) ⟨209, 726390, (some ⟨252534, (-783780), (-263576), 423357⟩)⟩ (.node (.node .empty ⟨210, 727767, (some ⟨247677, (-756768), (-256709), 406898⟩)⟩ .empty) ⟨211, 729106, (some ⟨243517, (-729666), (-251073), 391693⟩)⟩ .empty))
private theorem g1rrrlrl_ok : g1rrrlrl.pass checker1 = true := by decide +kernel
def g1rrrlrr : Staircase := (.node (.node (.node .empty ⟨213, 731691, (some ⟨232464, (-675025), (-236438), 358433⟩)⟩ .empty) ⟨214, 732942, (some ⟨226774, (-648304), (-229108), 342209⟩)⟩ .empty) ⟨215, 734139, (some ⟨220358, (-619927), (-221144), 324988⟩)⟩ (.node (.node .empty ⟨216, 735303, (some ⟨214272, (-593424), (-213620), 308949⟩)⟩ .empty) ⟨217, 736446, (some ⟨207605, (-565804), (-205616), 292245⟩)⟩ .empty))
private theorem g1rrrlrr_ok : g1rrrlrr.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := .node g1rrrlrl ⟨212, 730415, (some ⟨238430, (-703490), (-244157), 375760⟩)⟩ g1rrrlrr
private theorem g1rrrlr_point : checker1 ⟨212, 730415, (some ⟨238430, (-703490), (-244157), 375760⟩)⟩ = true := by decide +kernel
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrlr_point,g1rrrlrl_ok⟩,g1rrrlrr_ok⟩
def g1rrrl : Staircase := .node g1rrrll ⟨205, 720594, (some ⟨268935, (-888167), (-288838), 487153⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨205, 720594, (some ⟨268935, (-888167), (-288838), 487153⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrll : Staircase := (.node (.node (.node .empty ⟨219, 738572, (some ⟨193382, (-510137), (-189046), 258656⟩)⟩ .empty) ⟨220, 739581, (some ⟨186360, (-483745), (-181010), 242784⟩)⟩ (.node .empty ⟨221, 740559, (some ⟨178749, (-456353), (-172505), 226326⟩)⟩ .empty)) ⟨222, 741470, (some ⟨171032, (-429429), (-164004), 210182⟩)⟩ (.node (.node .empty ⟨223, 742351, (some ⟨162994, (-402363), (-155302), 193979⟩)⟩ .empty) ⟨224, 743188, (some ⟨155046, (-376323), (-146795), 178427⟩)⟩ .empty))
private theorem g1rrrrll_ok : g1rrrrll.pass checker1 = true := by decide +kernel
def g1rrrrlr : Staircase := (.node (.node (.node .empty ⟨226, 744754, (some ⟨138279, (-324134), (-129275), 147343⟩)⟩ .empty) ⟨227, 745441, (some ⟨129992, (-299429), (-120766), 132682⟩)⟩ .empty) ⟨228, 746085, (some ⟨121832, (-274854), (-112703), 118667⟩)⟩ (.node (.node .empty ⟨229, 746705, (some ⟨113140, (-250653), (-104009), 104323⟩)⟩ .empty) ⟨230, 747269, (some ⟨104564, (-227460), (-95527), 90614⟩)⟩ .empty))
private theorem g1rrrrlr_ok : g1rrrrlr.pass checker1 = true := by decide +kernel
def g1rrrrl : Staircase := .node g1rrrrll ⟨225, 744009, (some ⟨146749, (-350078), (-138063), 162779⟩)⟩ g1rrrrlr
private theorem g1rrrrl_point : checker1 ⟨225, 744009, (some ⟨146749, (-350078), (-138063), 162779⟩)⟩ = true := by decide +kernel
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrrl_point,g1rrrrll_ok⟩,g1rrrrlr_ok⟩
def g1rrrrrl : Staircase := (.node (.node (.node .empty ⟨232, 748328, (some ⟨104483, (-223376), (-94406), 88489⟩)⟩ .empty) ⟨233, 748865, (some ⟨105574, (-224069), (-94884), 89060⟩)⟩ (.node .empty ⟨234, 749404, (some ⟨106670, (-224764), (-95365), 89634⟩)⟩ .empty)) ⟨235, 749946, (some ⟨108119, (-225590), (-96364), 90740⟩)⟩ (.node (.node .empty ⟨236, 750491, (some ⟨109227, (-226293), (-96852), 91322⟩)⟩ .empty) ⟨238, 751067, (some ⟨34184, (-69656), (-30073), 1⟩)⟩ .empty))
private theorem g1rrrrrl_ok : g1rrrrrl.pass checker1 = true := by decide +kernel
def g1rrrrrr : Staircase := (.node (.node (.node .empty ⟨246, 752360, (some ⟨35370, (-66994), (-30541), 0⟩)⟩ .empty) ⟨250, 752975, (some ⟨35887, (-65674), (-30772), 1⟩)⟩ .empty) ⟨254, 753568, (some ⟨36410, (-64607), (-30961), 1⟩)⟩ (.node (.node .empty ⟨258, 754142, (some ⟨36834, (-63303), (-31187), 1⟩)⟩ .empty) ⟨261, 754560, (some ⟨37186, (-62575), (-31316), 1⟩)⟩ .empty))
private theorem g1rrrrrr_ok : g1rrrrrr.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := .node g1rrrrrl ⟨242, 751725, (some ⟨34803, (-68321), (-30308), 0⟩)⟩ g1rrrrrr
private theorem g1rrrrr_point : checker1 ⟨242, 751725, (some ⟨34803, (-68321), (-30308), 0⟩)⟩ = true := by decide +kernel
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrrr_point,g1rrrrrl_ok⟩,g1rrrrrr_ok⟩
def g1rrrr : Staircase := .node g1rrrrl ⟨231, 747794, (some ⟨103397, (-222687), (-93930), 87921⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨231, 747794, (some ⟨103397, (-222687), (-93930), 87921⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨218, 737522, (some ⟨200474, (-537510), (-197257), 275155⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨218, 737522, (some ⟨200474, (-537510), (-197257), 275155⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨191, 697556, (some ⟨289819, (-1197276), (-347747), 675906⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨191, 697556, (some ⟨289819, (-1197276), (-347747), 675906⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨137, 606396, (some ⟨87040, (-1496799), (-297372), 860365⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨137, 606396, (some ⟨87040, (-1496799), (-297372), 860365⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨30, 512434, (some ⟨(-287048), (-875207), (-39737), 457732⟩)⟩ g1r
private theorem g1_point : checker1 ⟨30, 512434, (some ⟨(-287048), (-875207), (-39737), 457732⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2llllll : Staircase := (.node (.node (.node .empty ⟨(-1086), (-89917), (some ⟨4311, (-16917), (-4504), (-28565)⟩)⟩ .empty) ⟨(-883), (-89729), (some ⟨4336, (-17068), (-4593), (-28403)⟩)⟩ (.node .empty ⟨(-788), (-89722), (some ⟨7099, (-28243), (-7533), (-20227)⟩)⟩ .empty)) ⟨(-745), (-89437), (some ⟨9058, (-34833), (-9918), (-14821)⟩)⟩ (.node (.node .empty ⟨(-726), (-89135), (some ⟨9662, (-34892), (-11480), (-13350)⟩)⟩ .empty) ⟨(-706), (-88630), (some ⟨10739, (-40902), (-12964), (-8968)⟩)⟩ (.node .empty ⟨(-694), (-88423), (some ⟨11462, (-44694), (-14020), (-6092)⟩)⟩ .empty)))
private theorem g2llllll_ok : g2llllll.pass checker2 = true := by decide +kernel
def g2lllllr : Staircase := (.node (.node (.node .empty ⟨(-672), (-87724), (some ⟨12853, (-50807), (-16404), (-818)⟩)⟩ .empty) ⟨(-664), (-87425), (some ⟨13444, (-50542), (-17672), 0⟩)⟩ (.node .empty ⟨(-656), (-87016), (some ⟨13816, (-48352), (-19084), 0⟩)⟩ .empty)) ⟨(-648), (-86497), (some ⟨14381, (-46228), (-20658), 0⟩)⟩ (.node (.node .empty ⟨(-640), (-85751), (some ⟨15171, (-48747), (-21975), 2356⟩)⟩ .empty) ⟨(-631), (-84949), (some ⟨15819, (-50743), (-23535), 4784⟩)⟩ .empty))
private theorem g2lllllr_ok : g2lllllr.pass checker2 = true := by decide +kernel
def g2lllll : Staircase := .node g2llllll ⟨(-682), (-88058), (some ⟨12152, (-47444), (-15285), (-3540)⟩)⟩ g2lllllr
private theorem g2lllll_point : checker2 ⟨(-682), (-88058), (some ⟨12152, (-47444), (-15285), (-3540)⟩)⟩ = true := by decide +kernel
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllll_point,g2llllll_ok⟩,g2lllllr_ok⟩
def g2llllrl : Staircase := (.node (.node (.node .empty ⟨(-614), (-83248), (some ⟨17659, (-57632), (-26876), 11200⟩)⟩ .empty) ⟨(-606), (-82338), (some ⟨18473, (-60364), (-28664), 14191⟩)⟩ (.node .empty ⟨(-597), (-81191), (some ⟨19603, (-64457), (-30869), 18215⟩)⟩ .empty)) ⟨(-588), (-79960), (some ⟨20744, (-68386), (-33294), 22376⟩)⟩ (.node (.node .empty ⟨(-580), (-78618), (some ⟨21858, (-72253), (-35660), 26452⟩)⟩ .empty) ⟨(-571), (-77203), (some ⟨23275, (-77234), (-38596), 31594⟩)⟩ (.node .empty ⟨(-562), (-75527), (some ⟨24703, (-82054), (-41831), 36953⟩)⟩ .empty)))
private theorem g2llllrl_ok : g2llllrl.pass checker2 = true := by decide +kernel
def g2llllrr : Staircase := (.node (.node (.node .empty ⟨(-540), (-70555), (some ⟨28900, (-95787), (-51383), 52469⟩)⟩ .empty) ⟨(-526), (-67005), (some ⟨31801, (-105156), (-58821), 64007⟩)⟩ (.node .empty ⟨(-512), (-61928), (some ⟨35380, (-116417), (-67772), 77789⟩)⟩ .empty)) ⟨(-498), (-55281), (some ⟨38971, (-127226), (-78273), 92902⟩)⟩ (.node (.node .empty ⟨(-486), (-49162), (some ⟨43000, (-139773), (-89160), 109150⟩)⟩ .empty) ⟨(-477), (-44251), (some ⟨45048, (-145924), (-97942), 120649⟩)⟩ .empty))
private theorem g2llllrr_ok : g2llllrr.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := .node g2llllrl ⟨(-552), (-73601), (some ⟨26609, (-88242), (-45905), 43681⟩)⟩ g2llllrr
private theorem g2llllr_point : checker2 ⟨(-552), (-73601), (some ⟨26609, (-88242), (-45905), 43681⟩)⟩ = true := by decide +kernel
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llllr_point,g2llllrl_ok⟩,g2llllrr_ok⟩
def g2llll : Staircase := .node g2lllll ⟨(-622), (-84013), (some ⟨16668, (-53782), (-25229), 7829⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-622), (-84013), (some ⟨16668, (-53782), (-25229), 7829⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrll : Staircase := (.node (.node (.node .empty ⟨(-462), (-34669), (some ⟨49270, (-158689), (-115345), 143579⟩)⟩ .empty) ⟨(-456), (-29881), (some ⟨50406, (-160889), (-122973), 151943⟩)⟩ (.node .empty ⟨(-451), (-25557), (some ⟨51633, (-164764), (-129953), 160638⟩)⟩ .empty)) ⟨(-446), (-21029), (some ⟨52089, (-165803), (-136948), 168061⟩)⟩ (.node (.node .empty ⟨(-441), (-16220), (some ⟨52119, (-165568), (-144161), 175154⟩)⟩ .empty) ⟨(-437), (-11984), (some ⟨52948, (-168254), (-150800), 182963⟩)⟩ (.node .empty ⟨(-433), (-7475), (some ⟨52395, (-166469), (-156922), 188308⟩)⟩ .empty)))
private theorem g2lllrll_ok : g2lllrll.pass checker2 = true := by decide +kernel
def g2lllrlr : Staircase := (.node (.node (.node .empty ⟨(-425), 2277, (some ⟨51554, (-163454), (-170402), 200289⟩)⟩ .empty) ⟨(-421), 7661, (some ⟨50163, (-160057), (-177106), 205637⟩)⟩ (.node .empty ⟨(-417), 13561, (some ⟨49083, (-157613), (-184440), 211966⟩)⟩ .empty)) ⟨(-413), 19807, (some ⟨46647, (-150857), (-191196), 215744⟩)⟩ (.node (.node .empty ⟨(-409), 26450, (some ⟨43751, (-143785), (-198067), 219672⟩)⟩ .empty) ⟨(-405), 33519, (some ⟨40814, (-136224), (-205314), 223585⟩)⟩ .empty))
private theorem g2lllrlr_ok : g2lllrlr.pass checker2 = true := by decide +kernel
def g2lllrl : Staircase := .node g2lllrll ⟨(-429), (-2767), (some ⟨52834, (-167465), (-164037), 195720⟩)⟩ g2lllrlr
private theorem g2lllrl_point : checker2 ⟨(-429), (-2767), (some ⟨52834, (-167465), (-164037), 195720⟩)⟩ = true := by decide +kernel
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrl_point,g2lllrll_ok⟩,g2lllrlr_ok⟩
def g2lllrrl : Staircase := (.node (.node (.node .empty ⟨(-399), 44911, (some ⟨34509, (-122162), (-215671), 228247⟩)⟩ .empty) ⟨(-396), 50970, (some ⟨29818, (-110275), (-219874), 227248⟩)⟩ (.node .empty ⟨(-393), 57312, (some ⟨25460, (-102099), (-224803), 229204⟩)⟩ .empty)) ⟨(-390), 63894, (some ⟨19917, (-89831), (-228841), 228171⟩)⟩ (.node (.node .empty ⟨(-387), 70736, (some ⟨12877, (-74438), (-231768), 224757⟩)⟩ .empty) ⟨(-384), 77892, (some ⟨5629, (-59817), (-234761), 221943⟩)⟩ .empty))
private theorem g2lllrrl_ok : g2lllrrl.pass checker2 = true := by decide +kernel
def g2lllrrr : Staircase := (.node (.node (.node .empty ⟨(-378), 93383, (some ⟨(-11088), (-26721), (-239088), 212958⟩)⟩ .empty) ⟨(-375), 101523, (some ⟨(-21707), (-7298), (-239309), 205652⟩)⟩ (.node .empty ⟨(-372), 109925, (some ⟨(-32527), 11656, (-239336), 198366⟩)⟩ .empty)) ⟨(-369), 118490, (some ⟨(-34571), 12697, (-248923), 207953⟩)⟩ (.node (.node .empty ⟨(-367), 124417, (some ⟨(-35950), 13391, (-255629), 214659⟩)⟩ .empty) ⟨(-365), 130529, (some ⟨(-37360), 14100, (-262585), 221615⟩)⟩ .empty))
private theorem g2lllrrr_ok : g2lllrrr.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := .node g2lllrrl ⟨(-381), 85468, (some ⟨(-1068), (-46739), (-238445), 220406⟩)⟩ g2lllrrr
private theorem g2lllrr_point : checker2 ⟨(-381), 85468, (some ⟨(-1068), (-46739), (-238445), 220406⟩)⟩ = true := by decide +kernel
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrr_point,g2lllrrl_ok⟩,g2lllrrr_ok⟩
def g2lllr : Staircase := .node g2lllrl ⟨(-402), 39097, (some ⟨38242, (-130770), (-210835), 226955⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-402), 39097, (some ⟨38242, (-130770), (-210835), 226955⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-469), (-39214), (some ⟨47079, (-151507), (-106712), 131744⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-469), (-39214), (some ⟨47079, (-151507), (-106712), 131744⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrlll : Staircase := (.node (.node (.node .empty ⟨(-361), 143521, (some ⟨(-40591), 15849, (-276991), 236021⟩)⟩ .empty) ⟨(-359), 150368, (some ⟨(-42471), 16952, (-284392), 243422⟩)⟩ (.node .empty ⟨(-357), 157426, (some ⟨(-43923), 17633, (-292560), 251590⟩)⟩ .empty)) ⟨(-355), 164727, (some ⟨(-45932), 18827, (-300498), 259528⟩)⟩ (.node (.node .empty ⟨(-354), 168562, (some ⟨(-46671), 19156, (-304884), 263914⟩)⟩ .empty) ⟨(-353), 172481, (some ⟨(-47685), 19753, (-309068), 268098⟩)⟩ (.node .empty ⟨(-352), 174963, (some ⟨(-71319), 30009, (-280515), 239545⟩)⟩ .empty)))
private theorem g2llrlll_ok : g2llrlll.pass checker2 = true := by decide +kernel
def g2llrllr : Staircase := (.node (.node (.node .empty ⟨(-350), 179627, (some ⟨(-240984), 100855, (-40970), 0⟩)⟩ .empty) ⟨(-349), 181274, (some ⟨(-242344), 100815, (-40970), 0⟩)⟩ (.node .empty ⟨(-348), 182924, (some ⟨(-243697), 100773, (-40970), 0⟩)⟩ .empty)) ⟨(-347), 184583, (some ⟨(-244749), 99983, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-346), 186238, (some ⟨(-246177), 100174, (-40970), 0⟩)⟩ .empty) ⟨(-345), 187897, (some ⟨(-247603), 100362, (-40970), 0⟩)⟩ .empty))
private theorem g2llrllr_ok : g2llrllr.pass checker2 = true := by decide +kernel
def g2llrll : Staircase := .node g2llrlll ⟨(-351), 177985, (some ⟨(-239600), 100840, (-40970), 0⟩)⟩ g2llrllr
private theorem g2llrll_point : checker2 ⟨(-351), 177985, (some ⟨(-239600), 100840, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrll_point,g2llrlll_ok⟩,g2llrllr_ok⟩
def g2llrlrl : Staircase := (.node (.node (.node .empty ⟨(-343), 191224, (some ⟨(-250361), 100531, (-40970), 0⟩)⟩ .empty) ⟨(-342), 192893, (some ⟨(-251672), 100476, (-40970), 0⟩)⟩ (.node .empty ⟨(-341), 194569, (some ⟨(-252632), 99680, (-40970), 0⟩)⟩ .empty)) ⟨(-340), 196242, (some ⟨(-254034), 99855, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-339), 198517, (some ⟨(-261408), 102375, (-30659), (-10311)⟩)⟩ .empty) ⟨(-338), 200153, (some ⟨(-263420), 103380, (-30083), (-10887)⟩)⟩ .empty))
private theorem g2llrlrl_ok : g2llrlrl.pass checker2 = true := by decide +kernel
def g2llrlrr : Staircase := (.node (.node (.node .empty ⟨(-336), 203429, (some ⟨(-266823), 104505, (-29361), (-11609)⟩)⟩ .empty) ⟨(-335), 205059, (some ⟨(-268846), 105509, (-28782), (-12188)⟩)⟩ (.node .empty ⟨(-334), 206688, (some ⟨(-270638), 106213, (-28393), (-12577)⟩)⟩ .empty)) ⟨(-333), 208319, (some ⟨(-272441), 106888, (-27957), (-13013)⟩)⟩ (.node (.node .empty ⟨(-332), 209947, (some ⟨(-274137), 107462, (-27649), (-13321)⟩)⟩ .empty) ⟨(-331), 211577, (some ⟨(-276126), 108366, (-27066), (-13904)⟩)⟩ .empty))
private theorem g2llrlrr_ok : g2llrlrr.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := .node g2llrlrl ⟨(-337), 201784, (some ⟨(-265197), 104077, (-29701), (-11269)⟩)⟩ g2llrlrr
private theorem g2llrlr_point : checker2 ⟨(-337), 201784, (some ⟨(-265197), 104077, (-29701), (-11269)⟩)⟩ = true := by decide +kernel
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrlr_point,g2llrlrl_ok⟩,g2llrlrr_ok⟩
def g2llrl : Staircase := .node g2llrll ⟨(-344), 189560, (some ⟨(-248963), 100397, (-40970), 0⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-344), 189560, (some ⟨(-248963), 100397, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrll : Staircase := (.node (.node (.node .empty ⟨(-329), 214832, (some ⟨(-279544), 109448, (-26358), (-14612)⟩)⟩ .empty) ⟨(-328), 216119, (some ⟨(-288312), 113149, (-14233), (-26737)⟩)⟩ (.node .empty ⟨(-327), 217192, (some ⟨(-297984), 116927, (-107), (-40863)⟩)⟩ .empty)) ⟨(-326), 218635, (some ⟨(-299243), 117096, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-325), 220077, (some ⟨(-300369), 117096, 0, (-40970)⟩)⟩ .empty) ⟨(-324), 221518, (some ⟨(-301422), 116952, 0, (-40970)⟩)⟩ (.node .empty ⟨(-323), 222969, (some ⟨(-302546), 116952, 0, (-40970)⟩)⟩ .empty)))
private theorem g2llrrll_ok : g2llrrll.pass checker2 = true := by decide +kernel
def g2llrrlr : Staircase := (.node (.node (.node .empty ⟨(-321), 226340, (some ⟨(-298822), 63585, 0, (-14353)⟩)⟩ .empty) ⟨(-320), 227692, (some ⟨(-299721), 62116, 0, (-13587)⟩)⟩ (.node .empty ⟨(-319), 229038, (some ⟨(-300598), 61799, 0, (-13572)⟩)⟩ .empty)) ⟨(-318), 230381, (some ⟨(-301822), 57857, 0, (-10851)⟩)⟩ (.node (.node .empty ⟨(-317), 231716, (some ⟨(-302832), 55549, 0, (-9422)⟩)⟩ .empty) ⟨(-316), 233049, (some ⟨(-303697), 54835, 0, (-9173)⟩)⟩ .empty))
private theorem g2llrrlr_ok : g2llrrlr.pass checker2 = true := by decide +kernel
def g2llrrl : Staircase := .node g2llrrll ⟨(-322), 224705, (some ⟨(-300381), 88865, 0, (-27169)⟩)⟩ g2llrrlr
private theorem g2llrrl_point : checker2 ⟨(-322), 224705, (some ⟨(-300381), 88865, 0, (-27169)⟩)⟩ = true := by decide +kernel
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrl_point,g2llrrll_ok⟩,g2llrrlr_ok⟩
def g2llrrrl : Staircase := (.node (.node (.node .empty ⟨(-314), 235425, (some ⟨(-303458), 35950, 0, 0⟩)⟩ .empty) ⟨(-313), 236687, (some ⟨(-303886), 34900, 0, 0⟩)⟩ (.node .empty ⟨(-312), 237971, (some ⟨(-304638), 34469, 0, 0⟩)⟩ .empty)) ⟨(-311), 239248, (some ⟨(-305272), 33841, 0, 0⟩)⟩ (.node (.node .empty ⟨(-310), 240491, (some ⟨(-305436), 32423, 0, 0⟩)⟩ .empty) ⟨(-309), 241690, (some ⟨(-304927), 29928, 0, 0⟩)⟩ .empty))
private theorem g2llrrrl_ok : g2llrrrl.pass checker2 = true := by decide +kernel
def g2llrrrr : Staircase := (.node (.node (.node .empty ⟨(-307), 244274, (some ⟨(-306216), 28917, 0, 0⟩)⟩ .empty) ⟨(-306), 245347, (some ⟨(-309422), (-6644), 17723, 0⟩)⟩ (.node .empty ⟨(-305), 246392, (some ⟨(-311311), (-11648), 20794, 0⟩)⟩ .empty)) ⟨(-304), 247412, (some ⟨(-312380), (-12629), 21467, 0⟩)⟩ (.node (.node .empty ⟨(-303), 248350, (some ⟨(-314150), (-25395), 27982, 0⟩)⟩ .empty) ⟨(-302), 249161, (some ⟨(-315204), (-45168), 37206, 0⟩)⟩ .empty))
private theorem g2llrrrr_ok : g2llrrrr.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := .node g2llrrrl ⟨(-308), 242980, (some ⟨(-305615), 29487, 0, 0⟩)⟩ g2llrrrr
private theorem g2llrrr_point : checker2 ⟨(-308), 242980, (some ⟨(-305615), 29487, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrr_point,g2llrrrl_ok⟩,g2llrrrr_ok⟩
def g2llrr : Staircase := .node g2llrrl ⟨(-315), 234371, (some ⟨(-304587), 52921, 0, (-8135)⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-315), 234371, (some ⟨(-304587), 52921, 0, (-8135)⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-330), 213203, (some ⟨(-278026), 109112, (-26518), (-14452)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-330), 213203, (some ⟨(-278026), 109112, (-26518), (-14452)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-363), 136891, (some ⟨(-39244), 15229, (-269377), 228407⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-363), 136891, (some ⟨(-39244), 15229, (-269377), 228407⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrllll : Staircase := (.node (.node (.node .empty ⟨(-300), 250752, (some ⟨(-314243), (-47932), 36976, 1⟩)⟩ .empty) ⟨(-299), 251525, (some ⟨(-312182), (-65113), 39860, 4317⟩)⟩ (.node .empty ⟨(-298), 252254, (some ⟨(-312469), (-65372), 39828, 4306⟩)⟩ .empty)) ⟨(-297), 252978, (some ⟨(-313057), (-65751), 39941, 4451⟩)⟩ (.node (.node .empty ⟨(-296), 253704, (some ⟨(-313250), (-65976), 39865, 4393⟩)⟩ .empty) ⟨(-295), 254428, (some ⟨(-313744), (-66322), 39934, 4491⟩)⟩ (.node .empty ⟨(-294), 255065, (some ⟨(-307312), (-100196), 40524, 18494⟩)⟩ .empty)))
private theorem g2lrllll_ok : g2lrllll.pass checker2 = true := by decide +kernel
def g2lrlllr : Staircase := (.node (.node (.node .empty ⟨(-290), 256776, (some ⟨(-289245), (-201815), 42123, 61993⟩)⟩ .empty) ⟨(-287), 257656, (some ⟨(-284136), (-230724), 42159, 74778⟩)⟩ (.node .empty ⟨(-284), 258354, (some ⟨(-280671), (-250466), 41990, 83778⟩)⟩ .empty)) ⟨(-280), 258986, (some ⟨(-278115), (-262789), 41395, 89570⟩)⟩ (.node (.node .empty ⟨(-276), 259610, (some ⟨(-276589), (-271577), 40604, 94402⟩)⟩ .empty) ⟨(-271), 260386, (some ⟨(-273535), (-285092), 38856, 102079⟩)⟩ .empty))
private theorem g2lrlllr_ok : g2lrlllr.pass checker2 = true := by decide +kernel
def g2lrlll : Staircase := .node g2lrllll ⟨(-292), 256043, (some ⟨(-296275), (-164275), 41866, 45853⟩)⟩ g2lrlllr
private theorem g2lrlll_point : checker2 ⟨(-292), 256043, (some ⟨(-296275), (-164275), 41866, 45853⟩)⟩ = true := by decide +kernel
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlll_point,g2lrllll_ok⟩,g2lrlllr_ok⟩
def g2lrllrl : Staircase := (.node (.node (.node .empty ⟨(-258), 262065, (some ⟨(-268953), (-299071), 35412, 110544⟩)⟩ .empty) ⟨(-251), 262945, (some ⟨(-266468), (-306804), 33390, 115469⟩)⟩ (.node .empty ⟨(-245), 263689, (some ⟨(-262766), (-315294), 30421, 121146⟩)⟩ .empty)) ⟨(-239), 264422, (some ⟨(-259944), (-323918), 27855, 127149⟩)⟩ (.node (.node .empty ⟨(-233), 265165, (some ⟨(-256632), (-332178), 24904, 133029⟩)⟩ .empty) ⟨(-227), 265896, (some ⟨(-254377), (-340490), 22568, 139039⟩)⟩ (.node .empty ⟨(-221), 266653, (some ⟨(-251634), (-348914), 19807, 145261⟩)⟩ .empty)))
private theorem g2lrllrl_ok : g2lrllrl.pass checker2 = true := by decide +kernel
def g2lrllrr : Staircase := (.node (.node (.node .empty ⟨(-206), 268826, (some ⟨(-242385), (-369892), 10811, 161467⟩)⟩ .empty) ⟨(-199), 269956, (some ⟨(-237935), (-383083), 5560, 172379⟩)⟩ (.node .empty ⟨(-194), 270846, (some ⟨(-234106), (-391849), 1276, 179884⟩)⟩ .empty)) ⟨(-190), 271635, (some ⟨(-234363), (-401155), 0, 187270⟩)⟩ (.node (.node .empty ⟨(-186), 272641, (some ⟨(-236152), (-409654), 0, 193703⟩)⟩ .empty) ⟨(-183), 273564, (some ⟨(-237007), (-414026), 0, 196800⟩)⟩ .empty))
private theorem g2lrllrr_ok : g2lrllrr.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := .node g2lrllrl ⟨(-214), 267586, (some ⟨(-247342), (-357130), 15989, 151368⟩)⟩ g2lrllrr
private theorem g2lrllr_point : checker2 ⟨(-214), 267586, (some ⟨(-247342), (-357130), 15989, 151368⟩)⟩ = true := by decide +kernel
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrllr_point,g2lrllrl_ok⟩,g2lrllrr_ok⟩
def g2lrll : Staircase := .node g2lrlll ⟨(-265), 261178, (some ⟨(-270663), (-291178), 36922, 105534⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-265), 261178, (some ⟨(-270663), (-291178), 36922, 105534⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrll : Staircase := (.node (.node (.node .empty ⟨(-177), 275555, (some ⟨(-236521), (-421625), (-1462), 202249⟩)⟩ .empty) ⟨(-174), 276642, (some ⟨(-234820), (-426651), (-3533), 206303⟩)⟩ (.node .empty ⟨(-171), 277750, (some ⟨(-232998), (-431973), (-5757), 210631⟩)⟩ .empty)) ⟨(-168), 278865, (some ⟨(-230543), (-434262), (-7940), 212362⟩)⟩ (.node (.node .empty ⟨(-165), 280146, (some ⟨(-229087), (-440442), (-10000), 217284⟩)⟩ .empty) ⟨(-162), 281336, (some ⟨(-227477), (-445335), (-11933), 221038⟩)⟩ (.node .empty ⟨(-159), 282701, (some ⟨(-224763), (-449392), (-14620), 224321⟩)⟩ .empty)))
private theorem g2lrlrll_ok : g2lrlrll.pass checker2 = true := by decide +kernel
def g2lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-153), 285460, (some ⟨(-220823), (-460980), (-19332), 233405⟩)⟩ .empty) ⟨(-150), 286871, (some ⟨(-218328), (-465717), (-21886), 237046⟩)⟩ (.node .empty ⟨(-147), 288526, (some ⟨(-215630), (-471944), (-24890), 242064⟩)⟩ .empty)) ⟨(-144), 290118, (some ⟨(-212900), (-476538), (-27567), 245536⟩)⟩ (.node (.node .empty ⟨(-141), 291562, (some ⟨(-210996), (-483616), (-29970), 250877⟩)⟩ .empty) ⟨(-138), 293339, (some ⟨(-208294), (-491680), (-33265), 257373⟩)⟩ .empty))
private theorem g2lrlrlr_ok : g2lrlrlr.pass checker2 = true := by decide +kernel
def g2lrlrl : Staircase := .node g2lrlrll ⟨(-156), 283955, (some ⟨(-222979), (-454646), (-16735), 228359⟩)⟩ g2lrlrlr
private theorem g2lrlrl_point : checker2 ⟨(-156), 283955, (some ⟨(-222979), (-454646), (-16735), 228359⟩)⟩ = true := by decide +kernel
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrl_point,g2lrlrll_ok⟩,g2lrlrlr_ok⟩
def g2lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-132), 296868, (some ⟨(-202861), (-503880), (-38984), 266562⟩)⟩ .empty) ⟨(-129), 298757, (some ⟨(-199847), (-509230), (-41923), 270507⟩)⟩ (.node .empty ⟨(-126), 300581, (some ⟨(-195754), (-516266), (-46181), 276420⟩)⟩ .empty)) ⟨(-123), 302423, (some ⟨(-193144), (-524642), (-49268), 282740⟩)⟩ (.node (.node .empty ⟨(-120), 304461, (some ⟨(-189725), (-530752), (-52594), 287278⟩)⟩ .empty) ⟨(-117), 306662, (some ⟨(-185251), (-538331), (-57198), 293606⟩)⟩ .empty))
private theorem g2lrlrrl_ok : g2lrlrrl.pass checker2 = true := by decide +kernel
def g2lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-111), 311347, (some ⟨(-178328), (-554633), (-64546), 305965⟩)⟩ .empty) ⟨(-108), 313827, (some ⟨(-174310), (-561224), (-68425), 310995⟩)⟩ (.node .empty ⟨(-105), 316353, (some ⟨(-171353), (-572726), (-72157), 319625⟩)⟩ .empty)) ⟨(-102), 318781, (some ⟨(-167176), (-579607), (-76196), 324873⟩)⟩ (.node (.node .empty ⟨(-100), 320416, (some ⟨(-163115), (-584405), (-80244), 329352⟩)⟩ .empty) ⟨(-98), 322223, (some ⟨(-160844), (-591992), (-82955), 335069⟩)⟩ .empty))
private theorem g2lrlrrr_ok : g2lrlrrr.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := .node g2lrlrrl ⟨(-114), 309029, (some ⟨(-182133), (-547773), (-60804), 300775⟩)⟩ g2lrlrrr
private theorem g2lrlrr_point : checker2 ⟨(-114), 309029, (some ⟨(-182133), (-547773), (-60804), 300775⟩)⟩ = true := by decide +kernel
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrr_point,g2lrlrrl_ok⟩,g2lrlrrr_ok⟩
def g2lrlr : Staircase := .node g2lrlrl ⟨(-135), 295041, (some ⟨(-205106), (-496548), (-36325), 261085⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-135), 295041, (some ⟨(-205106), (-496548), (-36325), 261085⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-180), 274542, (some ⟨(-237767), (-418120), 0, 199604⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-180), 274542, (some ⟨(-237767), (-418120), 0, 199604⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrlll : Staircase := (.node (.node (.node .empty ⟨(-94), 325753, (some ⟨(-155275), (-603609), (-88718), 343990⟩)⟩ .empty) ⟨(-92), 327635, (some ⟨(-151477), (-605001), (-91827), 345337⟩)⟩ (.node .empty ⟨(-90), 329506, (some ⟨(-147925), (-608798), (-95025), 348416⟩)⟩ .empty)) ⟨(-88), 331497, (some ⟨(-144420), (-612641), (-98162), 351479⟩)⟩ (.node (.node .empty ⟨(-86), 333531, (some ⟨(-140027), (-619707), (-102834), 357852⟩)⟩ .empty) ⟨(-84), 335579, (some ⟨(-136472), (-623969), (-106091), 361285⟩)⟩ (.node .empty ⟨(-82), 337649, (some ⟨(-132868), (-628702), (-109449), 365091⟩)⟩ .empty)))
private theorem g2lrrlll_ok : g2lrrlll.pass checker2 = true := by decide +kernel
def g2lrrllr : Staircase := (.node (.node (.node .empty ⟨(-78), 341965, (some ⟨(-126277), (-643231), (-116275), 376211⟩)⟩ .empty) ⟨(-76), 344302, (some ⟨(-122557), (-648531), (-119824), 380499⟩)⟩ (.node .empty ⟨(-74), 346681, (some ⟨(-118792), (-653560), (-123373), 384597⟩)⟩ .empty)) ⟨(-72), 349099, (some ⟨(-115138), (-658696), (-126799), 388667⟩)⟩ (.node (.node .empty ⟨(-70), 351554, (some ⟨(-111370), (-664163), (-130390), 393062⟩)⟩ .empty) ⟨(-68), 354034, (some ⟨(-107206), (-664978), (-133732), 394215⟩)⟩ .empty))
private theorem g2lrrllr_ok : g2lrrllr.pass checker2 = true := by decide +kernel
def g2lrrll : Staircase := .node g2lrrlll ⟨(-80), 339749, (some ⟨(-129196), (-633024), (-112809), 368611⟩)⟩ g2lrrllr
private theorem g2lrrll_point : checker2 ⟨(-80), 339749, (some ⟨(-129196), (-633024), (-112809), 368611⟩)⟩ = true := by decide +kernel
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrll_point,g2lrrlll_ok⟩,g2lrrllr_ok⟩
def g2lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-64), 359160, (some ⟨(-96854), (-660669), (-141947), 393965⟩)⟩ .empty) ⟨(-62), 361671, (some ⟨(-92788), (-663346), (-145393), 396454⟩)⟩ (.node .empty ⟨(-60), 364249, (some ⟨(-88592), (-669587), (-149442), 401618⟩)⟩ .empty)) ⟨(-58), 367007, (some ⟨(-84531), (-675377), (-153263), 406322⟩)⟩ (.node (.node .empty ⟨(-56), 369805, (some ⟨(-80512), (-681341), (-157042), 411090⟩)⟩ .empty) ⟨(-54), 372673, (some ⟨(-76219), (-682174), (-160563), 412555⟩)⟩ .empty))
private theorem g2lrrlrl_ok : g2lrrlrl.pass checker2 = true := by decide +kernel
def g2lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-51), 377095, (some ⟨(-70177), (-693898), (-166537), 421600⟩)⟩ .empty) ⟨(-50), 378586, (some ⟨(-68046), (-694281), (-168282), 422315⟩)⟩ (.node .empty ⟨(-49), 380090, (some ⟨(-65873), (-694698), (-170088), 423108⟩)⟩ .empty)) ⟨(-48), 381604, (some ⟨(-63878), (-700454), (-172235), 427324⟩)⟩ (.node (.node .empty ⟨(-47), 383135, (some ⟨(-61711), (-700856), (-174035), 428108⟩)⟩ .empty) ⟨(-46), 384679, (some ⟨(-59712), (-701116), (-175617), 428645⟩)⟩ .empty))
private theorem g2lrrlrr_ok : g2lrrlrr.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := .node g2lrrlrl ⟨(-52), 375618, (some ⟨(-72094), (-688610), (-164519), 417745⟩)⟩ g2lrrlrr
private theorem g2lrrlr_point : checker2 ⟨(-52), 375618, (some ⟨(-72094), (-688610), (-164519), 417745⟩)⟩ = true := by decide +kernel
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrlr_point,g2lrrlrl_ok⟩,g2lrrlrr_ok⟩
def g2lrrl : Staircase := .node g2lrrll ⟨(-66), 356563, (some ⟨(-101362), (-663713), (-138730), 395281⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-66), 356563, (some ⟨(-101362), (-663713), (-138730), 395281⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrll : Staircase := (.node (.node (.node .empty ⟨(-44), 387924, (some ⟨(-55588), (-707270), (-179506), 433591⟩)⟩ .empty) ⟨(-43), 389509, (some ⟨(-53341), (-707726), (-181423), 434522⟩)⟩ (.node .empty ⟨(-42), 391106, (some ⟨(-51369), (-707954), (-182982), 435044⟩)⟩ .empty)) ⟨(-41), 392717, (some ⟨(-49354), (-708217), (-184604), 435646⟩)⟩ (.node (.node .empty ⟨(-40), 394424, (some ⟨(-47185), (-713801), (-186905), 439839⟩)⟩ .empty) ⟨(-39), 396061, (some ⟨(-45020), (-714178), (-188728), 440673⟩)⟩ (.node .empty ⟨(-38), 397711, (some ⟨(-43230), (-714248), (-190058), 440943⟩)⟩ .empty)))
private theorem g2lrrrll_ok : g2lrrrll.pass checker2 = true := by decide +kernel
def g2lrrrlr : Staircase := (.node (.node (.node .empty ⟨(-36), 401051, (some ⟨(-39158), (-714791), (-193387), 442277⟩)⟩ .empty) ⟨(-35), 402810, (some ⟨(-36912), (-721397), (-195841), 447141⟩)⟩ (.node .empty ⟨(-34), 404515, (some ⟨(-34935), (-721612), (-197430), 447721⟩)⟩ .empty)) ⟨(-33), 406228, (some ⟨(-31037), (-723363), (-201584), 451260⟩)⟩ (.node (.node .empty ⟨(-32), 407961, (some ⟨(-29017), (-723607), (-203242), 451929⟩)⟩ .empty) ⟨(-31), 409700, (some ⟨(-27110), (-723760), (-204752), 452436⟩)⟩ .empty))
private theorem g2lrrrlr_ok : g2lrrrlr.pass checker2 = true := by decide +kernel
def g2lrrrl : Staircase := .node g2lrrrll ⟨(-37), 399376, (some ⟨(-41084), (-714609), (-191866), 441772⟩)⟩ g2lrrrlr
private theorem g2lrrrl_point : checker2 ⟨(-37), 399376, (some ⟨(-41084), (-714609), (-191866), 441772⟩)⟩ = true := by decide +kernel
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrl_point,g2lrrrll_ok⟩,g2lrrrlr_ok⟩
def g2lrrrrl : Staircase := (.node (.node (.node .empty ⟨(-29), 413223, (some ⟨(-23273), (-724087), (-207821), 453524⟩)⟩ .empty) ⟨(-28), 415006, (some ⟨(-21343), (-724260), (-209379), 454104⟩)⟩ (.node .empty ⟨(-27), 416794, (some ⟨(-19370), (-724467), (-210998), 454762⟩)⟩ .empty)) ⟨(-26), 418602, (some ⟨(-17665), (-724466), (-212264), 455021⟩)⟩ (.node (.node .empty ⟨(-25), 420420, (some ⟨(-15709), (-724660), (-213870), 455675⟩)⟩ .empty) ⟨(-24), 422246, (some ⟨(-13917), (-724728), (-215260), 456090⟩)⟩ .empty))
private theorem g2lrrrrl_ok : g2lrrrrl.pass checker2 = true := by decide +kernel
def g2lrrrrr : Staircase := (.node (.node (.node .empty ⟨(-22), 425942, (some ⟨(-10307), (-724889), (-218090), 456995⟩)⟩ .empty) ⟨(-21), 427808, (some ⟨(-8488), (-724981), (-219531), 457486⟩)⟩ (.node .empty ⟨(-20), 429617, (some ⟨(-7402), (-718460), (-219672), 453429⟩)⟩ .empty)) ⟨(-19), 431504, (some ⟨(-5513), (-718616), (-221226), 454075⟩)⟩ (.node (.node .empty ⟨(-18), 433405, (some ⟨(-3787), (-718649), (-222566), 454483⟩)⟩ .empty) ⟨(-17), 435308, (some ⟨(-2424), (-718411), (-223417), 454346⟩)⟩ .empty))
private theorem g2lrrrrr_ok : g2lrrrrr.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := .node g2lrrrrl ⟨(-23), 424086, (some ⟨(-12082), (-724831), (-216713), 456583⟩)⟩ g2lrrrrr
private theorem g2lrrrr_point : checker2 ⟨(-23), 424086, (some ⟨(-12082), (-724831), (-216713), 456583⟩)⟩ = true := by decide +kernel
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrr_point,g2lrrrrl_ok⟩,g2lrrrrr_ok⟩
def g2lrrr : Staircase := .node g2lrrrl ⟨(-30), 411454, (some ⟨(-25161), (-723947), (-206325), 453021⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-30), 411454, (some ⟨(-25161), (-723947), (-206325), 453021⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-45), 386237, (some ⟨(-57462), (-701585), (-177538), 429583⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-45), 386237, (some ⟨(-57462), (-701585), (-177538), 429583⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-96), 324017, (some ⟨(-157679), (-595860), (-85876), 338129⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-96), 324017, (some ⟨(-157679), (-595860), (-85876), 338129⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-301), 249959, (some ⟨(-314734), (-46552), 37091, 1⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-301), 249959, (some ⟨(-314734), (-46552), 37091, 1⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlllll : Staircase := (.node (.node (.node .empty ⟨(-15), 439073, (some ⟨282, (-712921), (-224895), 451334⟩)⟩ .empty) ⟨(-14), 441010, (some ⟨2124, (-713055), (-226412), 451980⟩)⟩ (.node .empty ⟨(-13), 442845, (some ⟨3174, (-707302), (-226667), 448578⟩)⟩ .empty)) ⟨(-12), 444803, (some ⟨4478, (-707051), (-227475), 448448⟩)⟩ (.node (.node .empty ⟨(-11), 446767, (some ⟨6033, (-706987), (-228622), 448707⟩)⟩ .empty) ⟨(-10), 448730, (some ⟨6909, (-701216), (-228696), 445206⟩)⟩ (.node .empty ⟨(-9), 450708, (some ⟨8287, (-701035), (-229619), 445237⟩)⟩ .empty)))
private theorem g2rlllll_ok : g2rlllll.pass checker2 = true := by decide +kernel
def g2rllllr : Staircase := (.node (.node (.node .empty ⟨(-7), 454689, (some ⟨10465, (-695506), (-230575), 442008⟩)⟩ .empty) ⟨(-6), 456658, (some ⟨10944, (-689275), (-230178), 437969⟩)⟩ (.node .empty ⟨(-5), 458677, (some ⟨11447, (-683517), (-229845), 434245⟩)⟩ .empty)) ⟨(-4), 460684, (some ⟨12820, (-683370), (-230793), 434368⟩)⟩ (.node (.node .empty ⟨(-3), 462705, (some ⟨13355, (-677910), (-230543), 430902⟩)⟩ .empty) ⟨(-2), 464691, (some ⟨13764, (-672080), (-230137), 427152⟩)⟩ .empty))
private theorem g2rllllr_ok : g2rllllr.pass checker2 = true := by decide +kernel
def g2rllll : Staircase := .node g2rlllll ⟨(-8), 452693, (some ⟨9210, (-695762), (-229805), 442126⟩)⟩ g2rllllr
private theorem g2rllll_point : checker2 ⟨(-8), 452693, (some ⟨9210, (-695762), (-229805), 442126⟩)⟩ = true := by decide +kernel
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllll_point,g2rlllll_ok⟩,g2rllllr_ok⟩
def g2rlllrl : Staircase := (.node (.node (.node .empty ⟨0, 468747, (some ⟨14498, (-661148), (-229280), 420038⟩)⟩ .empty) ⟨1, 470755, (some ⟨14590, (-655343), (-228508), 416059⟩)⟩ (.node .empty ⟨2, 472789, (some ⟨14830, (-650427), (-227955), 412713⟩)⟩ .empty)) ⟨3, 474854, (some ⟨14800, (-643287), (-227055), 408053⟩)⟩ (.node (.node .empty ⟨4, 476945, (some ⟨14986, (-638670), (-226464), 404859⟩)⟩ .empty) ⟨5, 479025, (some ⟨15067, (-633523), (-225748), 401331⟩)⟩ (.node .empty ⟨6, 481081, (some ⟨15097, (-628758), (-224973), 397946⟩)⟩ .empty)))
private theorem g2rlllrl_ok : g2rlllrl.pass checker2 = true := by decide +kernel
def g2rlllrr : Staircase := (.node (.node (.node .empty ⟨8, 485216, (some ⟨13980, (-612264), (-221953), 386801⟩)⟩ .empty) ⟨9, 487298, (some ⟨12767, (-602221), (-219616), 379751⟩)⟩ (.node .empty ⟨10, 489318, (some ⟨15284, (-598971), (-222331), 380235⟩)⟩ .empty)) ⟨11, 491301, (some ⟨14126, (-589146), (-220127), 373472⟩)⟩ (.node (.node .empty ⟨12, 493422, (some ⟨13091, (-579796), (-218117), 367132⟩)⟩ .empty) ⟨13, 495440, (some ⟨11540, (-569345), (-215457), 359775⟩)⟩ .empty))
private theorem g2rlllrr_ok : g2rlllrr.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := .node g2rlllrl ⟨7, 483103, (some ⟨14122, (-617970), (-222909), 390718⟩)⟩ g2rlllrr
private theorem g2rlllr_point : checker2 ⟨7, 483103, (some ⟨14122, (-617970), (-222909), 390718⟩)⟩ = true := by decide +kernel
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlllr_point,g2rlllrl_ok⟩,g2rlllrr_ok⟩
def g2rlll : Staircase := .node g2rllll ⟨(-1), 466726, (some ⟨13927, (-666343), (-229421), 423203⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-1), 466726, (some ⟨13927, (-666343), (-229421), 423203⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrll : Staircase := (.node (.node (.node .empty ⟨15, 499192, (some ⟨9048, (-551954), (-210971), 347441⟩)⟩ .empty) ⟨16, 501136, (some ⟨7526, (-542820), (-208400), 340845⟩)⟩ (.node .empty ⟨17, 503265, (some ⟨5920, (-533269), (-205761), 334050⟩)⟩ .empty)) ⟨18, 505210, (some ⟨5659, (-531125), (-204693), 331801⟩)⟩ (.node (.node .empty ⟨19, 507151, (some ⟨5768, (-529316), (-204126), 330148⟩)⟩ .empty) ⟨20, 509077, (some ⟨4708, (-526544), (-201938), 326638⟩)⟩ (.node .empty ⟨21, 510998, (some ⟨4798, (-524761), (-201317), 324956⟩)⟩ .empty)))
private theorem g2rllrll_ok : g2rllrll.pass checker2 = true := by decide +kernel
def g2rllrlr : Staircase := (.node (.node (.node .empty ⟨23, 514805, (some ⟨3891, (-520347), (-198541), 319868⟩)⟩ .empty) ⟨24, 516693, (some ⟨3308, (-518066), (-196955), 317121⟩)⟩ (.node .empty ⟨25, 518570, (some ⟨2848, (-515908), (-195520), 314565⟩)⟩ .empty)) ⟨26, 520434, (some ⟨2253, (-513661), (-193884), 311794⟩)⟩ (.node (.node .empty ⟨27, 522284, (some ⟨1578, (-511370), (-192118), 308891⟩)⟩ .empty) ⟨28, 524123, (some ⟨1281, (-509407), (-190855), 306580⟩)⟩ .empty))
private theorem g2rllrlr_ok : g2rllrlr.pass checker2 = true := by decide +kernel
def g2rllrl : Staircase := .node g2rllrll ⟨22, 512906, (some ⟨4130, (-522364), (-199641), 322072⟩)⟩ g2rllrlr
private theorem g2rllrl_point : checker2 ⟨22, 512906, (some ⟨4130, (-522364), (-199641), 322072⟩)⟩ = true := by decide +kernel
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrl_point,g2rllrll_ok⟩,g2rllrlr_ok⟩
def g2rllrrl : Staircase := (.node (.node (.node .empty ⟨30, 527752, (some ⟨(-311), (-504737), (-186890), 300360⟩)⟩ .empty) ⟨31, 529544, (some ⟨(-1097), (-502444), (-184890), 297257⟩)⟩ (.node .empty ⟨32, 531318, (some ⟨(-2210), (-499911), (-182414), 293627⟩)⟩ .empty)) ⟨33, 533074, (some ⟨(-2885), (-497748), (-180515), 290671⟩)⟩ (.node (.node .empty ⟨34, 534813, (some ⟨(-3686), (-495506), (-178419), 287507⟩)⟩ .empty) ⟨35, 536476, (some ⟨(-6160), (-484408), (-174536), 279207⟩)⟩ .empty))
private theorem g2rllrrl_ok : g2rllrrl.pass checker2 = true := by decide +kernel
def g2rllrrr : Staircase := (.node (.node (.node .empty ⟨37, 539719, (some ⟨(-13492), (-459135), (-163662), 258699⟩)⟩ .empty) ⟨38, 541356, (some ⟨(-14090), (-455706), (-161940), 255469⟩)⟩ (.node .empty ⟨39, 542901, (some ⟨(-17754), (-447365), (-156180), 246657⟩)⟩ .empty)) ⟨40, 544597, (some ⟨(-20878), (-434377), (-151604), 237181⟩)⟩ (.node (.node .empty ⟨41, 545993, (some ⟨(-25151), (-419508), (-145585), 225725⟩)⟩ .empty) ⟨42, 547462, (some ⟨(-28562), (-406711), (-140673), 216126⟩)⟩ .empty))
private theorem g2rllrrr_ok : g2rllrrr.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := .node g2rllrrl ⟨36, 538110, (some ⟨(-10021), (-472710), (-168733), 268963⟩)⟩ g2rllrrr
private theorem g2rllrr_point : checker2 ⟨36, 538110, (some ⟨(-10021), (-472710), (-168733), 268963⟩)⟩ = true := by decide +kernel
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrr_point,g2rllrrl_ok⟩,g2rllrrr_ok⟩
def g2rllr : Staircase := .node g2rllrl ⟨29, 525944, (some ⟨37, (-506700), (-188267), 302770⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨29, 525944, (some ⟨37, (-506700), (-188267), 302770⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨14, 497355, (some ⟨10327, (-560488), (-213251), 353554⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨14, 497355, (some ⟨10327, (-560488), (-213251), 353554⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrlll : Staircase := (.node (.node (.node .empty ⟨44, 550380, (some ⟨(-34619), (-390017), (-131142), 200608⟩)⟩ .empty) ⟨45, 551780, (some ⟨(-35858), (-387810), (-128335), 196934⟩)⟩ (.node .empty ⟨46, 553191, (some ⟨(-37580), (-379412), (-125456), 190941⟩)⟩ .empty)) ⟨47, 554514, (some ⟨(-43506), (-364477), (-117168), 177614⟩)⟩ (.node (.node .empty ⟨48, 555916, (some ⟨(-47785), (-353096), (-110914), 167496⟩)⟩ .empty) ⟨49, 557205, (some ⟨(-49009), (-350685), (-108096), 163777⟩)⟩ (.node .empty ⟨50, 558595, (some ⟨(-52699), (-336616), (-103033), 153874⟩)⟩ .empty)))
private theorem g2rlrlll_ok : g2rlrlll.pass checker2 = true := by decide +kernel
def g2rlrllr : Staircase := (.node (.node (.node .empty ⟨52, 561087, (some ⟨(-57368), (-325210), (-94924), 141891⟩)⟩ .empty) ⟨53, 562264, (some ⟨(-55789), (-325327), (-95886), 142600⟩)⟩ (.node .empty ⟨54, 563445, (some ⟨(-54522), (-325214), (-96425), 142838⟩)⟩ .empty)) ⟨55, 564626, (some ⟨(-53310), (-325062), (-96892), 142997⟩)⟩ (.node (.node .empty ⟨56, 565808, (some ⟨(-52053), (-324946), (-97426), 143234⟩)⟩ .empty) ⟨57, 566991, (some ⟨(-50802), (-324827), (-97957), 143468⟩)⟩ .empty))
private theorem g2rlrllr_ok : g2rlrllr.pass checker2 = true := by decide +kernel
def g2rlrll : Staircase := .node g2rlrlll ⟨51, 559894, (some ⟨(-56506), (-326915), (-97315), 144939⟩)⟩ g2rlrllr
private theorem g2rlrll_point : checker2 ⟨51, 559894, (some ⟨(-56506), (-326915), (-97315), 144939⟩)⟩ = true := by decide +kernel
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrll_point,g2rlrlll_ok⟩,g2rlrllr_ok⟩
def g2rlrlrl : Staircase := (.node (.node (.node .empty ⟨59, 569231, (some ⟨(-67286), (-310878), (-72555), 114535⟩)⟩ .empty) ⟨60, 570011, (some ⟨(-69659), (-298285), (-69125), 106850⟩)⟩ (.node .empty ⟨62, 571823, (some ⟨(-75902), (-269116), (-60926), 89118⟩)⟩ .empty)) ⟨64, 573597, (some ⟨(-82677), (-239781), (-52440), 71396⟩)⟩ (.node (.node .empty ⟨66, 575285, (some ⟨(-90060), (-209484), (-43719), 53509⟩)⟩ .empty) ⟨68, 576861, (some ⟨(-98124), (-179881), (-34400), 35646⟩)⟩ .empty))
private theorem g2rlrlrl_ok : g2rlrlrl.pass checker2 = true := by decide +kernel
def g2rlrlrr : Staircase := (.node (.node (.node .empty ⟨74, 581319, (some ⟨(-105987), (-143007), (-22858), 13711⟩)⟩ .empty) ⟨76, 582687, (some ⟨(-109371), (-129476), (-18503), 5773⟩)⟩ (.node .empty ⟨78, 583994, (some ⟨(-111596), (-119709), (-15283), 0⟩)⟩ .empty)) ⟨80, 585290, (some ⟨(-110210), (-119222), (-15554), 0⟩)⟩ (.node (.node .empty ⟨82, 586575, (some ⟨(-108837), (-118731), (-15823), 0⟩)⟩ .empty) ⟨84, 587845, (some ⟨(-107475), (-118330), (-16065), 0⟩)⟩ .empty))
private theorem g2rlrlrr_ok : g2rlrlrr.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := .node g2rlrlrl ⟨71, 579135, (some ⟨(-99492), (-168097), (-31031), 28738⟩)⟩ g2rlrlrr
private theorem g2rlrlr_point : checker2 ⟨71, 579135, (some ⟨(-99492), (-168097), (-31031), 28738⟩)⟩ = true := by decide +kernel
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrlr_point,g2rlrlrl_ok⟩,g2rlrlrr_ok⟩
def g2rlrl : Staircase := .node g2rlrll ⟨58, 568157, (some ⟨(-56541), (-319638), (-88789), 132912⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨58, 568157, (some ⟨(-56541), (-319638), (-88789), 132912⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrll : Staircase := (.node (.node (.node .empty ⟨88, 590336, (some ⟨(-104779), (-117627), (-16515), 0⟩)⟩ .empty) ⟨90, 591584, (some ⟨(-103467), (-116938), (-16821), 0⟩)⟩ (.node .empty ⟨92, 592630, (some ⟨(-101902), (-119800), (-16229), 0⟩)⟩ .empty)) ⟨94, 593626, (some ⟨(-99745), (-128579), (-14137), 0⟩)⟩ (.node (.node .empty ⟨96, 594729, (some ⟨(-98230), (-127996), (-14436), 0⟩)⟩ .empty) ⟨97, 595266, (some ⟨(-97479), (-127696), (-14586), 0⟩)⟩ (.node .empty ⟨98, 595816, (some ⟨(-96732), (-127413), (-14731), 0⟩)⟩ .empty)))
private theorem g2rlrrll_ok : g2rlrrll.pass checker2 = true := by decide +kernel
def g2rlrrlr : Staircase := (.node (.node (.node .empty ⟨100, 596926, (some ⟨(-95252), (-126810), (-15028), 0⟩)⟩ .empty) ⟨101, 597492, (some ⟨(-94519), (-126506), (-15176), 0⟩)⟩ (.node .empty ⟨102, 598022, (some ⟨(-93791), (-126203), (-15322), 0⟩)⟩ .empty)) ⟨103, 598576, (some ⟨(-93064), (-125919), (-15463), 0⟩)⟩ (.node (.node .empty ⟨104, 599115, (some ⟨(-92344), (-125614), (-15608), 0⟩)⟩ .empty) ⟨105, 599646, (some ⟨(-91628), (-125309), (-15752), 0⟩)⟩ .empty))
private theorem g2rlrrlr_ok : g2rlrrlr.pass checker2 = true := by decide +kernel
def g2rlrrl : Staircase := .node g2rlrrll ⟨99, 596402, (some ⟨(-95992), (-127094), (-14885), 0⟩)⟩ g2rlrrlr
private theorem g2rlrrl_point : checker2 ⟨99, 596402, (some ⟨(-95992), (-127094), (-14885), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrl_point,g2rlrrll_ok⟩,g2rlrrlr_ok⟩
def g2rlrrrl : Staircase := (.node (.node (.node .empty ⟨107, 600719, (some ⟨(-90206), (-124718), (-16033), 0⟩)⟩ .empty) ⟨108, 601254, (some ⟨(-89503), (-124411), (-16175), 0⟩)⟩ (.node .empty ⟨109, 601783, (some ⟨(-88800), (-124129), (-16310), 0⟩)⟩ .empty)) ⟨110, 602315, (some ⟨(-88106), (-123819), (-16451), 0⟩)⟩ (.node (.node .empty ⟨111, 602860, (some ⟨(-87415), (-123511), (-16591), 0⟩)⟩ .empty) ⟨112, 603358, (some ⟨(-86724), (-123229), (-16723), 0⟩)⟩ .empty))
private theorem g2rlrrrl_ok : g2rlrrrl.pass checker2 = true := by decide +kernel
def g2rlrrrr : Staircase := (.node (.node (.node .empty ⟨114, 604377, (some ⟨(-89370), (-115159), (-13524), (-5106)⟩)⟩ .empty) ⟨115, 604882, (some ⟨(-89464), (-113522), (-12988), (-6060)⟩)⟩ (.node .empty ⟨116, 605370, (some ⟨(-89406), (-112181), (-12595), (-6804)⟩)⟩ .empty)) ⟨117, 605887, (some ⟨(-89406), (-110756), (-12162), (-7604)⟩)⟩ (.node (.node .empty ⟨119, 606711, (some ⟨(-101503), (-117481), (-3868), 0⟩)⟩ .empty) ⟨120, 607116, (some ⟨(-104801), (-116327), (-1405), 0⟩)⟩ .empty))
private theorem g2rlrrrr_ok : g2rlrrrr.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := .node g2rlrrrl ⟨113, 603891, (some ⟨(-87188), (-120753), (-15874), (-1466)⟩)⟩ g2rlrrrr
private theorem g2rlrrr_point : checker2 ⟨113, 603891, (some ⟨(-87188), (-120753), (-15874), (-1466)⟩)⟩ = true := by decide +kernel
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrr_point,g2rlrrrl_ok⟩,g2rlrrrr_ok⟩
def g2rlrr : Staircase := .node g2rlrrl ⟨106, 600189, (some ⟨(-90913), (-125026), (-15890), 0⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨106, 600189, (some ⟨(-90913), (-125026), (-15890), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨86, 589101, (some ⟨(-106123), (-117940), (-16301), 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨86, 589101, (some ⟨(-106123), (-117940), (-16301), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨43, 548944, (some ⟨(-34058), (-391724), (-132986), 203211⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨43, 548944, (some ⟨(-34058), (-391724), (-132986), 203211⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrllll : Staircase := (.node (.node (.node .empty ⟨122, 607866, (some ⟨(-106224), (-115382), 0, 0⟩)⟩ .empty) ⟨123, 608229, (some ⟨(-105865), (-115220), 0, 0⟩)⟩ (.node .empty ⟨124, 608588, (some ⟨(-105509), (-115061), 0, 0⟩)⟩ .empty)) ⟨125, 608946, (some ⟨(-105154), (-114903), 0, 0⟩)⟩ (.node (.node .empty ⟨126, 609302, (some ⟨(-104803), (-114746), 0, 0⟩)⟩ .empty) ⟨127, 609653, (some ⟨(-104455), (-114592), 0, 0⟩)⟩ (.node .empty ⟨128, 610002, (some ⟨(-104110), (-114441), 0, 0⟩)⟩ .empty)))
private theorem g2rrllll_ok : g2rrllll.pass checker2 = true := by decide +kernel
def g2rrlllr : Staircase := (.node (.node (.node .empty ⟨130, 610688, (some ⟨(-103432), (-114144), 0, 0⟩)⟩ .empty) ⟨131, 611028, (some ⟨(-103097), (-113998), 0, 0⟩)⟩ (.node .empty ⟨132, 611363, (some ⟨(-102766), (-113855), 0, 0⟩)⟩ .empty)) ⟨133, 611696, (some ⟨(-102438), (-113714), 0, 0⟩)⟩ (.node (.node .empty ⟨134, 612025, (some ⟨(-102113), (-113576), 0, 0⟩)⟩ .empty) ⟨135, 612352, (some ⟨(-101792), (-113439), 0, 0⟩)⟩ .empty))
private theorem g2rrlllr_ok : g2rrlllr.pass checker2 = true := by decide +kernel
def g2rrlll : Staircase := .node g2rrllll ⟨129, 610347, (some ⟨(-103769), (-114291), 0, 0⟩)⟩ g2rrlllr
private theorem g2rrlll_point : checker2 ⟨129, 610347, (some ⟨(-103769), (-114291), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlll_point,g2rrllll_ok⟩,g2rrlllr_ok⟩
def g2rrllrl : Staircase := (.node (.node (.node .empty ⟨137, 612996, (some ⟨(-101158), (-113173), 0, 0⟩)⟩ .empty) ⟨138, 613314, (some ⟨(-100845), (-113043), 0, 0⟩)⟩ (.node .empty ⟨139, 613629, (some ⟨(-100536), (-112915), 0, 0⟩)⟩ .empty)) ⟨140, 613941, (some ⟨(-100230), (-112789), 0, 0⟩)⟩ (.node (.node .empty ⟨141, 614250, (some ⟨(-99926), (-112666), 0, 0⟩)⟩ .empty) ⟨143, 614844, (some ⟨(-102959), (-119068), 1640, 5134⟩)⟩ (.node .empty ⟨145, 615344, (some ⟨(-112374), (-132312), 6442, 15785⟩)⟩ .empty)))
private theorem g2rrllrl_ok : g2rrllrl.pass checker2 = true := by decide +kernel
def g2rrllrr : Staircase := (.node (.node (.node .empty ⟨155, 616740, (some ⟨(-124325), (-157892), 12126, 35805⟩)⟩ .empty) ⟨169, 617809, (some ⟨(-124814), (-172615), 11452, 46873⟩)⟩ (.node .empty ⟨187, 618988, (some ⟨(-119320), (-187981), 6361, 58777⟩)⟩ .empty)) ⟨206, 620185, (some ⟨(-112948), (-203393), 1084, 69970⟩)⟩ (.node (.node .empty ⟨221, 621211, (some ⟨(-110811), (-215521), 0, 77041⟩)⟩ .empty) ⟨232, 622355, (some ⟨(-109903), (-225726), 0, 82395⟩)⟩ .empty))
private theorem g2rrllrr_ok : g2rrllrr.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := .node g2rrllrl ⟨148, 615887, (some ⟨(-119760), (-144708), 10115, 25616⟩)⟩ g2rrllrr
private theorem g2rrllr_point : checker2 ⟨148, 615887, (some ⟨(-119760), (-144708), 10115, 25616⟩)⟩ = true := by decide +kernel
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrllr_point,g2rrllrl_ok⟩,g2rrllrr_ok⟩
def g2rrll : Staircase := .node g2rrlll ⟨136, 612676, (some ⟨(-101473), (-113305), 0, 0⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨136, 612676, (some ⟨(-101473), (-113305), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrll : Staircase := (.node (.node (.node .empty ⟨248, 624821, (some ⟨(-101027), (-242937), (-5955), 93124⟩)⟩ .empty) ⟨254, 625818, (some ⟨(-97222), (-250961), (-8671), 98367⟩)⟩ (.node .empty ⟨259, 626745, (some ⟨(-93714), (-257635), (-11151), 102743⟩)⟩ .empty)) ⟨263, 627530, (some ⟨(-90381), (-261128), (-13202), 104775⟩)⟩ (.node (.node .empty ⟨267, 628370, (some ⟨(-86956), (-265719), (-15506), 107773⟩)⟩ .empty) ⟨271, 629256, (some ⟨(-83361), (-270237), (-17898), 110733⟩)⟩ (.node .empty ⟨275, 630187, (some ⟨(-79848), (-274371), (-20067), 113243⟩)⟩ .empty)))
private theorem g2rrlrll_ok : g2rrlrll.pass checker2 = true := by decide +kernel
def g2rrlrlr : Staircase := (.node (.node (.node .empty ⟨281, 631660, (some ⟨(-74050), (-280323), (-23724), 117057⟩)⟩ .empty) ⟨284, 632435, (some ⟨(-71238), (-283367), (-25421), 118917⟩)⟩ (.node .empty ⟨287, 633231, (some ⟨(-68057), (-286487), (-27488), 121065⟩)⟩ .empty)) ⟨290, 634026, (some ⟨(-65057), (-289070), (-29236), 122617⟩)⟩ (.node (.node .empty ⟨293, 634809, (some ⟨(-62064), (-291965), (-30994), 124394⟩)⟩ .empty) ⟨296, 635603, (some ⟨(-58963), (-294470), (-32768), 125904⟩)⟩ .empty))
private theorem g2rrlrlr_ok : g2rrlrlr.pass checker2 = true := by decide +kernel
def g2rrlrl : Staircase := .node g2rrlrll ⟨278, 630915, (some ⟨(-77154), (-277443), (-21715), 115110⟩)⟩ g2rrlrlr
private theorem g2rrlrl_point : checker2 ⟨278, 630915, (some ⟨(-77154), (-277443), (-21715), 115110⟩)⟩ = true := by decide +kernel
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrl_point,g2rrlrll_ok⟩,g2rrlrlr_ok⟩
def g2rrlrrl : Staircase := (.node (.node (.node .empty ⟨302, 637352, (some ⟨(-52378), (-299943), (-36730), 129544⟩)⟩ .empty) ⟨305, 638297, (some ⟨(-49123), (-301991), (-38518), 130770⟩)⟩ (.node .empty ⟨309, 639585, (some ⟨(-44396), (-304675), (-41300), 132681⟩)⟩ .empty)) ⟨313, 640911, (some ⟨(-39907), (-306667), (-43660), 133854⟩)⟩ (.node (.node .empty ⟨317, 642289, (some ⟨(-35586), (-311246), (-46150), 136816⟩)⟩ .empty) ⟨320, 643346, (some ⟨(-32184), (-313075), (-47942), 137946⟩)⟩ .empty))
private theorem g2rrlrrl_ok : g2rrlrrl.pass checker2 = true := by decide +kernel
def g2rrlrrr : Staircase := (.node (.node (.node .empty ⟨326, 645529, (some ⟨(-25425), (-318877), (-51677), 141690⟩)⟩ .empty) ⟨328, 646263, (some ⟨(-23131), (-320541), (-52909), 142761⟩)⟩ (.node .empty ⟨330, 647015, (some ⟨(-20415), (-321251), (-54523), 143543⟩)⟩ .empty)) ⟨332, 647760, (some ⟨(-18105), (-323097), (-55776), 144750⟩)⟩ (.node (.node .empty ⟨334, 648537, (some ⟨(-15748), (-323485), (-56903), 144977⟩)⟩ .empty) ⟨336, 649287, (some ⟨(-13417), (-325713), (-58197), 146448⟩)⟩ .empty))
private theorem g2rrlrrr_ok : g2rrlrrr.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := .node g2rrlrrl ⟨323, 644421, (some ⟨(-28782), (-315257), (-49757), 139327⟩)⟩ g2rrlrrr
private theorem g2rrlrr_point : checker2 ⟨323, 644421, (some ⟨(-28782), (-315257), (-49757), 139327⟩)⟩ = true := by decide +kernel
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrr_point,g2rrlrrl_ok⟩,g2rrlrrr_ok⟩
def g2rrlr : Staircase := .node g2rrlrl ⟨299, 636432, (some ⟨(-55828), (-296988), (-34550), 127431⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨299, 636432, (some ⟨(-55828), (-296988), (-34550), 127431⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨241, 623706, (some ⟨(-105167), (-234319), (-3038), 87548⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨241, 623706, (some ⟨(-105167), (-234319), (-3038), 87548⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrlll : Staircase := (.node (.node (.node .empty ⟨340, 650857, (some ⟨(-8306), (-328127), (-61076), 148407⟩)⟩ .empty) ⟨342, 651673, (some ⟨(-5937), (-328504), (-62189), 148653⟩)⟩ (.node .empty ⟨344, 652452, (some ⟨(-3548), (-330592), (-63487), 150047⟩)⟩ .empty)) ⟨346, 653283, (some ⟨(-1176), (-330959), (-64589), 150297⟩)⟩ (.node (.node .empty ⟨348, 654105, (some ⟨1209, (-331994), (-65764), 150997⟩)⟩ .empty) ⟨350, 654978, (some ⟨3559, (-331682), (-66770), 150808⟩)⟩ (.node .empty ⟨352, 655787, (some ⟨5985, (-333599), (-68051), 152103⟩)⟩ .empty)))
private theorem g2rrrlll_ok : g2rrrlll.pass checker2 = true := by decide +kernel
def g2rrrllr : Staircase := (.node (.node (.node .empty ⟨356, 657542, (some ⟨10723, (-334305), (-70200), 152634⟩)⟩ .empty) ⟨358, 658430, (some ⟨13086, (-334650), (-71262), 152903⟩)⟩ (.node .empty ⟨360, 659326, (some ⟨15446, (-334990), (-72316), 153174⟩)⟩ .empty)) ⟨362, 660239, (some ⟨17783, (-335030), (-73319), 153254⟩)⟩ (.node (.node .empty ⟨364, 661191, (some ⟨20045, (-334157), (-74174), 152741⟩)⟩ .empty) ⟨366, 662141, (some ⟨22292, (-333295), (-75015), 152244⟩)⟩ .empty))
private theorem g2rrrllr_ok : g2rrrllr.pass checker2 = true := by decide +kernel
def g2rrrll : Staircase := .node g2rrrlll ⟨354, 656657, (some ⟨8356, (-333954), (-69129), 152367⟩)⟩ g2rrrllr
private theorem g2rrrll_point : checker2 ⟨354, 656657, (some ⟨8356, (-333954), (-69129), 152367⟩)⟩ = true := by decide +kernel
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrll_point,g2rrrlll_ok⟩,g2rrrllr_ok⟩
def g2rrrlrl : Staircase := (.node (.node (.node .empty ⟨370, 664051, (some ⟨27204, (-332308), (-77299), 152197⟩)⟩ .empty) ⟨372, 665012, (some ⟨29380, (-331211), (-78058), 151571⟩)⟩ (.node .empty ⟨374, 665971, (some ⟨31633, (-331009), (-78958), 151534⟩)⟩ .empty)) ⟨377, 667421, (some ⟨34819, (-329169), (-80013), 150492⟩)⟩ (.node (.node .empty ⟨380, 668867, (some ⟨38038, (-327974), (-81150), 149883⟩)⟩ .empty) ⟨382, 669838, (some ⟨40618, (-327611), (-82509), 150227⟩)⟩ .empty))
private theorem g2rrrlrl_ok : g2rrrlrl.pass checker2 = true := by decide +kernel
def g2rrrlrr : Staircase := (.node (.node (.node .empty ⟨387, 672255, (some ⟨45258, (-321350), (-83463), 146507⟩)⟩ .empty) ⟨390, 673706, (some ⟨48146, (-318964), (-84242), 145183⟩)⟩ (.node .empty ⟨392, 674671, (some ⟨50050, (-317434), (-84752), 144348⟩)⟩ .empty)) ⟨394, 675651, (some ⟨51902, (-315742), (-85210), 143416⟩)⟩ (.node (.node .empty ⟨396, 676726, (some ⟨53594, (-313284), (-85480), 142000⟩)⟩ .empty) ⟨398, 677756, (some ⟨55476, (-312072), (-86007), 141386⟩)⟩ .empty))
private theorem g2rrrlrr_ok : g2rrrlrr.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := .node g2rrrlrl ⟨384, 670802, (some ⟨42513, (-325198), (-82927), 148791⟩)⟩ g2rrrlrr
private theorem g2rrrlr_point : checker2 ⟨384, 670802, (some ⟨42513, (-325198), (-82927), 148791⟩)⟩ = true := by decide +kernel
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrlr_point,g2rrrlrl_ok⟩,g2rrrlrr_ok⟩
def g2rrrl : Staircase := .node g2rrrll ⟨368, 663086, (some ⟨25001, (-333326), (-76510), 152780⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨368, 663086, (some ⟨25001, (-333326), (-76510), 152780⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrll : Staircase := (.node (.node (.node .empty ⟨402, 679716, (some ⟨58170, (-304364), (-85799), 136815⟩)⟩ .empty) ⟨404, 680652, (some ⟨59328, (-299973), (-85517), 134204⟩)⟩ (.node .empty ⟨406, 681618, (some ⟨61154, (-299105), (-86045), 133830⟩)⟩ .empty)) ⟨408, 682551, (some ⟨61634, (-291927), (-85029), 129473⟩)⟩ (.node (.node .empty ⟨410, 683495, (some ⟨63061, (-289528), (-85140), 128143⟩)⟩ .empty) ⟨412, 684443, (some ⟨63172, (-279822), (-83886), 122664⟩)⟩ (.node .empty ⟨414, 685422, (some ⟨63471, (-273041), (-82805), 118585⟩)⟩ .empty)))
private theorem g2rrrrll_ok : g2rrrrll.pass checker2 = true := by decide +kernel
def g2rrrrlr : Staircase := (.node (.node (.node .empty ⟨418, 687344, (some ⟨64181, (-260933), (-80889), 111366⟩)⟩ .empty) ⟨420, 688235, (some ⟨64681, (-255912), (-80146), 108416⟩)⟩ (.node .empty ⟨422, 689127, (some ⟨63275, (-243606), (-77386), 100918⟩)⟩ .empty)) ⟨424, 690059, (some ⟨62735, (-235291), (-75634), 95928⟩)⟩ (.node (.node .empty ⟨426, 690903, (some ⟨62310, (-227772), (-74051), 91443⟩)⟩ .empty) ⟨428, 691916, (some ⟨61154, (-217906), (-71747), 85509⟩)⟩ .empty))
private theorem g2rrrrlr_ok : g2rrrrlr.pass checker2 = true := by decide +kernel
def g2rrrrl : Staircase := .node g2rrrrll ⟨416, 686407, (some ⟨63525, (-265550), (-81492), 114070⟩)⟩ g2rrrrlr
private theorem g2rrrrl_point : checker2 ⟨416, 686407, (some ⟨63525, (-265550), (-81492), 114070⟩)⟩ = true := by decide +kernel
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrl_point,g2rrrrll_ok⟩,g2rrrrlr_ok⟩
def g2rrrrrl : Staircase := (.node (.node (.node .empty ⟨432, 693508, (some ⟨60772, (-205350), (-69414), 78467⟩)⟩ .empty) ⟨434, 694286, (some ⟨57318, (-188858), (-64921), 68450⟩)⟩ (.node .empty ⟨436, 695038, (some ⟨56269, (-181074), (-62958), 63832⟩)⟩ .empty)) ⟨438, 695651, (some ⟨54585, (-171528), (-60402), 58133⟩)⟩ (.node (.node .empty ⟨441, 696663, (some ⟨52618, (-159644), (-57228), 51092⟩)⟩ .empty) ⟨444, 697447, (some ⟨44674, (-129913), (-48277), 33095⟩)⟩ .empty))
private theorem g2rrrrrl_ok : g2rrrrrl.pass checker2 = true := by decide +kernel
def g2rrrrrr : Staircase := (.node (.node (.node .empty ⟨452, 699332, (some ⟨35872, (-93292), (-37400), 11232⟩)⟩ .empty) ⟨457, 700468, (some ⟨37984, (-93993), (-38278), 12183⟩)⟩ (.node .empty ⟨462, 701653, (some ⟨39975, (-94661), (-38966), 12941⟩)⟩ .empty)) ⟨469, 703333, (some ⟨40916, (-91609), (-38405), 11851⟩)⟩ (.node (.node .empty ⟨479, 705315, (some ⟨33032, (-68902), (-30174), 0⟩)⟩ .empty) ⟨502, 708958, (some ⟨14606, (-27503), (-13463), (-23227)⟩)⟩ .empty))
private theorem g2rrrrrr_ok : g2rrrrrr.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := .node g2rrrrrl ⟨448, 698396, (some ⟨34714, (-94039), (-37269), 11413⟩)⟩ g2rrrrrr
private theorem g2rrrrr_point : checker2 ⟨448, 698396, (some ⟨34714, (-94039), (-37269), 11413⟩)⟩ = true := by decide +kernel
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrr_point,g2rrrrrl_ok⟩,g2rrrrrr_ok⟩
def g2rrrr : Staircase := .node g2rrrrl ⟨430, 692676, (some ⟨61264, (-212080), (-70930), 82451⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨430, 692676, (some ⟨61264, (-212080), (-70930), 82451⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨400, 678765, (some ⟨56976, (-308891), (-86073), 139524⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨400, 678765, (some ⟨56976, (-308891), (-86073), 139524⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨338, 650080, (some ⟨(-11058), (-326289), (-59334), 146812⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨338, 650080, (some ⟨(-11058), (-326289), (-59334), 146812⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨121, 607500, (some ⟨(-106587), (-115546), 0, 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨121, 607500, (some ⟨(-106587), (-115546), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-16), 437153, (some ⟨(-901), (-713280), (-224271), 451702⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-16), 437153, (some ⟨(-901), (-713280), (-224271), 451702⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-978), (-134730), (some ⟨4216, (-16624), (-4531), (-28671)⟩)⟩ .empty) ⟨(-899), (-133976), (some ⟨5764, (-21419), (-6694), (-24335)⟩)⟩ (.node .empty ⟨(-864), (-133658), (some ⟨6776, (-25784), (-8495), (-20475)⟩)⟩ .empty)) ⟨(-838), (-133134), (some ⟨7847, (-31065), (-10197), (-16251)⟩)⟩ (.node (.node .empty ⟨(-809), (-131673), (some ⟨8488, (-31213), (-12907), (-13593)⟩)⟩ .empty) ⟨(-783), (-130040), (some ⟨9307, (-36612), (-15735), (-8132)⟩)⟩ (.node .empty ⟨(-758), (-127743), (some ⟨10539, (-45317), (-19245), (-358)⟩)⟩ .empty)))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-702), (-117966), (some ⟨11270, (-42820), (-31612), 9745⟩)⟩ .empty) ⟨(-669), (-106354), (some ⟨12424, (-51213), (-43004), 24934⟩)⟩ (.node .empty ⟨(-637), (-92654), (some ⟨11169, (-54364), (-58006), 41784⟩)⟩ .empty)) ⟨(-608), (-75459), (some ⟨6666, (-49863), (-76077), 58403⟩)⟩ (.node (.node .empty ⟨(-585), (-56975), (some ⟨(-2535), (-34284), (-92639), 68892⟩)⟩ .empty) ⟨(-567), (-37661), (some ⟨(-16348), (-9668), (-105048), 71665⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-732), (-124637), (some ⟨10519, (-37354), (-24406), 0⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-732), (-124637), (some ⟨10519, (-37354), (-24406), 0⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-544), (-6230), (some ⟨(-34968), 13531, (-128189), 87219⟩)⟩ .empty) ⟨(-537), 5458, (some ⟨(-39282), 15613, (-139347), 98377⟩)⟩ (.node .empty ⟨(-532), 14568, (some ⟨(-42868), 17477, (-147847), 106877⟩)⟩ .empty)) ⟨(-528), 18336, (some ⟨(-67282), 28182, (-124118), 83148⟩)⟩ (.node (.node .empty ⟨(-524), 21520, (some ⟨(-129103), 53380, (-40970), 0⟩)⟩ .empty) ⟨(-521), 24832, (some ⟨(-131737), 53200, (-40970), 0⟩)⟩ (.node .empty ⟨(-518), 28149, (some ⟨(-134605), 53666, (-40970), 0⟩)⟩ .empty)))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-512), 34640, (some ⟨(-147284), 57502, (-28630), (-12340)⟩)⟩ .empty) ⟨(-509), 37847, (some ⟨(-150982), 59038, (-27486), (-13484)⟩)⟩ (.node .empty ⟨(-507), 39957, (some ⟨(-153448), 60090, (-26767), (-14203)⟩)⟩ .empty)) ⟨(-505), 42059, (some ⟨(-156141), 61266, (-25711), (-15259)⟩)⟩ (.node (.node .empty ⟨(-503), 44245, (some ⟨(-162076), 63607, (-18909), (-22061)⟩)⟩ .empty) ⟨(-501), 46256, (some ⟨(-164296), 64437, (-18351), (-22619)⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-515), 31436, (some ⟨(-143811), 56194, (-29560), (-11410)⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-515), 31436, (some ⟨(-143811), 56194, (-29560), (-11410)⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-553), (-19354), (some ⟨(-29855), 10994, (-115593), 74623⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-553), (-19354), (some ⟨(-29855), 10994, (-115593), 74623⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-497), 50277, (some ⟨(-168822), 66255, (-17257), (-23713)⟩)⟩ .empty) ⟨(-495), 52289, (some ⟨(-170618), 66514, (-17056), (-23914)⟩)⟩ (.node .empty ⟨(-494), 53297, (some ⟨(-172257), 67603, (-16376), (-24594)⟩)⟩ .empty)) ⟨(-493), 54294, (some ⟨(-175179), 68750, (-13026), (-27944)⟩)⟩ (.node (.node .empty ⟨(-492), 55147, (some ⟨(-180811), 70960, (-4959), (-36011)⟩)⟩ .empty) ⟨(-491), 55940, (some ⟨(-184194), 72097, (-469), (-40501)⟩)⟩ (.node .empty ⟨(-490), 56831, (some ⟨(-185417), 72767, (-50), (-40920)⟩)⟩ .empty)))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-488), 58622, (some ⟨(-186880), 72847, 0, (-40970)⟩)⟩ .empty) ⟨(-487), 59522, (some ⟨(-187580), 72847, 0, (-40970)⟩)⟩ (.node .empty ⟨(-486), 60424, (some ⟨(-188269), 72823, 0, (-40970)⟩)⟩ .empty)) ⟨(-485), 61331, (some ⟨(-188969), 72823, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-484), 62251, (some ⟨(-188695), 64556, 0, (-36914)⟩)⟩ .empty) ⟨(-483), 63183, (some ⟨(-187565), 47570, 0, (-28360)⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-489), 57725, (some ⟨(-186158), 72819, (-17), (-40953)⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-489), 57725, (some ⟨(-186158), 72819, (-17), (-40953)⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-481), 64890, (some ⟨(-188279), 39017, 0, (-23661)⟩)⟩ .empty) ⟨(-480), 65731, (some ⟨(-188828), 38058, 0, (-23178)⟩)⟩ (.node .empty ⟨(-479), 66574, (some ⟨(-189382), 36203, 0, (-22118)⟩)⟩ .empty)) ⟨(-478), 67411, (some ⟨(-189935), 35358, 0, (-21698)⟩)⟩ (.node (.node .empty ⟨(-477), 68254, (some ⟨(-190624), 34981, 0, (-21408)⟩)⟩ .empty) ⟨(-476), 69061, (some ⟨(-190629), 28758, 0, (-18246)⟩)⟩ (.node .empty ⟨(-475), 69867, (some ⟨(-190589), 23318, 0, (-15621)⟩)⟩ .empty)))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-473), 71491, (some ⟨(-191866), 19623, 0, (-13259)⟩)⟩ .empty) ⟨(-472), 72288, (some ⟨(-192316), 18452, 0, (-12733)⟩)⟩ (.node .empty ⟨(-471), 73080, (some ⟨(-192852), 16623, 0, (-11685)⟩)⟩ .empty)) ⟨(-470), 73846, (some ⟨(-193227), 14497, 0, (-10640)⟩)⟩ (.node (.node .empty ⟨(-469), 74628, (some ⟨(-193833), 12611, 0, (-9467)⟩)⟩ .empty) ⟨(-468), 75316, (some ⟨(-191978), (-7070), 0, 0⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-474), 70681, (some ⟨(-191157), 21752, 0, (-14702)⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-474), 70681, (some ⟨(-191157), 21752, 0, (-14702)⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-482), 64046, (some ⟨(-187367), 40781, 0, (-25096)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-482), 64046, (some ⟨(-187367), 40781, 0, (-25096)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-499), 48263, (some ⟨(-166440), 65198, (-17899), (-23071)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-499), 48263, (some ⟨(-166440), 65198, (-17899), (-23071)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-466), 76869, (some ⟨(-192172), (-8840), 0, 0⟩)⟩ .empty) ⟨(-465), 77641, (some ⟨(-192269), (-9682), 0, 0⟩)⟩ (.node .empty ⟨(-464), 78412, (some ⟨(-192173), (-10825), 0, 0⟩)⟩ .empty)) ⟨(-463), 79174, (some ⟨(-192289), (-11573), 0, 0⟩)⟩ (.node (.node .empty ⟨(-462), 79928, (some ⟨(-192578), (-12014), 0, 0⟩)⟩ .empty) ⟨(-461), 80692, (some ⟨(-192112), (-13661), 0, 0⟩)⟩ (.node .empty ⟨(-460), 81381, (some ⟨(-193679), (-20647), 3900, 0⟩)⟩ .empty)))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-458), 82702, (some ⟨(-195141), (-26464), 6869, 0⟩)⟩ .empty) ⟨(-457), 83310, (some ⟨(-196109), (-34033), 10647, 0⟩)⟩ (.node .empty ⟨(-455), 84345, (some ⟨(-198090), (-47487), 17571, 0⟩)⟩ .empty)) ⟨(-453), 85355, (some ⟨(-198841), (-49910), 18671, 0⟩)⟩ (.node (.node .empty ⟨(-451), 86365, (some ⟨(-200352), (-54997), 21558, 0⟩)⟩ .empty) ⟨(-449), 87496, (some ⟨(-200770), (-55434), 21572, 0⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-459), 82048, (some ⟨(-194404), (-25219), 6125, 0⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-459), 82048, (some ⟨(-194404), (-25219), 6125, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-444), 89868, (some ⟨(-200737), (-56604), 20889, 0⟩)⟩ .empty) ⟨(-441), 91336, (some ⟨(-200397), (-57476), 20363, 0⟩)⟩ (.node .empty ⟨(-436), 93419, (some ⟨(-187229), (-129004), 20313, 31438⟩)⟩ .empty)) ⟨(-426), 95243, (some ⟨(-177104), (-185822), 19066, 58254⟩)⟩ (.node (.node .empty ⟨(-411), 97385, (some ⟨(-173353), (-201333), 16385, 67199⟩)⟩ .empty) ⟨(-386), 101260, (some ⟨(-168371), (-218054), 10310, 79894⟩)⟩ (.node .empty ⟨(-365), 104197, (some ⟨(-160127), (-235234), 727, 94779⟩)⟩ .empty)))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-317), 120196, (some ⟨(-151669), (-271362), (-19417), 131401⟩)⟩ .empty) ⟨(-294), 132529, (some ⟨(-142227), (-288477), (-34903), 150252⟩)⟩ (.node .empty ⟨(-271), 147963, (some ⟨(-127778), (-315532), (-56723), 178139⟩)⟩ .empty)) ⟨(-249), 168524, (some ⟨(-111416), (-338090), (-80699), 203591⟩)⟩ (.node (.node .empty ⟨(-229), 191695, (some ⟨(-94332), (-363176), (-106000), 231236⟩)⟩ .empty) ⟨(-211), 215363, (some ⟨(-79036), (-346421), (-125038), 229618⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-341), 110892, (some ⟨(-159481), (-255949), (-6483), 114584⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-341), 110892, (some ⟨(-159481), (-255949), (-6483), 114584⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-447), 88443, (some ⟨(-200768), (-55903), 21302, 0⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-447), 88443, (some ⟨(-200768), (-55903), 21302, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-182), 261470, (some ⟨(-68903), (-322412), (-143561), 224445⟩)⟩ .empty) ⟨(-170), 281278, (some ⟨(-74480), (-295835), (-139226), 205421⟩)⟩ (.node .empty ⟨(-160), 298165, (some ⟨(-79880), (-281208), (-134437), 192608⟩)⟩ .empty)) ⟨(-151), 313219, (some ⟨(-87514), (-266954), (-125700), 176908⟩)⟩ (.node (.node .empty ⟨(-142), 327494, (some ⟨(-100796), (-238290), (-108956), 148233⟩)⟩ .empty) ⟨(-134), 339281, (some ⟨(-113423), (-222472), (-91238), 124393⟩)⟩ (.node .empty ⟨(-126), 349988, (some ⟨(-126246), (-198239), (-72405), 96337⟩)⟩ .empty)))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-115), 363173, (some ⟨(-148253), (-145194), (-41553), 46733⟩)⟩ .empty) ⟨(-111), 367880, (some ⟨(-154088), (-132670), (-32451), 33384⟩)⟩ (.node .empty ⟨(-107), 371818, (some ⟨(-159718), (-113093), (-24658), 19030⟩)⟩ .empty)) ⟨(-103), 375532, (some ⟨(-160673), (-110336), (-21494), 14739⟩)⟩ (.node (.node .empty ⟨(-100), 378123, (some ⟨(-160647), (-109571), (-19919), 12697⟩)⟩ .empty) ⟨(-97), 380854, (some ⟨(-161559), (-101134), (-18146), 8029⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-120), 357189, (some ⟨(-137950), (-162239), (-56932), 67761⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-120), 357189, (some ⟨(-137950), (-162239), (-56932), 67761⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-91), 385792, (some ⟨(-160437), (-98700), (-16830), 5470⟩)⟩ .empty) ⟨(-89), 387532, (some ⟨(-160872), (-94674), (-15712), 2989⟩)⟩ (.node .empty ⟨(-87), 389283, (some ⟨(-161656), (-90022), (-14234), 0⟩)⟩ .empty)) ⟨(-85), 391002, (some ⟨(-160859), (-90603), (-14220), 0⟩)⟩ (.node (.node .empty ⟨(-83), 392625, (some ⟨(-160147), (-92920), (-13658), 0⟩)⟩ .empty) ⟨(-81), 394189, (some ⟨(-159358), (-94949), (-13194), 0⟩)⟩ (.node .empty ⟨(-79), 395879, (some ⟨(-158395), (-94352), (-13560), 0⟩)⟩ .empty)))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-75), 399249, (some ⟨(-156523), (-93174), (-14272), 0⟩)⟩ .empty) ⟨(-73), 400765, (some ⟨(-155621), (-94070), (-14167), 0⟩)⟩ (.node .empty ⟨(-71), 402370, (some ⟨(-154699), (-94000), (-14357), 0⟩)⟩ .empty)) ⟨(-69), 404022, (some ⟨(-153784), (-93469), (-14684), 0⟩)⟩ (.node (.node .empty ⟨(-67), 405660, (some ⟨(-152863), (-93762), (-14760), 0⟩)⟩ .empty) ⟨(-65), 407304, (some ⟨(-151958), (-93407), (-15027), 0⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-77), 397562, (some ⟨(-157451), (-93789), (-13911), 0⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-77), 397562, (some ⟨(-157451), (-93789), (-13911), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-94), 383263, (some ⟨(-161279), (-100135), (-17031), 6382⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-94), 383263, (some ⟨(-161279), (-100135), (-17031), 6382⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-196), 238403, (some ⟨(-70008), (-339378), (-139083), 232848⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-196), 238403, (some ⟨(-70008), (-339378), (-139083), 232848⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-467), 76104, (some ⟨(-191837), (-8409), 0, 0⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-467), 76104, (some ⟨(-191837), (-8409), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-62), 409773, (some ⟨(-150593), (-93285), (-15302), 0⟩)⟩ .empty) ⟨(-61), 410566, (some ⟨(-150152), (-93034), (-15453), 0⟩)⟩ (.node .empty ⟨(-60), 411383, (some ⟨(-149718), (-92711), (-15625), 0⟩)⟩ .empty)) ⟨(-59), 412195, (some ⟨(-149289), (-92387), (-15796), 0⟩)⟩ (.node (.node .empty ⟨(-58), 412986, (some ⟨(-148865), (-92060), (-15966), 0⟩)⟩ .empty) ⟨(-57), 413791, (some ⟨(-148446), (-91731), (-16136), 0⟩)⟩ (.node .empty ⟨(-56), 414655, (some ⟨(-147815), (-93862), (-15601), 0⟩)⟩ .empty)))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-54), 416265, (some ⟨(-146778), (-95061), (-15412), 0⟩)⟩ .empty) ⟨(-53), 417047, (some ⟨(-146335), (-94742), (-15580), 0⟩)⟩ (.node .empty ⟨(-52), 417853, (some ⟨(-145897), (-94422), (-15748), 0⟩)⟩ .empty)) ⟨(-51), 418640, (some ⟨(-145413), (-94549), (-15788), 0⟩)⟩ (.node (.node .empty ⟨(-50), 419414, (some ⟨(-144980), (-94227), (-15954), 0⟩)⟩ .empty) ⟨(-49), 420201, (some ⟨(-144495), (-94359), (-15992), 0⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-55), 415453, (some ⟨(-147381), (-93540), (-15770), 0⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-55), 415453, (some ⟨(-147381), (-93540), (-15770), 0⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-47), 421789, (some ⟨(-143327), (-96037), (-15674), 0⟩)⟩ .empty) ⟨(-46), 422700, (some ⟨(-142497), (-100459), (-13986), (-511)⟩)⟩ (.node .empty ⟨(-45), 423407, (some ⟨(-157176), (-71155), 0, (-21877)⟩)⟩ .empty)) ⟨(-44), 424086, (some ⟨(-156805), (-70946), 0, (-21991)⟩)⟩ (.node (.node .empty ⟨(-43), 424835, (some ⟨(-155735), (-73099), 0, (-21500)⟩)⟩ .empty) ⟨(-42), 425501, (some ⟨(-155141), (-73595), 0, (-21434)⟩)⟩ (.node .empty ⟨(-41), 426177, (some ⟨(-154755), (-73386), 0, (-21549)⟩)⟩ .empty)))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-39), 427512, (some ⟨(-153860), (-73377), 0, (-21673)⟩)⟩ .empty) ⟨(-38), 427859, (some ⟨(-155889), (-92213), 0, (-6886)⟩)⟩ (.node .empty ⟨(-37), 428467, (some ⟨(-156541), (-99398), 0, (-1159)⟩)⟩ .empty)) ⟨(-36), 429039, (some ⟨(-156229), (-101211), 0, 0⟩)⟩ (.node (.node .empty ⟨(-35), 429626, (some ⟨(-155897), (-101233), 0, 0⟩)⟩ .empty) ⟨(-34), 430222, (some ⟨(-155629), (-101133), 0, 0⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-40), 426862, (some ⟨(-154247), (-73580), 0, (-21561)⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-40), 426862, (some ⟨(-154247), (-73580), 0, (-21561)⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-48), 421008, (some ⟨(-143774), (-96354), (-15508), 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-48), 421008, (some ⟨(-143774), (-96354), (-15508), 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-32), 431384, (some ⟨(-154977), (-101160), 0, 0⟩)⟩ .empty) ⟨(-31), 431972, (some ⟨(-154726), (-101044), 0, 0⟩)⟩ (.node .empty ⟨(-30), 432530, (some ⟨(-154329), (-101194), 0, 0⟩)⟩ .empty)) ⟨(-29), 433111, (some ⟨(-154080), (-101082), 0, 0⟩)⟩ (.node (.node .empty ⟨(-28), 433649, (some ⟨(-153625), (-101333), 0, 0⟩)⟩ .empty) ⟨(-27), 434223, (some ⟨(-153378), (-101226), 0, 0⟩)⟩ (.node .empty ⟨(-26), 434788, (some ⟨(-152980), (-101377), 0, 0⟩)⟩ .empty)))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-24), 435919, (some ⟨(-152490), (-101177), 0, 0⟩)⟩ .empty) ⟨(-23), 436517, (some ⟨(-152032), (-101430), 0, 0⟩)⟩ (.node .empty ⟨(-22), 437080, (some ⟨(-153534), (-101210), 1198, 0⟩)⟩ .empty)) ⟨(-21), 437662, (some ⟨(-161976), (-100634), 7214, 0⟩)⟩ (.node (.node .empty ⟨(-20), 438187, (some ⟨(-162523), (-100852), 7871, 0⟩)⟩ .empty) ⟨(-18), 439194, (some ⟨(-163476), (-101113), 8998, 0⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-25), 435355, (some ⟨(-152734), (-101275), 0, 0⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-25), 435355, (some ⟨(-152734), (-101275), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨(-14), 441069, (some ⟨(-165647), (-101573), 11345, 0⟩)⟩ .empty) ⟨(-12), 442301, (some ⟨(-169167), (-101496), 14110, 0⟩)⟩ (.node .empty ⟨(-9), 443604, (some ⟨(-167781), (-101881), 13665, 0⟩)⟩ .empty)) ⟨(-6), 444898, (some ⟨(-166367), (-102261), 13209, 0⟩)⟩ (.node (.node .empty ⟨(-2), 446414, (some ⟨(-177889), (-117404), 19667, 11514⟩)⟩ .empty) ⟨5, 448226, (some ⟨(-181799), (-157291), 23535, 34712⟩)⟩ (.node .empty ⟨17, 450494, (some ⟨(-176206), (-188150), 20602, 52858⟩)⟩ .empty)))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨61, 456400, (some ⟨(-159085), (-234594), 4868, 87739⟩)⟩ .empty) ⟨77, 458888, (some ⟨(-154508), (-242243), 0, 94785⟩)⟩ (.node .empty ⟨90, 463005, (some ⟨(-146658), (-258799), (-6312), 105786⟩)⟩ .empty)) ⟨100, 466551, (some ⟨(-138066), (-275038), (-13503), 117329⟩)⟩ (.node (.node .empty ⟨108, 469939, (some ⟨(-129361), (-284428), (-20218), 124252⟩)⟩ .empty) ⟨115, 473156, (some ⟨(-120765), (-287451), (-25992), 126462⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨38, 453385, (some ⟨(-167788), (-215797), 13543, 72135⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨38, 453385, (some ⟨(-167788), (-215797), 13543, 72135⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨(-16), 440146, (some ⟨(-166630), (-101141), 11574, 0⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-16), 440146, (some ⟨(-166630), (-101141), 11574, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-33), 430793, (some ⟨(-155230), (-101280), 0, 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-33), 430793, (some ⟨(-155230), (-101280), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨128, 479961, (some ⟨(-105918), (-300325), (-36715), 136166⟩)⟩ .empty) ⟨134, 483313, (some ⟨(-99497), (-308623), (-41483), 142180⟩)⟩ (.node .empty ⟨139, 485988, (some ⟨(-94026), (-314834), (-45401), 146652⟩)⟩ .empty)) ⟨144, 489043, (some ⟨(-88365), (-320089), (-49319), 150474⟩)⟩ (.node (.node .empty ⟨149, 492197, (some ⟨(-82078), (-325381), (-53918), 154835⟩)⟩ .empty) ⟨155, 496069, (some ⟨(-75039), (-330681), (-58644), 158842⟩)⟩ (.node .empty ⟨161, 500132, (some ⟨(-67997), (-335603), (-63264), 162573⟩)⟩ .empty)))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨173, 508705, (some ⟨(-53918), (-343514), (-72120), 168737⟩)⟩ .empty) ⟨178, 512428, (some ⟨(-48183), (-344715), (-75409), 169874⟩)⟩ (.node .empty ⟨182, 515483, (some ⟨(-42628), (-347910), (-79437), 173217⟩)⟩ .empty)) ⟨186, 518593, (some ⟨(-38178), (-348564), (-81858), 173882⟩)⟩ (.node (.node .empty ⟨190, 521763, (some ⟨(-33603), (-349306), (-84449), 174787⟩)⟩ .empty) ⟨193, 524176, (some ⟨(-30356), (-348194), (-86062), 174344⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨168, 505075, (some ⟨(-59916), (-341463), (-68420), 166864⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨168, 505075, (some ⟨(-59916), (-341463), (-68420), 166864⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨199, 529064, (some ⟨(-24255), (-345128), (-88791), 172748⟩)⟩ .empty) ⟨202, 531534, (some ⟨(-21089), (-343990), (-90354), 172392⟩)⟩ (.node .empty ⟨204, 533194, (some ⟨(-19386), (-342564), (-90846), 171376⟩)⟩ .empty)) ⟨206, 534898, (some ⟨(-17676), (-341359), (-91361), 170510⟩)⟩ (.node (.node .empty ⟨208, 536577, (some ⟨(-15774), (-340370), (-92148), 170004⟩)⟩ .empty) ⟨210, 538261, (some ⟨(-13818), (-338822), (-93002), 169304⟩)⟩ (.node .empty ⟨212, 539934, (some ⟨(-12265), (-335845), (-93315), 167475⟩)⟩ .empty)))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨216, 543283, (some ⟨(-9454), (-328692), (-93616), 163078⟩)⟩ .empty) ⟨218, 544983, (some ⟨(-7858), (-325653), (-94072), 161454⟩)⟩ (.node .empty ⟨220, 546704, (some ⟨(-6414), (-324404), (-94328), 160505⟩)⟩ .empty)) ⟨222, 548407, (some ⟨(-4931), (-321064), (-94675), 158706⟩)⟩ (.node (.node .empty ⟨224, 550096, (some ⟨(-4370), (-316672), (-93798), 155388⟩)⟩ .empty) ⟨226, 551885, (some ⟨(-1929), (-314793), (-95497), 155509⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨214, 541593, (some ⟨(-11002), (-332389), (-93260), 165135⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨214, 541593, (some ⟨(-11002), (-332389), (-93260), 165135⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨196, 526616, (some ⟨(-27268), (-346825), (-87473), 173644⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨196, 526616, (some ⟨(-27268), (-346825), (-87473), 173644⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨230, 555381, (some ⟨876, (-313348), (-95982), 154227⟩)⟩ .empty) ⟨232, 557047, (some ⟨2316, (-310707), (-96363), 152919⟩)⟩ (.node .empty ⟨234, 558807, (some ⟨2938, (-306691), (-95669), 150093⟩)⟩ .empty)) ⟨236, 560714, (some ⟨2316, (-297173), (-93543), 143737⟩)⟩ (.node (.node .empty ⟨239, 563273, (some ⟨2634, (-287899), (-91968), 137832⟩)⟩ .empty) ⟨241, 564976, (some ⟨2326, (-281457), (-90246), 133239⟩)⟩ (.node .empty ⟨243, 566621, (some ⟨1553, (-272599), (-88096), 127352⟩)⟩ .empty)))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨247, 569588, (some ⟨836, (-259983), (-84755), 118605⟩)⟩ .empty) ⟨249, 571056, (some ⟨755, (-254485), (-83486), 114971⟩)⟩ (.node .empty ⟨251, 572617, (some ⟨(-153), (-246668), (-81265), 109623⟩)⟩ .empty)) ⟨253, 574202, (some ⟨(-2327), (-233477), (-77810), 101206⟩)⟩ (.node (.node .empty ⟨255, 575708, (some ⟨(-3997), (-225324), (-74673), 95019⟩)⟩ .empty) ⟨257, 577182, (some ⟨(-5502), (-217932), (-71765), 89369⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨245, 568063, (some ⟨716, (-264845), (-85827), 121848⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨245, 568063, (some ⟨716, (-264845), (-85827), 121848⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨261, 580125, (some ⟨(-7855), (-201242), (-67287), 78779⟩)⟩ .empty) ⟨263, 581526, (some ⟨(-10751), (-191759), (-62765), 71045⟩)⟩ (.node .empty ⟨265, 582767, (some ⟨(-11437), (-188255), (-60743), 67730⟩)⟩ .empty)) ⟨268, 584711, (some ⟨(-11203), (-186535), (-59057), 65228⟩)⟩ (.node (.node .empty ⟨271, 586539, (some ⟨(-11342), (-182475), (-57085), 61681⟩)⟩ .empty) ⟨275, 589346, (some ⟨(-25185), (-129203), (-41518), 29294⟩)⟩ (.node .empty ⟨280, 592227, (some ⟨(-29438), (-107772), (-35668), 16645⟩)⟩ .empty)))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨300, 603555, (some ⟨(-30818), (-86431), (-27432), 1510⟩)⟩ .empty) ⟨321, 611995, (some ⟨(-26057), (-79820), (-27124), 1⟩)⟩ (.node .empty ⟨359, 621793, (some ⟨(-34498), (-48609), (-9871), (-22278)⟩)⟩ .empty)) ⟨465, 633999, (some ⟨(-39756), (-72600), 0, 0⟩)⟩ (.node (.node .empty ⟨535, 637579, (some ⟨(-20197), (-90892), (-10497), 9564⟩)⟩ .empty) ⟨594, 645477, (some ⟨2205, (-97941), (-21475), 14639⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨288, 596973, (some ⟨(-33333), (-85255), (-29685), 3619⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨288, 596973, (some ⟨(-33333), (-85255), (-29685), 3619⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨259, 578695, (some ⟨(-6126), (-210718), (-70169), 85044⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨259, 578695, (some ⟨(-6126), (-210718), (-70169), 85044⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨228, 553657, (some ⟨(-365), (-313529), (-95985), 154845⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨228, 553657, (some ⟨(-365), (-313529), (-95985), 154845⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨122, 476754, (some ⟨(-112952), (-293389), (-31420), 130722⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨122, 476754, (some ⟨(-112952), (-293389), (-31420), 130722⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-63), 408958, (some ⟨(-151052), (-93234), (-15238), 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-63), 408958, (some ⟨(-151052), (-93234), (-15238), 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4lll : Staircase := (.node (.node (.node (.node .empty ⟨(-610), (-38653), (some ⟨(-121027), (-47221), 3690, 0⟩)⟩ .empty) ⟨(-486), 11359, (some ⟨(-103791), (-165808), (-15717), 70956⟩)⟩ .empty) ⟨(-413), 54990, (some ⟨(-85398), (-185038), (-61466), 112365⟩)⟩ (.node .empty ⟨(-367), 102221, (some ⟨(-76403), (-178250), (-92827), 127408⟩)⟩ .empty)) ⟨(-336), 133961, (some ⟨(-94198), (-140942), (-85092), 99424⟩)⟩ (.node (.node .empty ⟨(-313), 158918, (some ⟨(-117515), (-112188), (-63464), 65757⟩)⟩ .empty) ⟨(-296), 174041, (some ⟨(-139642), (-82146), (-37460), 28743⟩)⟩ (.node .empty ⟨(-282), 184792, (some ⟨(-154543), (-53287), (-18939), 0⟩)⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-262), 201900, (some ⟨(-153249), (-55536), (-19459), 0⟩)⟩ .empty) ⟨(-254), 208503, (some ⟨(-152474), (-57578), (-19284), 0⟩)⟩ (.node .empty ⟨(-247), 214709, (some ⟨(-151598), (-58459), (-19452), 0⟩)⟩ .empty)) ⟨(-242), 219038, (some ⟨(-150953), (-58195), (-19862), 0⟩)⟩ (.node (.node .empty ⟨(-237), 223380, (some ⟨(-150298), (-58164), (-20186), 0⟩)⟩ .empty) ⟨(-233), 226857, (some ⟨(-149747), (-58265), (-20401), 0⟩)⟩ (.node .empty ⟨(-229), 229324, (some ⟨(-157267), (-41077), (-13498), (-11899)⟩)⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-271), 194388, (some ⟨(-153969), (-54670), (-19169), 0⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-271), 194388, (some ⟨(-153969), (-54670), (-19169), 0⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-223), 234296, (some ⟨(-157231), (-40482), (-13016), (-12798)⟩)⟩ .empty) ⟨(-220), 236169, (some ⟨(-164929), (-24735), (-5794), (-24246)⟩)⟩ (.node .empty ⟨(-218), 237676, (some ⟨(-165473), (-24165), (-4842), (-25385)⟩)⟩ .empty)) ⟨(-216), 239203, (some ⟨(-165648), (-23978), (-4404), (-25924)⟩)⟩ (.node (.node .empty ⟨(-214), 240824, (some ⟨(-167329), (-20271), (-2908), (-28422)⟩)⟩ .empty) ⟨(-212), 242329, (some ⟨(-168617), (-17912), (-1485), (-30479)⟩)⟩ (.node .empty ⟨(-210), 243751, (some ⟨(-169016), (-18718), 0, (-31766)⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-207), 246082, (some ⟨(-167547), (-28055), 0, (-27505)⟩)⟩ .empty) ⟨(-206), 246817, (some ⟨(-167128), (-33185), 0, (-24701)⟩)⟩ (.node .empty ⟨(-205), 247542, (some ⟨(-166487), (-38737), 0, (-21889)⟩)⟩ .empty)) ⟨(-204), 248271, (some ⟨(-166406), (-38361), 0, (-22140)⟩)⟩ (.node (.node .empty ⟨(-203), 248983, (some ⟨(-166348), (-38845), 0, (-21820)⟩)⟩ .empty) ⟨(-202), 249704, (some ⟨(-166241), (-39397), 0, (-21515)⟩)⟩ (.node .empty ⟨(-201), 250431, (some ⟨(-166093), (-40646), 0, (-20819)⟩)⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-208), 245317, (some ⟨(-168611), (-19665), 0, (-31578)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-208), 245317, (some ⟨(-168611), (-19665), 0, (-31578)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-226), 231843, (some ⟨(-157496), (-40885), (-12718), (-12839)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-226), 231843, (some ⟨(-157496), (-40885), (-12718), (-12839)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node (.node .empty ⟨(-199), 251776, (some ⟨(-165258), (-62599), 0, (-7790)⟩)⟩ .empty) ⟨(-198), 252420, (some ⟨(-164954), (-66194), 0, (-5794)⟩)⟩ .empty) ⟨(-197), 253070, (some ⟨(-164798), (-67426), 0, (-5108)⟩)⟩ (.node .empty ⟨(-196), 253714, (some ⟨(-164717), (-68723), 0, (-4292)⟩)⟩ .empty)) ⟨(-195), 254346, (some ⟨(-164583), (-70120), 0, (-3476)⟩)⟩ (.node (.node .empty ⟨(-194), 254976, (some ⟨(-164458), (-71084), 0, (-2922)⟩)⟩ .empty) ⟨(-193), 255598, (some ⟨(-164421), (-72712), 0, (-1844)⟩)⟩ (.node .empty ⟨(-192), 256219, (some ⟨(-164460), (-75411), 0, 0⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-188), 258788, (some ⟨(-164173), (-75418), 0, 0⟩)⟩ .empty) ⟨(-186), 260084, (some ⟨(-163951), (-75574), 0, 0⟩)⟩ (.node .empty ⟨(-184), 261365, (some ⟨(-163729), (-75736), 0, 0⟩)⟩ .empty)) ⟨(-182), 262665, (some ⟨(-163252), (-76322), 0, 0⟩)⟩ (.node (.node .empty ⟨(-180), 263898, (some ⟨(-163214), (-76171), 0, 0⟩)⟩ .empty) ⟨(-178), 265175, (some ⟨(-164287), (-76440), 980, 0⟩)⟩ (.node .empty ⟨(-175), 267154, (some ⟨(-173555), (-77686), 8303, 0⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-190), 257520, (some ⟨(-164184), (-75653), 0, 0⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-190), 257520, (some ⟨(-164184), (-75653), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-168), 271455, (some ⟨(-177449), (-85326), 14606, 0⟩)⟩ .empty) ⟨(-163), 273896, (some ⟨(-175900), (-85990), 13856, 0⟩)⟩ (.node .empty ⟨(-156), 277433, (some ⟨(-173021), (-91586), 12799, 2348⟩)⟩ .empty)) ⟨(-143), 282669, (some ⟨(-180944), (-137709), 18554, 30236⟩)⟩ (.node (.node .empty ⟨(-111), 290935, (some ⟨(-165350), (-212736), 7374, 76752⟩)⟩ .empty) ⟨(-69), 307397, (some ⟨(-155475), (-225008), (-6749), 92625⟩)⟩ (.node .empty ⟨(-28), 331688, (some ⟨(-117899), (-241589), (-39940), 112529⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨39, 392172, (some ⟨(-66884), (-252925), (-77840), 128553⟩)⟩ .empty) ⟨68, 419708, (some ⟨(-62490), (-210456), (-72169), 98741⟩)⟩ (.node .empty ⟨98, 443089, (some ⟨(-84415), (-118800), (-35612), 27382⟩)⟩ .empty)) ⟨132, 469370, (some ⟨(-87410), (-78040), (-22920), 0⟩)⟩ (.node (.node .empty ⟨174, 494795, (some ⟨(-83492), (-62531), (-14495), (-14147)⟩)⟩ .empty) ⟨272, 525826, (some ⟨(-75695), (-90439), 901, 0⟩)⟩ (.node .empty ⟨351, 541253, (some ⟨(-62823), (-133180), (-9609), 33686⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨8, 362599, (some ⟨(-87157), (-264280), (-65297), 132895⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨8, 362599, (some ⟨(-87157), (-264280), (-65297), 132895⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-172), 269132, (some ⟨(-175748), (-82532), 12093, 0⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-172), 269132, (some ⟨(-175748), (-82532), 12093, 0⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-200), 251121, (some ⟨(-165798), (-51291), 0, (-14369)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-200), 251121, (some ⟨(-165798), (-51291), 0, (-14369)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box014
