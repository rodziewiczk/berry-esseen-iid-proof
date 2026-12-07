module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box024
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨5000,7500,13000,14000⟩
def d : ℤ := 48
def c : ℤ := 40970
def checker1 := pointPass box start 0 9 c d
def g1llll : Staircase := (.node (.node (.node (.node .empty ⟨(-194), (-50858), (some ⟨4590, (-12772), (-5301), (-30354)⟩)⟩ .empty) ⟨(-175), (-49989), (some ⟨6153, (-16877), (-7242), (-26720)⟩)⟩ .empty) ⟨(-158), (-48671), (some ⟨8657, (-23744), (-10189), (-20922)⟩)⟩ (.node .empty ⟨(-148), (-47534), (some ⟨10628, (-28739), (-12762), (-16301)⟩)⟩ .empty)) ⟨(-142), (-46670), (some ⟨12235, (-33085), (-14691), (-12570)⟩)⟩ (.node (.node .empty ⟨(-137), (-45810), (some ⟨13604, (-36277), (-16660), (-9311)⟩)⟩ .empty) ⟨(-133), (-45011), (some ⟨15061, (-40164), (-18445), (-5919)⟩)⟩ (.node .empty ⟨(-130), (-44327), (some ⟨16296, (-43455), (-19956), (-3047)⟩)⟩ .empty)))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node (.node .empty ⟨(-125), (-42985), (some ⟨18268, (-44393), (-23329), 0⟩)⟩ .empty) ⟨(-123), (-42235), (some ⟨18530, (-41859), (-24927), 94⟩)⟩ .empty) ⟨(-121), (-41363), (some ⟨19129, (-42707), (-26358), 1818⟩)⟩ (.node .empty ⟨(-119), (-40425), (some ⟨20252, (-45213), (-27904), 4328⟩)⟩ .empty)) ⟨(-117), (-39411), (some ⟨21464, (-47920), (-29575), 7040⟩)⟩ (.node (.node .empty ⟨(-115), (-38317), (some ⟨22220, (-49041), (-31352), 9209⟩)⟩ .empty) ⟨(-113), (-37131), (some ⟨23603, (-52091), (-33302), 12331⟩)⟩ (.node .empty ⟨(-111), (-35847), (some ⟨25103, (-55404), (-35420), 15720⟩)⟩ .empty)))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-127), (-43582), (some ⟨17840, (-46914), (-21735), 0⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-127), (-43582), (some ⟨17840, (-46914), (-21735), 0⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-107), (-32933), (some ⟨27950, (-60294), (-40248), 22194⟩)⟩ .empty) ⟨(-105), (-31283), (some ⟨29038, (-61948), (-42869), 25395⟩)⟩ .empty) ⟨(-103), (-29482), (some ⟨31045, (-66228), (-45831), 29981⟩)⟩ (.node .empty ⟨(-101), (-27506), (some ⟨33243, (-70918), (-49076), 35004⟩)⟩ .empty)) ⟨(-99), (-25351), (some ⟨34603, (-73004), (-52451), 39112⟩)⟩ (.node (.node .empty ⟨(-97), (-22986), (some ⟨36071, (-75279), (-56124), 43587⟩)⟩ .empty) ⟨(-94), (-18984), (some ⟨40272, (-84045), (-62660), 53434⟩)⟩ (.node .empty ⟨(-92), (-15974), (some ⟨42050, (-86809), (-67268), 59017⟩)⟩ .empty)))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-88), (-8965), (some ⟨45976, (-92916), (-77837), 71740⟩)⟩ .empty) ⟨(-86), (-4891), (some ⟨48442, (-95891), (-84051), 78721⟩)⟩ (.node .empty ⟨(-84), (-353), (some ⟨52633, (-104187), (-91322), 89076⟩)⟩ .empty)) ⟨(-82), 4701, (some ⟨53161, (-103105), (-98083), 95273⟩)⟩ (.node (.node .empty ⟨(-80), 10345, (some ⟨58328, (-111990), (-107158), 107321⟩)⟩ .empty) ⟨(-79), 13412, (some ⟨58557, (-111311), (-111154), 110980⟩)⟩ (.node .empty ⟨(-78), 16651, (some ⟨58836, (-110750), (-115360), 114896⟩)⟩ .empty)))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-90), (-12655), (some ⟨43983, (-89837), (-72319), 65138⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-90), (-12655), (some ⟨43983, (-89837), (-72319), 65138⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-109), (-34451), (some ⟨26024, (-56779), (-37653), 18435⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-109), (-34451), (some ⟨26024, (-56779), (-37653), 18435⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-76), 23733, (some ⟨61747, (-115095), (-125335), 126371⟩)⟩ .empty) ⟨(-75), 27586, (some ⟨61981, (-114427), (-130206), 130910⟩)⟩ .empty) ⟨(-74), 31679, (some ⟨64969, (-119943), (-136483), 139196⟩)⟩ (.node .empty ⟨(-73), 36022, (some ⟨65081, (-118999), (-141848), 144124⟩)⟩ .empty)) ⟨(-72), 40617, (some ⟨65258, (-118203), (-147522), 149419⟩)⟩ (.node (.node .empty ⟨(-71), 45513, (some ⟨65253, (-117083), (-153416), 154816⟩)⟩ .empty) ⟨(-70), 50697, (some ⟨65615, (-115584), (-159792), 160253⟩)⟩ (.node .empty ⟨(-69), 56219, (some ⟨65467, (-114271), (-166280), 166183⟩)⟩ .empty)))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-67), 68308, (some ⟨65369, (-111065), (-180452), 178747⟩)⟩ .empty) ⟨(-66), 74924, (some ⟨65142, (-109713), (-188074), 185810⟩)⟩ .empty) ⟨(-65), 81963, (some ⟨60988, (-100946), (-194032), 188523⟩)⟩ (.node .empty ⟨(-64), 89451, (some ⟨60315, (-98973), (-202285), 196009⟩)⟩ .empty)) ⟨(-63), 97407, (some ⟨59731, (-97189), (-211100), 204125⟩)⟩ (.node (.node .empty ⟨(-62), 105862, (some ⟨55206, (-87604), (-218112), 207436⟩)⟩ .empty) ⟨(-61), 114850, (some ⟨50323, (-78557), (-225413), 211492⟩)⟩ (.node .empty ⟨(-60), 124401, (some ⟨45446, (-69251), (-233169), 215772⟩)⟩ .empty)))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-68), 62072, (some ⟨65395, (-113121), (-173170), 172576⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-68), 62072, (some ⟨65395, (-113121), (-173170), 172576⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-58), 145320, (some ⟨35134, (-51890), (-250056), 226598⟩)⟩ .empty) ⟨(-57), 156754, (some ⟨26529, (-38011), (-257034), 228721⟩)⟩ .empty) ⟨(-56), 168882, (some ⟨18740, (-26073), (-265136), 232732⟩)⟩ (.node .empty ⟨(-55), 181764, (some ⟨11501, (-15550), (-274277), 238349⟩)⟩ .empty)) ⟨(-54), 195453, (some ⟨3916, (-5114), (-283887), 244550⟩)⟩ (.node (.node .empty ⟨(-53), 210066, (some ⟨0, 0, (-297137), 256167⟩)⟩ .empty) ⟨(-52), 225792, (some ⟨0, 0, (-314611), 273641⟩)⟩ (.node .empty ⟨(-51), 242777, (some ⟨0, 0, (-333483), 292513⟩)⟩ .empty)))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-49), 281049, (some ⟨0, 0, (-376007), 335037⟩)⟩ .empty) ⟨(-48), 302642, (some ⟨0, 0, (-400000), 359030⟩)⟩ (.node .empty ⟨(-47), 326114, (some ⟨0, 0, (-426079), 385109⟩)⟩ .empty)) ⟨(-46), 351670, (some ⟨0, 0, (-454475), 413505⟩)⟩ (.node (.node .empty ⟨(-45), 369363, (some ⟨(-389132), 183121, (-40970), 0⟩)⟩ .empty) ⟨(-44), 381456, none⟩ (.node .empty ⟨(-43), 390563, none⟩ .empty)))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-50), 261148, (some ⟨0, 0, (-353894), 312924⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-50), 261148, (some ⟨0, 0, (-353894), 312924⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-59), 134546, (some ⟨40319, (-60479), (-241343), 220872⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-59), 134546, (some ⟨40319, (-60479), (-241343), 220872⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-77), 20090, (some ⟨61569, (-115895), (-120719), 122137⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-77), 20090, (some ⟨61569, (-115895), (-120719), 122137⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node (.node .empty ⟨(-41), 409274, none⟩ .empty) ⟨(-40), 418871, none⟩ .empty) ⟨(-39), 428622, none⟩ (.node .empty ⟨(-38), 438522, none⟩ .empty)) ⟨(-37), 448564, none⟩ (.node (.node .empty ⟨(-36), 458739, none⟩ .empty) ⟨(-35), 469040, none⟩ (.node .empty ⟨(-34), 479456, none⟩ .empty)))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-32), 500586, none⟩ .empty) ⟨(-31), 506123, (some ⟨(-473453), (-28202), 38620, 1⟩)⟩ .empty) ⟨(-30), 510984, (some ⟨(-437313), (-179611), 59089, 38944⟩)⟩ (.node .empty ⟨(-29), 514429, (some ⟨(-427019), (-203014), 58658, 45293⟩)⟩ .empty)) ⟨(-28), 517230, (some ⟨(-415250), (-246471), 59496, 61391⟩)⟩ (.node (.node .empty ⟨(-27), 519553, (some ⟨(-405975), (-278688), 58706, 74660⟩)⟩ .empty) ⟨(-26), 521536, (some ⟨(-394865), (-302953), 55850, 84792⟩)⟩ (.node .empty ⟨(-25), 523283, (some ⟨(-384709), (-322439), 52514, 93433⟩)⟩ .empty)))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-33), 489976, none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-33), 489976, none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-21), 528927, (some ⟨(-359763), (-381529), 41531, 124314⟩)⟩ .empty) ⟨(-17), 533649, (some ⟨(-339479), (-422771), 29942, 148759⟩)⟩ .empty) ⟨(-13), 538236, (some ⟨(-321793), (-455847), 18706, 169701⟩)⟩ (.node .empty ⟨(-9), 543079, (some ⟨(-303978), (-487792), 6660, 190862⟩)⟩ .empty)) ⟨(-5), 548666, (some ⟨(-292852), (-514728), 0, 206138⟩)⟩ (.node (.node .empty ⟨(-2), 554201, (some ⟨(-291487), (-537363), 0, 216282⟩)⟩ .empty) ⟨1, 561396, (some ⟨(-288863), (-560462), 0, 225427⟩)⟩ (.node .empty ⟨3, 567285, (some ⟨(-286117), (-579543), (-750), 233658⟩)⟩ .empty)))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨7, 580793, (some ⟨(-252262), (-604549), (-17307), 246562⟩)⟩ .empty) ⟨9, 588259, (some ⟨(-235536), (-621918), (-25878), 256340⟩)⟩ (.node .empty ⟨10, 592162, (some ⟨(-225625), (-632215), (-31408), 262927⟩)⟩ .empty)) ⟨11, 596170, (some ⟨(-215437), (-633151), (-35455), 262609⟩)⟩ (.node (.node .empty ⟨12, 600305, (some ⟨(-205257), (-634147), (-39439), 262390⟩)⟩ .empty) ⟨13, 604549, (some ⟨(-197367), (-642501), (-43009), 266591⟩)⟩ (.node .empty ⟨14, 608901, (some ⟨(-184375), (-646110), (-49368), 269596⟩)⟩ .empty)))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨5, 573802, (some ⟨(-270989), (-594776), (-8429), 241729⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨5, 573802, (some ⟨(-270989), (-594776), (-8429), 241729⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-23), 526293, (some ⟨(-373300), (-355909), 47977, 110544⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-23), 526293, (some ⟨(-373300), (-355909), 47977, 110544⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node (.node .empty ⟨16, 617902, (some ⟨(-162886), (-658466), (-59597), 277349⟩)⟩ .empty) ⟨17, 622544, (some ⟨(-152441), (-659685), (-63525), 277559⟩)⟩ .empty) ⟨18, 627282, (some ⟨(-142008), (-660920), (-67397), 277830⟩)⟩ (.node .empty ⟨19, 632109, (some ⟨(-129982), (-654497), (-71115), 273765⟩)⟩ .empty)) ⟨20, 637015, (some ⟨(-119683), (-655722), (-74817), 274157⟩)⟩ (.node (.node .empty ⟨21, 641992, (some ⟨(-108028), (-649322), (-78239), 270284⟩)⟩ .empty) ⟨22, 647033, (some ⟨(-94719), (-652968), (-84711), 274260⟩)⟩ (.node .empty ⟨23, 652111, (some ⟨(-82353), (-639160), (-87476), 266422⟩)⟩ .empty)))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨25, 662388, (some ⟨(-57614), (-629126), (-96172), 263071⟩)⟩ .empty) ⟨26, 667546, (some ⟨(-46487), (-616012), (-98254), 255956⟩)⟩ (.node .empty ⟨27, 672712, (some ⟨(-35823), (-603289), (-100115), 249167⟩)⟩ .empty)) ⟨28, 677848, (some ⟨(-25181), (-584470), (-101116), 239167⟩)⟩ (.node (.node .empty ⟨29, 682941, (some ⟨(-15177), (-566486), (-101876), 229753⟩)⟩ .empty) ⟨30, 687988, (some ⟨(-5772), (-549341), (-102426), 220907⟩)⟩ (.node .empty ⟨31, 692949, (some ⟨3180, (-527407), (-102078), 209617⟩)⟩ .empty)))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨24, 657241, (some ⟨(-71434), (-632986), (-90417), 262973⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨24, 657241, (some ⟨(-71434), (-632986), (-90417), 262973⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node (.node .empty ⟨33, 702504, (some ⟨21612, (-479302), (-102074), 187247⟩)⟩ .empty) ⟨34, 707066, (some ⟨28153, (-452617), (-99798), 173771⟩)⟩ .empty) ⟨35, 711446, (some ⟨36160, (-425482), (-99192), 162099⟩)⟩ (.node .empty ⟨36, 715626, (some ⟨40400, (-392515), (-94809), 145511⟩)⟩ .empty)) ⟨37, 719548, (some ⟨43631, (-360217), (-90039), 129415⟩)⟩ (.node (.node .empty ⟨38, 723226, (some ⟨45648, (-326492), (-84470), 112722⟩)⟩ .empty) ⟨39, 726622, (some ⟨46548, (-292863), (-78395), 96215⟩)⟩ (.node .empty ⟨40, 729727, (some ⟨45944, (-256815), (-71229), 78627⟩)⟩ .empty)))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨42, 734921, (some ⟨42415, (-187330), (-56829), 46198⟩)⟩ .empty) ⟨43, 737191, (some ⟨45955, (-189666), (-58104), 47788⟩)⟩ (.node .empty ⟨44, 739505, (some ⟨49564, (-192047), (-59404), 49410⟩)⟩ .empty)) ⟨45, 741865, (some ⟨53244, (-194475), (-60729), 51063⟩)⟩ (.node (.node .empty ⟨46, 743343, (some ⟨25085, (-85070), (-27314), 0⟩)⟩ .empty) ⟨47, 744351, (some ⟨26524, (-82519), (-27769), 0⟩)⟩ (.node .empty ⟨48, 745319, (some ⟨27736, (-81006), (-28047), 1⟩)⟩ .empty)))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨41, 732490, (some ⟨44386, (-222667), (-63933), 62131⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨41, 732490, (some ⟨44386, (-222667), (-63933), 62131⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨32, 697788, (some ⟨14225, (-503300), (-103544), 199431⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨32, 697788, (some ⟨14225, (-503300), (-103544), 199431⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨15, 613349, (some ⟨(-176135), (-654759), (-53094), 274045⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨15, 613349, (some ⟨(-176135), (-654759), (-53094), 274045⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-42), 399837, none⟩ g1r
private theorem g1_point : checker1 ⟨(-42), 399837, none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 9 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-225), (-100839), (some ⟨4369, (-11588), (-5396), (-30787)⟩)⟩ .empty) ⟨(-198), (-99497), (some ⟨3630, (-11211), (-6181), (-30055)⟩)⟩ .empty) ⟨(-184), (-97157), (some ⟨4315, (-14664), (-8419), (-26286)⟩)⟩ (.node (.node .empty ⟨(-176), (-95572), (some ⟨4820, (-17166), (-10219), (-23376)⟩)⟩ .empty) ⟨(-170), (-94658), (some ⟨5351, (-19310), (-11975), (-20741)⟩)⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-162), (-92493), (some ⟨6408, (-24188), (-14894), (-15688)⟩)⟩ .empty) ⟨(-159), (-91358), (some ⟨6924, (-26521), (-16237), (-13326)⟩)⟩ .empty) ⟨(-156), (-90169), (some ⟨6457, (-24925), (-17716), (-12526)⟩)⟩ (.node (.node .empty ⟨(-153), (-88542), (some ⟨5854, (-23457), (-19301), (-11535)⟩)⟩ .empty) ⟨(-151), (-87333), (some ⟨5985, (-24863), (-20477), (-9715)⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-166), (-93694), (some ⟨5952, (-22055), (-13321), (-18196)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-166), (-93694), (some ⟨5952, (-22055), (-13321), (-18196)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-146), (-83873), (some ⟨6365, (-28869), (-23869), (-4487)⟩)⟩ .empty) ⟨(-143), (-81459), (some ⟨5963, (-28490), (-26217), (-2336)⟩)⟩ .empty) ⟨(-140), (-78710), (some ⟨5384, (-27913), (-28802), 0⟩)⟩ (.node (.node .empty ⟨(-138), (-76609), (some ⟨4220, (-24127), (-30602), 0⟩)⟩ .empty) ⟨(-136), (-74247), (some ⟨2520, (-20015), (-32333), 0⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-131), (-67193), (some ⟨640, (-18849), (-37893), 5263⟩)⟩ .empty) ⟨(-128), (-62125), (some ⟨10, (-20073), (-42041), 10054⟩)⟩ .empty) ⟨(-125), (-56045), (some ⟨(-1809), (-18428), (-46411), 13900⟩)⟩ (.node (.node .empty ⟨(-122), (-48869), (some ⟨(-4135), (-16342), (-51269), 18148⟩)⟩ .empty) ⟨(-120), (-43766), (some ⟨(-6074), (-13181), (-54787), 20319⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-134), (-71604), (some ⟨2010, (-20190), (-34472), 2296⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-134), (-71604), (some ⟨2010, (-20190), (-34472), 2296⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-149), (-86023), (some ⟨6086, (-26213), (-21747), (-7821)⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-149), (-86023), (some ⟨6086, (-26213), (-21747), (-7821)⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-116), (-32261), (some ⟨(-10009), (-10248), (-62987), 27854⟩)⟩ .empty) ⟨(-114), (-25888), (some ⟨(-13035), (-5998), (-67297), 30552⟩)⟩ .empty) ⟨(-112), (-18889), (some ⟨(-18121), 1450, (-71060), 31689⟩)⟩ (.node (.node .empty ⟨(-110), (-11253), (some ⟨(-21973), 5883, (-76007), 35183⟩)⟩ .empty) ⟨(-108), (-3019), (some ⟨(-24726), 7251, (-82334), 41364⟩)⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-104), 16681, (some ⟨(-31539), 10350, (-97155), 56185⟩)⟩ .empty) ⟨(-102), 28775, (some ⟨(-35122), 11835, (-106151), 65181⟩)⟩ .empty) ⟨(-101), 35378, (some ⟨(-36861), 12457, (-111194), 70224⟩)⟩ (.node (.node .empty ⟨(-100), 42319, (some ⟨(-39752), 14176, (-115780), 74810⟩)⟩ .empty) ⟨(-99), 49735, (some ⟨(-41863), 15048, (-121326), 80356⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-106), 6040, (some ⟨(-27979), 8707, (-89338), 48368⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-106), 6040, (some ⟨(-27979), 8707, (-89338), 48368⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-97), 65756, (some ⟨(-47233), 17815, (-132846), 91876⟩)⟩ .empty) ⟨(-96), 74373, (some ⟨(-50306), 19512, (-139004), 98034⟩)⟩ .empty) ⟨(-95), 83416, (some ⟨(-52698), 20328, (-146308), 105338⟩)⟩ (.node (.node .empty ⟨(-94), 93027, (some ⟨(-56795), 23067, (-152648), 111678⟩)⟩ .empty) ⟨(-93), 103091, (some ⟨(-59998), 24605, (-160447), 119477⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-91), 119092, (some ⟨(-184474), 82367, (-40970), 0⟩)⟩ .empty) ⟨(-90), 125362, (some ⟨(-190288), 83456, (-40970), 0⟩)⟩ .empty) ⟨(-89), 132484, (some ⟨(-205955), 88924, (-28524), (-12446)⟩)⟩ (.node .empty ⟨(-88), 138419, (some ⟨(-213466), 92164, (-26256), (-14714)⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-92), 111461, (some ⟨(-104381), 45934, (-122007), 81037⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-92), 111461, (some ⟨(-104381), 45934, (-122007), 81037⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-98), 57548, (some ⟨(-44518), 16430, (-126882), 85912⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-98), 57548, (some ⟨(-44518), 16430, (-126882), 85912⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-118), (-38288), (some ⟨(-8686), (-9145), (-58372), 22332⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-118), (-38288), (some ⟨(-8686), (-9145), (-58372), 22332⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-86), 148605, (some ⟨(-240410), 103756, (-5816), (-35154)⟩)⟩ .empty) ⟨(-85), 154035, (some ⟨(-246627), 106954, (-4620), (-36350)⟩)⟩ .empty) ⟨(-84), 159481, (some ⟨(-251214), 107012, (-4782), (-36188)⟩)⟩ (.node (.node .empty ⟨(-83), 165077, (some ⟨(-257068), 109188, (-3937), (-37033)⟩)⟩ .empty) ⟨(-82), 170669, (some ⟨(-263282), 111798, (-2811), (-38159)⟩)⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-80), 181810, (some ⟨(-276158), 117172, (-194), (-40776)⟩)⟩ .empty) ⟨(-79), 187632, (some ⟨(-281281), 117541, 0, (-40970)⟩)⟩ .empty) ⟨(-78), 193543, (some ⟨(-286179), 117541, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-77), 199556, (some ⟨(-291076), 117541, 0, (-40970)⟩)⟩ .empty) ⟨(-76), 205671, (some ⟨(-295974), 117541, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-81), 176236, (some ⟨(-269638), 114449, (-1573), (-39397)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-81), 176236, (some ⟨(-269638), 114449, (-1573), (-39397)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-74), 218208, (some ⟨(-305769), 117541, 0, (-40970)⟩)⟩ .empty) ⟨(-73), 224629, (some ⟨(-310667), 117541, 0, (-40970)⟩)⟩ .empty) ⟨(-72), 231152, (some ⟨(-315564), 117541, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-71), 237778, (some ⟨(-320462), 117541, 0, (-40970)⟩)⟩ .empty) ⟨(-70), 244504, (some ⟨(-325359), 117541, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-68), 258366, (some ⟨(-333489), 115109, 0, (-40970)⟩)⟩ .empty) ⟨(-67), 265431, (some ⟨(-336726), 113031, 0, (-40970)⟩)⟩ .empty) ⟨(-66), 272718, (some ⟨(-336658), 93446, 3691, (-37279)⟩)⟩ (.node (.node .empty ⟨(-65), 278918, (some ⟨(-325655), 0, 23754, (-17216)⟩)⟩ .empty) ⟨(-64), 283474, (some ⟨(-326937), (-12517), 26105, (-13821)⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-69), 251318, (some ⟨(-330075), 117250, 0, (-40970)⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-69), 251318, (some ⟨(-330075), 117250, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-75), 211888, (some ⟨(-300871), 117541, 0, (-40970)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-75), 211888, (some ⟨(-300871), 117541, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-62), 289691, (some ⟨(-315234), (-72998), 34887, 1⟩)⟩ .empty) ⟨(-61), 293019, (some ⟨(-316074), (-74235), 34784, 1⟩)⟩ .empty) ⟨(-60), 296568, (some ⟨(-316381), (-75688), 34516, 0⟩)⟩ (.node (.node .empty ⟨(-59), 300087, (some ⟨(-315269), (-77686), 33787, 0⟩)⟩ .empty) ⟨(-58), 303704, (some ⟨(-315167), (-81044), 33523, 915⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-56), 309231, (some ⟨(-290410), (-156704), 27522, 35499⟩)⟩ .empty) ⟨(-54), 314078, (some ⟨(-277631), (-196620), 22761, 55392⟩)⟩ .empty) ⟨(-52), 317940, (some ⟨(-266205), (-229062), 17189, 72980⟩)⟩ (.node (.node .empty ⟨(-49), 324889, (some ⟨(-250437), (-255297), 7681, 88722⟩)⟩ .empty) ⟨(-46), 331663, (some ⟨(-242741), (-273903), 501, 102159⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-57), 306824, (some ⟨(-293499), (-144137), 28638, 29558⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-57), 306824, (some ⟨(-293499), (-144137), 28638, 29558⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-40), 344345, (some ⟨(-254352), (-288869), 0, 114316⟩)⟩ .empty) ⟨(-37), 353976, (some ⟨(-248143), (-295664), (-6396), 119948⟩)⟩ .empty) ⟨(-34), 364686, (some ⟨(-247881), (-305697), (-9904), 127084⟩)⟩ (.node (.node .empty ⟨(-32), 372350, (some ⟨(-239864), (-312856), (-16903), 133401⟩)⟩ .empty) ⟨(-30), 380741, (some ⟨(-237675), (-313444), (-19297), 133166⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-26), 398913, (some ⟨(-230230), (-320209), (-26200), 136925⟩)⟩ .empty) ⟨(-24), 408722, (some ⟨(-221554), (-319959), (-31967), 137323⟩)⟩ .empty) ⟨(-23), 413776, (some ⟨(-219542), (-317671), (-32803), 135022⟩)⟩ (.node .empty ⟨(-22), 418917, (some ⟨(-220051), (-322877), (-33083), 137222⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-28), 389557, (some ⟨(-232251), (-318715), (-24238), 137109⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-28), 389557, (some ⟨(-232251), (-318715), (-24238), 137109⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-43), 336561, (some ⟨(-248113), (-280834), 0, 108148⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-43), 336561, (some ⟨(-248113), (-280834), 0, 108148⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-63), 286281, (some ⟨(-316817), (-69295), 35195, 0⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-63), 286281, (some ⟨(-316817), (-69295), 35195, 0⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-87), 143440, (some ⟨(-234914), 101700, (-6455), (-34515)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-87), 143440, (some ⟨(-234914), 101700, (-6455), (-34515)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-20), 429379, (some ⟨(-211422), (-323207), (-38446), 137889⟩)⟩ .empty) ⟨(-19), 434692, (some ⟨(-210070), (-320730), (-38400), 134923⟩)⟩ .empty) ⟨(-18), 440052, (some ⟨(-208596), (-318516), (-38369), 132133⟩)⟩ (.node (.node .empty ⟨(-17), 445449, (some ⟨(-207387), (-316206), (-38002), 129069⟩)⟩ .empty) ⟨(-16), 450869, (some ⟨(-206376), (-313862), (-37345), 125790⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-14), 461717, (some ⟨(-198133), (-314695), (-41356), 126119⟩)⟩ .empty) ⟨(-13), 467099, (some ⟨(-197648), (-312195), (-39813), 122127⟩)⟩ .empty) ⟨(-12), 472456, (some ⟨(-196735), (-310159), (-38514), 118558⟩)⟩ (.node (.node .empty ⟨(-11), 477762, (some ⟨(-194857), (-300476), (-36500), 110378⟩)⟩ .empty) ⟨(-10), 483012, (some ⟨(-194137), (-298570), (-34727), 106567⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-15), 456301, (some ⟨(-205411), (-311611), (-36524), 122450⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-15), 456301, (some ⟨(-205411), (-311611), (-36524), 122450⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-8), 493260, (some ⟨(-191375), (-280857), (-29381), 90566⟩)⟩ .empty) ⟨(-7), 498243, (some ⟨(-187701), (-274273), (-28779), 85501⟩)⟩ .empty) ⟨(-6), 503175, (some ⟨(-181567), (-269581), (-30521), 83355⟩)⟩ (.node (.node .empty ⟨(-5), 508117, (some ⟨(-174024), (-266170), (-33747), 83164⟩)⟩ .empty) ⟨(-4), 513057, (some ⟨(-168319), (-261566), (-35305), 81197⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-2), 522028, (some ⟨(-174025), (-230673), (-19448), 52211⟩)⟩ .empty) ⟨(-1), 526276, (some ⟨(-168998), (-221554), (-19298), 47277⟩)⟩ .empty) ⟨0, 530437, (some ⟨(-164353), (-208014), (-18316), 40065⟩)⟩ (.node (.node .empty ⟨1, 534424, (some ⟨(-164781), (-192756), (-12556), 28276⟩)⟩ .empty) ⟨2, 538141, (some ⟨(-165941), (-176264), (-5889), 15458⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-3), 517664, (some ⟨(-173856), (-243924), (-24812), 63511⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-3), 517664, (some ⟨(-173856), (-243924), (-24812), 63511⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-9), 488183, (some ⟨(-192884), (-289591), (-32010), 98410⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-9), 488183, (some ⟨(-192884), (-289591), (-32010), 98410⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨4, 544952, (some ⟨(-157288), (-153433), (-4230), 4597⟩)⟩ .empty) ⟨5, 548193, (some ⟨(-153137), (-146760), (-4075), 1656⟩)⟩ .empty) ⟨6, 551357, (some ⟨(-148569), (-146085), (-4997), 1734⟩)⟩ (.node (.node .empty ⟨7, 554385, (some ⟨(-144516), (-141804), (-5165), 0⟩)⟩ .empty) ⟨8, 557419, (some ⟨(-140170), (-140912), (-5999), 0⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨10, 563347, (some ⟨(-131685), (-138951), (-7638), 0⟩)⟩ .empty) ⟨11, 566211, (some ⟨(-127554), (-137888), (-8441), 0⟩)⟩ .empty) ⟨12, 569038, (some ⟨(-123500), (-136775), (-9234), 0⟩)⟩ (.node (.node .empty ⟨13, 571816, (some ⟨(-119527), (-135615), (-10016), 0⟩)⟩ .empty) ⟨14, 574669, (some ⟨(-116369), (-132034), (-9986), (-1421)⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨9, 560402, (some ⟨(-135892), (-139959), (-6823), 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨9, 560402, (some ⟨(-135892), (-139959), (-6823), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨16, 579654, (some ⟨(-111376), (-122590), (-8944), (-5672)⟩)⟩ .empty) ⟨17, 582419, (some ⟨(-108725), (-119235), (-8772), (-7031)⟩)⟩ .empty) ⟨18, 585106, (some ⟨(-106176), (-116063), (-8602), (-8305)⟩)⟩ (.node (.node .empty ⟨19, 587668, (some ⟨(-103724), (-113059), (-8434), (-9501)⟩)⟩ .empty) ⟨20, 590096, (some ⟨(-101149), (-110710), (-8446), (-10335)⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨22, 593947, (some ⟨(-96257), (-106279), (-8442), (-11895)⟩)⟩ .empty) ⟨23, 596229, (some ⟨(-93930), (-104193), (-8429), (-12625)⟩)⟩ .empty) ⟨24, 598435, (some ⟨(-91450), (-102615), (-8578), (-13062)⟩)⟩ (.node .empty ⟨25, 600644, (some ⟨(-89033), (-101088), (-8720), (-13480)⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨21, 592179, (some ⟨(-98669), (-108436), (-8443), (-11141)⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨21, 592179, (some ⟨(-98669), (-108436), (-8443), (-11141)⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨15, 577393, (some ⟨(-113718), (-127443), (-9546), (-3461)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨15, 577393, (some ⟨(-113718), (-127443), (-9546), (-3461)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨3, 541608, (some ⟨(-161577), (-162402), (-4692), 8731⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨3, 541608, (some ⟨(-161577), (-162402), (-4692), 8731⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨27, 604479, (some ⟨(-83891), (-99596), (-9359), (-13263)⟩)⟩ .empty) ⟨28, 606501, (some ⟨(-82040), (-97992), (-9211), (-13717)⟩)⟩ .empty) ⟨29, 608465, (some ⟨(-79986), (-96816), (-9252), (-13915)⟩)⟩ (.node (.node .empty ⟨30, 610380, (some ⟨(-77980), (-95686), (-9296), (-14101)⟩)⟩ .empty) ⟨31, 612250, (some ⟨(-76019), (-94602), (-9344), (-14275)⟩)⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨33, 615872, (some ⟨(-71676), (-93171), (-9818), (-14130)⟩)⟩ .empty) ⟨34, 617623, (some ⟨(-69406), (-92671), (-10175), (-13903)⟩)⟩ .empty) ⟨35, 619327, (some ⟨(-67441), (-91890), (-10336), (-13913)⟩)⟩ (.node (.node .empty ⟨36, 620992, (some ⟨(-65630), (-91012), (-10415), (-14019)⟩)⟩ .empty) ⟨37, 622625, (some ⟨(-63851), (-90173), (-10498), (-14112)⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨32, 614072, (some ⟨(-73573), (-94204), (-9765), (-13971)⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨32, 614072, (some ⟨(-73573), (-94204), (-9765), (-13971)⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨39, 625788, (some ⟨(-59832), (-89164), (-11086), (-13776)⟩)⟩ .empty) ⟨40, 627147, (some ⟨(-69259), (-105620), (-6365), (-1514)⟩)⟩ .empty) ⟨42, 629670, (some ⟨(-65301), (-106705), (-7548), 0⟩)⟩ (.node (.node .empty ⟨44, 631899, (some ⟨(-62658), (-106504), (-7653), 0⟩)⟩ .empty) ⟨46, 634299, (some ⟨(-59429), (-106253), (-8151), 0⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨50, 639424, (some ⟨(-53689), (-110346), (-9391), 3023⟩)⟩ .empty) ⟨52, 641981, (some ⟨(-53834), (-120624), (-9338), 9483⟩)⟩ .empty) ⟨54, 644490, (some ⟨(-48433), (-120931), (-11364), 10183⟩)⟩ (.node .empty ⟨56, 647539, (some ⟨(-46977), (-129681), (-12089), 15506⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨48, 636846, (some ⟨(-56001), (-106014), (-8781), 0⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨48, 636846, (some ⟨(-56001), (-106014), (-8781), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨38, 624223, (some ⟨(-61826), (-89658), (-10790), (-13948)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨38, 624223, (some ⟨(-61826), (-89658), (-10790), (-13948)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨60, 652148, (some ⟨(-35277), (-124722), (-15822), 13375⟩)⟩ .empty) ⟨62, 654756, (some ⟨(-30100), (-121078), (-17022), 11451⟩)⟩ .empty) ⟨64, 657375, (some ⟨(-25237), (-117714), (-18070), 9762⟩)⟩ (.node (.node .empty ⟨65, 658677, (some ⟨(-22421), (-116800), (-19051), 9730⟩)⟩ .empty) ⟨66, 659975, (some ⟨(-20154), (-115247), (-19501), 8995⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨68, 662536, (some ⟨(-14965), (-105826), (-19932), 4042⟩)⟩ .empty) ⟨69, 663790, (some ⟨(-11676), (-97598), (-20204), 0⟩)⟩ .empty) ⟨70, 665015, (some ⟨(-9933), (-97244), (-20548), 0⟩)⟩ (.node (.node .empty ⟨71, 666233, (some ⟨(-7642), (-96242), (-21272), 0⟩)⟩ .empty) ⟨72, 667443, (some ⟨(-5399), (-95216), (-21981), 0⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨67, 661266, (some ⟨(-17949), (-113742), (-19925), 8298⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨67, 661266, (some ⟨(-17949), (-113742), (-19925), 8298⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨75, 670995, (some ⟨80, (-93344), (-23303), 0⟩)⟩ .empty) ⟨77, 673303, (some ⟨3760, (-91814), (-24265), 0⟩)⟩ .empty) ⟨79, 675563, (some ⟨7761, (-89443), (-25578), 0⟩)⟩ (.node (.node .empty ⟨81, 677771, (some ⟨11158, (-87767), (-26479), 0⟩)⟩ .empty) ⟨83, 679945, (some ⟨13717, (-87602), (-26655), 0⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨87, 684348, (some ⟨18431, (-88072), (-26675), 0⟩)⟩ .empty) ⟨89, 686582, (some ⟨21127, (-88536), (-27062), 408⟩)⟩ .empty) ⟨91, 688726, (some ⟨23805, (-83629), (-27528), 1⟩)⟩ (.node .empty ⟨94, 691533, (some ⟨19316, (-58126), (-20660), (-11024)⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨85, 682136, (some ⟨16084, (-87814), (-26669), 0⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨85, 682136, (some ⟨16084, (-87814), (-26669), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨73, 668634, (some ⟨(-3726), (-94831), (-22300), 0⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨73, 668634, (some ⟨(-3726), (-94831), (-22300), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨58, 649850, (some ⟨(-41226), (-127908), (-13998), 14805⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨58, 649850, (some ⟨(-41226), (-127908), (-13998), 14805⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨26, 602402, (some ⟨(-85808), (-101262), (-9507), (-12798)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨26, 602402, (some ⟨(-85808), (-101262), (-9507), (-12798)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-21), 424122, (some ⟨(-213139), (-325504), (-38082), 140494⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-21), 424122, (some ⟨(-213139), (-325504), (-38082), 140494⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 9 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-259), (-150417), (some ⟨4450, (-12051), (-5332), (-30644)⟩)⟩ .empty) ⟨(-223), (-148303), (some ⟨2281, (-8368), (-5501), (-31863)⟩)⟩ .empty) ⟨(-207), (-145756), (some ⟨1595, (-9302), (-7846), (-28983)⟩)⟩ (.node (.node .empty ⟨(-200), (-144311), (some ⟨1282, (-10374), (-9495), (-26773)⟩)⟩ .empty) ⟨(-195), (-142790), (some ⟨1078, (-11582), (-10964), (-24697)⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-186), (-138647), (some ⟨115, (-12257), (-14385), (-20837)⟩)⟩ .empty) ⟨(-182), (-136120), (some ⟨(-1379), (-9905), (-16093), (-19986)⟩)⟩ .empty) ⟨(-178), (-132849), (some ⟨(-2128), (-10855), (-18295), (-17213)⟩)⟩ (.node (.node .empty ⟨(-174), (-129198), (some ⟨(-3422), (-10578), (-20795), (-14629)⟩)⟩ .empty) ⟨(-169), (-123361), (some ⟨(-5403), (-10036), (-24557), (-10793)⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-190), (-140896), (some ⟨805, (-12587), (-12765), (-22415)⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-190), (-140896), (some ⟨805, (-12587), (-12765), (-22415)⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-159), (-107374), (some ⟨(-14807), 1955, (-33020), (-6548)⟩)⟩ .empty) ⟨(-154), (-96213), (some ⟨(-20716), 7073, (-38839), (-2131)⟩)⟩ .empty) ⟨(-150), (-85055), (some ⟨(-25884), 9537, (-44868), 3898⟩)⟩ (.node (.node .empty ⟨(-147), (-75288), (some ⟨(-29555), 10786, (-50837), 9867⟩)⟩ .empty) ⟨(-144), (-64345), (some ⟨(-33708), 12214, (-57895), 16925⟩)⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-140), (-47397), (some ⟨(-41247), 15825, (-68465), 27495⟩)⟩ .empty) ⟨(-138), (-41392), (some ⟨(-72824), 30792, (-43595), 2625⟩)⟩ .empty) ⟨(-136), (-33296), (some ⟨(-82761), 34147, (-40970), 0⟩)⟩ (.node .empty ⟨(-135), (-29311), (some ⟨(-98143), 40409, (-26294), (-14676)⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-142), (-56195), (some ⟨(-37704), 14481, (-62529), 21559⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-142), (-56195), (some ⟨(-37704), 14481, (-62529), 21559⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-164), (-116195), (some ⟨(-9245), (-5315), (-28595), (-8379)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-164), (-116195), (some ⟨(-9245), (-5315), (-28595), (-8379)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-133), (-21944), (some ⟨(-111447), 46507, (-18089), (-22881)⟩)⟩ .empty) ⟨(-132), (-18531), (some ⟨(-115824), 48147, (-16480), (-24490)⟩)⟩ .empty) ⟨(-130), (-12101), (some ⟨(-129928), 54474, (-6290), (-34680)⟩)⟩ (.node (.node .empty ⟨(-128), (-5922), (some ⟨(-135519), 55831, (-6208), (-34762)⟩)⟩ .empty) ⟨(-126), 427, (some ⟨(-141251), 57179, (-6109), (-34861)⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-122), 13446, (some ⟨(-153940), 61068, (-5244), (-35726)⟩)⟩ .empty) ⟨(-120), 20461, (some ⟨(-161257), 63993, (-4194), (-36776)⟩)⟩ .empty) ⟨(-118), 27681, (some ⟨(-168694), 66724, (-3073), (-37897)⟩)⟩ (.node .empty ⟨(-116), 34865, (some ⟨(-176649), 69796, (-1541), (-39429)⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-124), 6737, (some ⟨(-147983), 59924, (-5352), (-35618)⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-124), 6737, (some ⟨(-147983), 59924, (-5352), (-35618)⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-112), 50016, (some ⟨(-190588), 72432, 0, (-40970)⟩)⟩ .empty) ⟨(-110), 58082, (some ⟨(-196624), 72432, 0, (-40970)⟩)⟩ .empty) ⟨(-108), 66401, (some ⟨(-202660), 72432, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-107), 70654, (some ⟨(-205678), 72432, 0, (-40970)⟩)⟩ .empty) ⟨(-106), 74971, (some ⟨(-208696), 72432, 0, (-40970)⟩)⟩ .empty))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-104), 83792, (some ⟨(-214732), 72432, 0, (-40970)⟩)⟩ .empty) ⟨(-103), 88297, (some ⟨(-217750), 72432, 0, (-40970)⟩)⟩ .empty) ⟨(-102), 92865, (some ⟨(-220768), 72432, 0, (-40970)⟩)⟩ (.node .empty ⟨(-101), 97496, (some ⟨(-223786), 72432, 0, (-40970)⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-105), 79350, (some ⟨(-211714), 72432, 0, (-40970)⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-105), 79350, (some ⟨(-211714), 72432, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-114), 42200, (some ⟨(-184552), 72432, 0, (-40970)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-114), 42200, (some ⟨(-184552), 72432, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-134), (-25540), (some ⟨(-102929), 43095, (-24676), (-16294)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-134), (-25540), (some ⟨(-102929), 43095, (-24676), (-16294)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-99), 106855, (some ⟨(-226617), 52312, 4353, (-36617)⟩)⟩ .empty) ⟨(-98), 110923, (some ⟨(-220595), 0, 15535, (-25435)⟩)⟩ .empty) ⟨(-97), 114032, (some ⟨(-222588), (-3237), 16285, (-24415)⟩)⟩ (.node (.node .empty ⟨(-96), 117052, (some ⟨(-222070), (-16884), 18670, (-20893)⟩)⟩ .empty) ⟨(-95), 120071, (some ⟨(-222397), (-17254), 18281, (-21251)⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-93), 125524, (some ⟨(-212833), (-60001), 15514, (-1176)⟩)⟩ .empty) ⟨(-92), 127935, (some ⟨(-213753), (-62401), 15407, 0⟩)⟩ .empty) ⟨(-91), 130492, (some ⟨(-213155), (-63149), 14620, 0⟩)⟩ (.node (.node .empty ⟨(-90), 133085, (some ⟨(-212480), (-63860), 13810, 0⟩)⟩ .empty) ⟨(-89), 135722, (some ⟨(-211723), (-64531), 12974, 0⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-94), 122964, (some ⟨(-211788), (-57606), 15561, (-2356)⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-94), 122964, (some ⟨(-211788), (-57606), 15561, (-2356)⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-87), 141088, (some ⟨(-212611), (-69316), 12283, 2377⟩)⟩ .empty) ⟨(-85), 146358, (some ⟨(-213789), (-75309), 11649, 5600⟩)⟩ .empty) ⟨(-83), 151900, (some ⟨(-214425), (-81529), 10704, 9035⟩)⟩ (.node (.node .empty ⟨(-81), 157433, (some ⟨(-206874), (-98430), 5986, 18498⟩)⟩ .empty) ⟨(-79), 163084, (some ⟨(-200076), (-117315), 761, 30316⟩)⟩ .empty))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-75), 173654, (some ⟨(-206379), (-120308), 0, 33635⟩)⟩ .empty) ⟨(-73), 179851, (some ⟨(-210195), (-124370), (-227), 36939⟩)⟩ .empty) ⟨(-71), 186753, (some ⟨(-205357), (-131422), (-5267), 42764⟩)⟩ (.node .empty ⟨(-69), 193921, (some ⟨(-207501), (-133863), (-6178), 44604⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-77), 168167, (some ⟨(-202814), (-122029), 0, 34129⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-77), 168167, (some ⟨(-202814), (-122029), 0, 34129⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-88), 138253, (some ⟨(-212089), (-66732), 12603, 1054⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-88), 138253, (some ⟨(-212089), (-66732), 12603, 1054⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-65), 208929, (some ⟨(-209888), (-136119), (-8463), 46015⟩)⟩ .empty) ⟨(-63), 216888, (some ⟨(-208497), (-133797), (-10432), 44328⟩)⟩ .empty) ⟨(-61), 224842, (some ⟨(-211747), (-130874), (-9026), 40573⟩)⟩ (.node (.node .empty ⟨(-59), 233046, (some ⟨(-211367), (-132287), (-10379), 40923⟩)⟩ .empty) ⟨(-57), 242264, (some ⟨(-212039), (-132766), (-10631), 39962⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-53), 260293, (some ⟨(-215369), (-128746), (-7873), 32550⟩)⟩ .empty) ⟨(-51), 268948, (some ⟨(-215169), (-126517), (-7088), 28903⟩)⟩ .empty) ⟨(-49), 277108, (some ⟨(-216839), (-119283), (-3619), 20523⟩)⟩ (.node .empty ⟨(-47), 285304, (some ⟨(-214946), (-117069), (-3196), 17166⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-55), 251553, (some ⟨(-215910), (-130189), (-7887), 35196⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-55), 251553, (some ⟨(-215910), (-130189), (-7887), 35196⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-44), 298280, (some ⟨(-211236), (-115312), (-2920), 13372⟩)⟩ .empty) ⟨(-43), 302566, (some ⟨(-209660), (-115179), (-3087), 12582⟩)⟩ .empty) ⟨(-42), 306813, (some ⟨(-207899), (-115261), (-3400), 12036⟩)⟩ (.node (.node .empty ⟨(-41), 311050, (some ⟨(-206179), (-115323), (-3640), 11442⟩)⟩ .empty) ⟨(-40), 315262, (some ⟨(-204048), (-115787), (-4254), 11360⟩)⟩ .empty))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-38), 323675, (some ⟨(-199169), (-114033), (-5505), 10030⟩)⟩ .empty) ⟨(-37), 327697, (some ⟨(-196940), (-112006), (-5755), 8602⟩)⟩ .empty) ⟨(-36), 331666, (some ⟨(-194748), (-106807), (-5505), 5426⟩)⟩ (.node .empty ⟨(-35), 335537, (some ⟨(-192652), (-101742), (-5225), 2402⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-39), 319501, (some ⟨(-202495), (-115419), (-4225), 10384⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-39), 319501, (some ⟨(-202495), (-115419), (-4225), 10384⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-45), 294009, (some ⟨(-213106), (-115160), (-2433), 13791⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-45), 294009, (some ⟨(-213106), (-115160), (-2433), 13791⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-67), 201443, (some ⟨(-207902), (-133475), (-7654), 44407⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-67), 201443, (some ⟨(-207902), (-133475), (-7654), 44407⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-100), 102190, (some ⟨(-226804), 72432, 0, (-40970)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-100), 102190, (some ⟨(-226804), 72432, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-33), 343589, (some ⟨(-189942), (-100187), (-4536), 0⟩)⟩ .empty) ⟨(-32), 347500, (some ⟨(-187294), (-99743), (-5386), 0⟩)⟩ .empty) ⟨(-31), 351451, (some ⟨(-185261), (-100270), (-5772), 0⟩)⟩ (.node (.node .empty ⟨(-30), 355381, (some ⟨(-183179), (-100728), (-6177), 0⟩)⟩ .empty) ⟨(-29), 359193, (some ⟨(-180769), (-100611), (-6816), 0⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-27), 366835, (some ⟨(-176406), (-101308), (-7657), 0⟩)⟩ .empty) ⟨(-26), 370552, (some ⟨(-174092), (-101371), (-8172), 0⟩)⟩ .empty) ⟨(-25), 374357, (some ⟨(-172046), (-102120), (-8406), 0⟩)⟩ (.node (.node .empty ⟨(-24), 378082, (some ⟨(-171630), (-93346), (-6442), (-5301)⟩)⟩ .empty) ⟨(-23), 381434, (some ⟨(-172094), (-78008), (-3517), (-13468)⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-28), 363161, (some ⟨(-179192), (-102222), (-6718), 0⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-28), 363161, (some ⟨(-179192), (-102222), (-6718), 0⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-21), 388544, (some ⟨(-171761), (-66163), 0, (-21081)⟩)⟩ .empty) ⟨(-20), 392001, (some ⟨(-170193), (-64531), 0, (-21853)⟩)⟩ .empty) ⟨(-19), 395282, (some ⟨(-168665), (-63067), 0, (-22553)⟩)⟩ (.node (.node .empty ⟨(-18), 398663, (some ⟨(-167172), (-61750), 0, (-23189)⟩)⟩ .empty) ⟨(-17), 402204, (some ⟨(-165709), (-60564), 0, (-23771)⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-15), 408880, (some ⟨(-162819), (-58725), 0, (-24742)⟩)⟩ .empty) ⟨(-14), 412037, (some ⟨(-161426), (-57766), 0, (-25218)⟩)⟩ .empty) ⟨(-13), 415057, (some ⟨(-160049), (-56897), 0, (-25657)⟩)⟩ (.node .empty ⟨(-12), 418135, (some ⟨(-158418), (-57386), 0, (-25738)⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-16), 405592, (some ⟨(-164233), (-59777), 0, (-24227)⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-16), 405592, (some ⟨(-164233), (-59777), 0, (-24227)⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-22), 385180, (some ⟨(-173378), (-62575), 0, (-21880)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-22), 385180, (some ⟨(-173378), (-62575), 0, (-21880)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-10), 424221, (some ⟨(-155385), (-57076), 0, (-26218)⟩)⟩ .empty) ⟨(-9), 427381, (some ⟨(-154008), (-56385), 0, (-26582)⟩)⟩ .empty) ⟨(-8), 430842, (some ⟨(-155020), (-51404), 2464, (-30369)⟩)⟩ (.node (.node .empty ⟨(-7), 433746, (some ⟨(-153435), (-51435), 2303, (-30376)⟩)⟩ .empty) ⟨(-6), 436623, (some ⟨(-151491), (-52377), 2010, (-30039)⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-4), 442231, (some ⟨(-148175), (-52684), 1633, (-29929)⟩)⟩ .empty) ⟨(-3), 444959, (some ⟨(-146574), (-52704), 1463, (-29917)⟩)⟩ .empty) ⟨(-2), 447683, (some ⟨(-144779), (-53131), 1219, (-29739)⟩)⟩ (.node .empty ⟨(-1), 450342, (some ⟨(-143174), (-53147), 1043, (-29716)⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-5), 439403, (some ⟨(-149889), (-52399), 1843, (-30036)⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-5), 439403, (some ⟨(-149889), (-52399), 1843, (-30036)⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨1, 455650, (some ⟨(-139719), (-53640), 593, (-29466)⟩)⟩ .empty) ⟨2, 458223, (some ⟨(-137956), (-53922), 351, (-29313)⟩)⟩ .empty) ⟨3, 460773, (some ⟨(-136339), (-53932), 157, (-29263)⟩)⟩ (.node (.node .empty ⟨4, 462325, (some ⟨(-134813), (-53977), 0, (-29165)⟩)⟩ .empty) ⟨5, 465014, (some ⟨(-133652), (-53818), 0, (-29122)⟩)⟩ .empty))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨7, 469704, (some ⟨(-131405), (-56930), 0, (-26963)⟩)⟩ .empty) ⟨8, 472056, (some ⟨(-139175), (-69826), 3700, (-17705)⟩)⟩ .empty) ⟨9, 474212, (some ⟨(-138083), (-71289), 3492, (-16736)⟩)⟩ (.node .empty ⟨10, 476338, (some ⟨(-136535), (-72193), 3073, (-16156)⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨6, 467186, (some ⟨(-132491), (-54900), 0, (-28338)⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨6, 467186, (some ⟨(-132491), (-54900), 0, (-28338)⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨0, 453027, (some ⟨(-141333), (-53619), 778, (-29504)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨0, 453027, (some ⟨(-141333), (-53619), 778, (-29504)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-11), 421180, (some ⟨(-157045), (-56603), 0, (-26139)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-11), 421180, (some ⟨(-157045), (-56603), 0, (-26139)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨14, 484815, (some ⟨(-127936), (-76780), (-83), (-12916)⟩)⟩ .empty) ⟨16, 489544, (some ⟨(-122689), (-77974), (-2296), (-11698)⟩)⟩ .empty) ⟨18, 494217, (some ⟨(-117587), (-79121), (-4543), (-10306)⟩)⟩ (.node (.node .empty ⟨20, 498883, (some ⟨(-113744), (-80441), (-5775), (-9380)⟩)⟩ .empty) ⟨22, 503523, (some ⟨(-110128), (-80809), (-6621), (-9284)⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨24, 508318, (some ⟨(-106490), (-81201), (-7460), (-9140)⟩)⟩ .empty) ⟨25, 510796, (some ⟨(-104549), (-81505), (-8008), (-8896)⟩)⟩ .empty) ⟨26, 513179, (some ⟨(-102139), (-82182), (-9072), (-8034)⟩)⟩ (.node .empty ⟨27, 515658, (some ⟨(-100249), (-81106), (-9366), (-8722)⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨23, 505926, (some ⟨(-108452), (-80877), (-6891), (-9401)⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨23, 505926, (some ⟨(-108452), (-80877), (-6891), (-9401)⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨29, 520430, (some ⟨(-96418), (-81660), (-10424), (-8194)⟩)⟩ .empty) ⟨30, 522760, (some ⟨(-94624), (-81839), (-10816), (-8078)⟩)⟩ .empty) ⟨31, 525107, (some ⟨(-92724), (-82092), (-11327), (-7819)⟩)⟩ (.node (.node .empty ⟨32, 527419, (some ⟨(-90894), (-82291), (-11760), (-7642)⟩)⟩ .empty) ⟨33, 529748, (some ⟨(-89097), (-81551), (-12051), (-8028)⟩)⟩ .empty))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨35, 534335, (some ⟨(-85776), (-76586), (-12025), (-10843)⟩)⟩ .empty) ⟨36, 536605, (some ⟨(-83995), (-76285), (-12408), (-10864)⟩)⟩ .empty) ⟨37, 538860, (some ⟨(-82511), (-70330), (-11953), (-14114)⟩)⟩ (.node .empty ⟨38, 541107, (some ⟨(-80718), (-70135), (-12441), (-13936)⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨34, 532037, (some ⟨(-87305), (-79399), (-12195), (-9174)⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨34, 532037, (some ⟨(-87305), (-79399), (-12195), (-9174)⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨28, 518065, (some ⟨(-98291), (-81419), (-9942), (-8407)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨28, 518065, (some ⟨(-98291), (-81419), (-9942), (-8407)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨40, 545543, (some ⟨(-77542), (-66514), (-12785), (-15483)⟩)⟩ .empty) ⟨41, 547751, (some ⟨(-75780), (-67122), (-13387), (-14817)⟩)⟩ .empty) ⟨42, 550025, (some ⟨(-74051), (-67719), (-13961), (-14179)⟩)⟩ (.node (.node .empty ⟨43, 552388, (some ⟨(-72373), (-68295), (-14482), (-13597)⟩)⟩ .empty) ⟨44, 554582, (some ⟨(-70221), (-69096), (-15564), (-12427)⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨46, 559353, (some ⟨(-67563), (-69970), (-15718), (-12182)⟩)⟩ .empty) ⟨47, 561596, (some ⟨(-66247), (-70414), (-15735), (-12119)⟩)⟩ .empty) ⟨48, 563733, (some ⟨(-64916), (-70873), (-15740), (-12065)⟩)⟩ (.node .empty ⟨49, 565638, (some ⟨(-64566), (-70913), (-14473), (-13333)⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨45, 556993, (some ⟨(-68796), (-69572), (-15770), (-12171)⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨45, 556993, (some ⟨(-68796), (-69572), (-15770), (-12171)⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨52, 571058, (some ⟨(-64753), (-65369), (-9067), (-19659)⟩)⟩ .empty) ⟨54, 574042, (some ⟨(-65917), (-60144), (-4244), (-25328)⟩)⟩ .empty) ⟨56, 576979, (some ⟨(-63439), (-58898), (-3458), (-26374)⟩)⟩ (.node (.node .empty ⟨59, 581037, (some ⟨(-58685), (-57232), (-3813), (-26395)⟩)⟩ .empty) ⟨62, 584919, (some ⟨(-54040), (-55823), (-4262), (-26278)⟩)⟩ .empty))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨73, 597775, (some ⟨(-40646), (-47716), (-4535), (-27635)⟩)⟩ .empty) ⟨83, 606754, (some ⟨(-30628), (-42553), (-5047), (-28192)⟩)⟩ .empty) ⟨97, 617405, (some ⟨(-18445), (-38032), (-6475), (-27772)⟩)⟩ (.node .empty ⟨117, 629096, (some ⟨(-3771), (-35850), (-9005), (-25911)⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨66, 589874, (some ⟨(-48931), (-52269), (-4225), (-27014)⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨66, 589874, (some ⟨(-48931), (-52269), (-4225), (-27014)⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨50, 567372, (some ⟨(-65164), (-70570), (-11871), (-15979)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨50, 567372, (some ⟨(-65164), (-70570), (-11871), (-15979)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨39, 543321, (some ⟨(-79267), (-65928), (-12233), (-16097)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨39, 543321, (some ⟨(-79267), (-65928), (-12233), (-16097)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨12, 480565, (some ⟨(-132253), (-73050), 1666, (-15627)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨12, 480565, (some ⟨(-132253), (-73050), 1666, (-15627)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-34), 339585, (some ⟨(-191840), (-99478), (-4206), 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-34), 339585, (some ⟨(-191840), (-99478), (-4206), 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 9 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-149), (-68774), (some ⟨(-119774), 43058, (-1899), (-39071)⟩)⟩ .empty) ⟨(-124), 725, (some ⟨(-147768), (-34088), 4890, (-11855)⟩)⟩ (.node .empty ⟨(-107), 40875, (some ⟨(-161401), (-49957), (-745), 0⟩)⟩ .empty)) ⟨(-95), 78150, (some ⟨(-165139), (-47279), (-6742), (-1460)⟩)⟩ (.node (.node .empty ⟨(-87), 105425, (some ⟨(-167136), (-39327), (-7574), (-8298)⟩)⟩ .empty) ⟨(-80), 130513, (some ⟨(-169575), (-34940), (-6882), (-13212)⟩)⟩ (.node .empty ⟨(-75), 149060, (some ⟨(-171263), (-32952), (-5688), (-16541)⟩)⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-67), 178479, (some ⟨(-175191), (-29916), (-738), (-24233)⟩)⟩ .empty) ⟨(-64), 189112, (some ⟨(-174911), (-30316), 0, (-25519)⟩)⟩ (.node .empty ⟨(-61), 199642, (some ⟨(-173727), (-31322), 0, (-25902)⟩)⟩ .empty)) ⟨(-59), 206614, (some ⟨(-172808), (-32041), 0, (-26132)⟩)⟩ (.node (.node .empty ⟨(-57), 213483, (some ⟨(-171779), (-32704), 0, (-26376)⟩)⟩ .empty) ⟨(-55), 219616, (some ⟨(-170673), (-32268), 0, (-26975)⟩)⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-71), 163887, (some ⟨(-171936), (-32317), (-5041), (-18436)⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-71), 163887, (some ⟨(-171936), (-32317), (-5041), (-18436)⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-51), 231534, (some ⟨(-168395), (-31244), 0, (-28133)⟩)⟩ .empty) ⟨(-50), 234690, (some ⟨(-167890), (-30340), 0, (-28600)⟩)⟩ (.node .empty ⟨(-49), 238079, (some ⟨(-167092), (-31839), 0, (-28339)⟩)⟩ .empty)) ⟨(-48), 241258, (some ⟨(-166568), (-31026), 0, (-28766)⟩)⟩ (.node (.node .empty ⟨(-47), 244612, (some ⟨(-165711), (-32305), 0, (-28577)⟩)⟩ .empty) ⟨(-46), 247837, (some ⟨(-165169), (-31578), 0, (-28967)⟩)⟩ (.node .empty ⟨(-45), 251147, (some ⟨(-164615), (-31020), 0, (-29298)⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-43), 257579, (some ⟨(-163025), (-32030), 0, (-29357)⟩)⟩ .empty) ⟨(-42), 260622, (some ⟨(-166271), (-23482), 3671, (-35342)⟩)⟩ (.node .empty ⟨(-41), 263733, (some ⟨(-165462), (-24174), 3663, (-35292)⟩)⟩ .empty)) ⟨(-40), 266831, (some ⟨(-164776), (-24273), 3603, (-35344)⟩)⟩ (.node (.node .empty ⟨(-39), 270206, (some ⟨(-164057), (-24474), 3553, (-35377)⟩)⟩ .empty) ⟨(-38), 273279, (some ⟨(-163212), (-24914), 3416, (-35266)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-44), 254351, (some ⟨(-163669), (-32290), 0, (-29116)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-44), 254351, (some ⟨(-163669), (-32290), 0, (-29116)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-53), 225540, (some ⟨(-169548), (-31631), 0, (-27609)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-53), 225540, (some ⟨(-169548), (-31631), 0, (-27609)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-36), 279382, (some ⟨(-161567), (-25579), 3167, (-35115)⟩)⟩ .empty) ⟨(-35), 282415, (some ⟨(-160805), (-25742), 3069, (-35104)⟩)⟩ (.node .empty ⟨(-34), 285412, (some ⟨(-159803), (-26379), 2875, (-34885)⟩)⟩ .empty)) ⟨(-33), 288430, (some ⟨(-159023), (-26535), 2773, (-34869)⟩)⟩ (.node (.node .empty ⟨(-32), 291418, (some ⟨(-158167), (-26821), 2640, (-34791)⟩)⟩ .empty) ⟨(-31), 294421, (some ⟨(-157375), (-26975), 2535, (-34768)⟩)⟩ (.node .empty ⟨(-30), 297349, (some ⟨(-156129), (-27906), 2242, (-34385)⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-28), 303356, (some ⟨(-154346), (-28423), 1946, (-34205)⟩)⟩ .empty) ⟨(-27), 306353, (some ⟨(-153517), (-28564), 1824, (-34164)⟩)⟩ (.node .empty ⟨(-26), 308722, (some ⟨(-158537), (-36367), 4225, (-28682)⟩)⟩ .empty)) ⟨(-24), 314113, (some ⟨(-159665), (-41122), 4952, (-25623)⟩)⟩ (.node (.node .empty ⟨(-22), 319384, (some ⟨(-163235), (-50500), 6487, (-19278)⟩)⟩ .empty) ⟨(-20), 324996, (some ⟨(-161342), (-54097), 5466, (-17128)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-29), 300321, (some ⟨(-155170), (-28285), 2066, (-34241)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-29), 300321, (some ⟨(-155170), (-28285), 2066, (-34241)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-15), 338279, (some ⟨(-153146), (-62270), 365, (-11218)⟩)⟩ .empty) ⟨(-12), 347648, (some ⟨(-150417), (-64255), (-331), (-10992)⟩)⟩ (.node .empty ⟨(-9), 356385, (some ⟨(-146713), (-64539), (-1402), (-11630)⟩)⟩ .empty)) ⟨(-6), 364804, (some ⟨(-142305), (-64408), (-2902), (-12067)⟩)⟩ (.node (.node .empty ⟨(-3), 373368, (some ⟨(-137407), (-65189), (-5018), (-11298)⟩)⟩ .empty) ⟨1, 384766, (some ⟨(-132099), (-64737), (-6412), (-11927)⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨10, 410586, (some ⟨(-126040), (-55593), (-942), (-23640)⟩)⟩ .empty) ⟨16, 427052, (some ⟨(-118385), (-43889), 0, (-30664)⟩)⟩ (.node .empty ⟨24, 446939, (some ⟨(-106848), (-47434), (-1530), (-29308)⟩)⟩ .empty)) ⟨35, 472803, (some ⟨(-95186), (-41095), 0, (-32137)⟩)⟩ (.node (.node .empty ⟨53, 504432, (some ⟨(-74220), (-39890), (-1808), (-30967)⟩)⟩ .empty) ⟨77, 537995, (some ⟨(-46940), (-43567), (-6928), (-25802)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨5, 395434, (some ⟨(-129270), (-60305), (-4520), (-16947)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨5, 395434, (some ⟨(-129270), (-60305), (-4520), (-16947)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-18), 330172, (some ⟨(-158292), (-57044), 3762, (-15259)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-18), 330172, (some ⟨(-158292), (-57044), 3762, (-15259)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-37), 276343, (some ⟨(-162467), (-25082), 3322, (-35261)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-37), 276343, (some ⟨(-162467), (-25082), 3322, (-35261)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box024
