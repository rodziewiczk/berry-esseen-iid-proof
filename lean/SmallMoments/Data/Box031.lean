module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box031
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨10000,15000,14000,17000⟩
def d : ℤ := 48
def c : ℤ := 40970
def checker1 := pointPass box start 0 9 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-252), (-56813), (some ⟨5001, (-9603), (-5945), (-31751)⟩)⟩ .empty) ⟨(-179), (-56677), (some ⟨6143, (-11677), (-7476), (-29520)⟩)⟩ (.node .empty ⟨(-145), (-55997), (some ⟨12274, (-23332), (-14937), (-18093)⟩)⟩ .empty)) ⟨(-129), (-55343), (some ⟨18180, (-34559), (-22125), (-7084)⟩)⟩ (.node (.node .empty ⟨(-121), (-54841), (some ⟨21896, (-40144), (-27540), 0⟩)⟩ .empty) ⟨(-117), (-54035), (some ⟨21016, (-33144), (-30726), 0⟩)⟩ (.node .empty ⟨(-114), (-52834), (some ⟨19686, (-27997), (-33130), 317⟩)⟩ .empty)))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-110), (-50742), (some ⟨21319, (-30097), (-37117), 4901⟩)⟩ .empty) ⟨(-108), (-49563), (some ⟨22646, (-31971), (-39429), 7758⟩)⟩ (.node .empty ⟨(-106), (-48283), (some ⟨24088, (-34007), (-41939), 10860⟩)⟩ .empty)) ⟨(-103), (-46159), (some ⟨25513, (-35497), (-45925), 15201⟩)⟩ (.node (.node .empty ⟨(-100), (-43742), (some ⟨27004, (-37302), (-50392), 20170⟩)⟩ .empty) ⟨(-97), (-40989), (some ⟨29873, (-41264), (-55744), 26664⟩)⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-112), (-51820), (some ⟨20093, (-28367), (-34983), 2264⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-112), (-51820), (some ⟨20093, (-28367), (-34983), 2264⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-89), (-31490), (some ⟨36514, (-49371), (-73370), 46492⟩)⟩ .empty) ⟨(-85), (-25157), (some ⟨38673, (-51564), (-84336), 58033⟩)⟩ (.node .empty ⟨(-82), (-19486), (some ⟨43731, (-57908), (-95116), 70521⟩)⟩ .empty)) ⟨(-79), (-12837), (some ⟨44781, (-58095), (-106042), 81347⟩)⟩ (.node (.node .empty ⟨(-76), (-5004), (some ⟨48186, (-62090), (-119609), 96005⟩)⟩ .empty) ⟨(-74), 999, (some ⟨49818, (-63768), (-129593), 106427⟩)⟩ (.node .empty ⟨(-72), 7752, (some ⟨51521, (-65080), (-140666), 117730⟩)⟩ .empty)))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-68), 23885, (some ⟨51674, (-63599), (-165208), 141671⟩)⟩ .empty) ⟨(-67), 28575, (some ⟨54265, (-66788), (-173490), 150827⟩)⟩ (.node .empty ⟨(-66), 33562, (some ⟨53162, (-65012), (-180428), 157247⟩)⟩ .empty)) ⟨(-65), 38860, (some ⟨52150, (-63372), (-187836), 164176⟩)⟩ (.node (.node .empty ⟨(-64), 44513, (some ⟨50965, (-61158), (-195569), 171182⟩)⟩ .empty) ⟨(-63), 50524, (some ⟨49771, (-59356), (-203830), 178927⟩)⟩ .empty))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-70), 15331, (some ⟨53292, (-66878), (-153038), 130569⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-70), 15331, (some ⟨53292, (-66878), (-153038), 130569⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-93), (-36684), (some ⟨32978, (-44904), (-63774), 35643⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-93), (-36684), (some ⟨32978, (-44904), (-63774), 35643⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-61), 63776, (some ⟨46980, (-55001), (-221717), 195500⟩)⟩ .empty) ⟨(-60), 71076, (some ⟨45263, (-52668), (-231395), 204528⟩)⟩ (.node .empty ⟨(-59), 78858, (some ⟨43754, (-50305), (-241815), 214218⟩)⟩ .empty)) ⟨(-58), 87163, (some ⟨37927, (-42835), (-250309), 220625⟩)⟩ (.node (.node .empty ⟨(-57), 96045, (some ⟨32088, (-35819), (-259462), 227896⟩)⟩ .empty) ⟨(-56), 105520, (some ⟨29888, (-33170), (-271678), 239402⟩)⟩ (.node .empty ⟨(-55), 115650, (some ⟨24129, (-26322), (-282365), 248233⟩)⟩ .empty)))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-53), 138061, (some ⟨13424, (-14162), (-306921), 269566⟩)⟩ .empty) ⟨(-52), 150464, (some ⟨8749, (-9080), (-321207), 282535⟩)⟩ (.node .empty ⟨(-51), 163765, (some ⟨3232, (-3266), (-336006), 295850⟩)⟩ .empty)) ⟨(-50), 178078, (some ⟨0, 0, (-353894), 312924⟩)⟩ (.node (.node .empty ⟨(-49), 193556, (some ⟨0, 0, (-376007), 335037⟩)⟩ .empty) ⟨(-48), 210351, (some ⟨0, 0, (-400000), 359030⟩)⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-54), 126483, (some ⟨18601, (-19952), (-294051), 258218⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-54), 126483, (some ⟨18601, (-19952), (-294051), 258218⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node .empty ⟨(-46), 248484, (some ⟨0, 0, (-454475), 413505⟩)⟩ .empty) ⟨(-45), 270168, (some ⟨0, 0, (-485452), 444482⟩)⟩ (.node .empty ⟨(-44), 293868, (some ⟨0, 0, (-519309), 478339⟩)⟩ .empty)) ⟨(-43), 319824, (some ⟨0, 0, (-556389), 515419⟩)⟩ (.node (.node .empty ⟨(-42), 348311, (some ⟨0, 0, (-597085), 556115⟩)⟩ .empty) ⟨(-41), 379645, (some ⟨0, 0, (-641848), 600878⟩)⟩ (.node .empty ⟨(-40), 403180, (some ⟨(-436998), 182399, (-40970), 0⟩)⟩ .empty)))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-38), 425824, (some ⟨(-454558), 180320, (-40970), 0⟩)⟩ .empty) ⟨(-37), 437315, (some ⟨(-463037), 179240, (-40970), 0⟩)⟩ (.node .empty ⟨(-36), 448907, (some ⟨(-470281), 176355, (-40970), 0⟩)⟩ .empty)) ⟨(-35), 464943, none⟩ (.node (.node .empty ⟨(-34), 475359, none⟩ .empty) ⟨(-33), 485879, none⟩ .empty))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-39), 414439, (some ⟨(-445883), 181376, (-40970), 0⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-39), 414439, (some ⟨(-445883), 181376, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-47), 228607, (some ⟨0, 0, (-426079), 385109⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-47), 228607, (some ⟨0, 0, (-426079), 385109⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-62), 56943, (some ⟨48367, (-56970), (-212462), 186800⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-62), 56943, (some ⟨48367, (-56970), (-212462), 186800⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-31), 507175, none⟩ .empty) ⟨(-30), 517923, none⟩ (.node .empty ⟨(-29), 528716, none⟩ .empty)) ⟨(-28), 539534, none⟩ (.node (.node .empty ⟨(-27), 550358, none⟩ .empty) ⟨(-26), 555013, (some ⟨(-452556), 9423, 0, 0⟩)⟩ (.node .empty ⟨(-25), 562864, (some ⟨(-439972), (-3013), 0, 0⟩)⟩ .empty)))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-19), 573574, (some ⟨(-247179), (-320294), 0, 87953⟩)⟩ .empty) ⟨(-14), 578386, (some ⟨(-245172), (-329118), 0, 90754⟩)⟩ (.node .empty ⟨(-9), 585324, (some ⟨(-245470), (-347955), 0, 98818⟩)⟩ .empty)) ⟨(-5), 592538, (some ⟨(-228421), (-361499), (-7289), 106688⟩)⟩ (.node (.node .empty ⟨(-2), 598427, (some ⟨(-210059), (-373837), (-16033), 115537⟩)⟩ .empty) ⟨1, 604873, (some ⟨(-191202), (-386547), (-25281), 125028⟩)⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-23), 570890, (some ⟨(-245861), (-308770), 0, 82442⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-23), 570890, (some ⟨(-245861), (-308770), 0, 82442⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨5, 614433, (some ⟨(-165230), (-399508), (-36954), 135000⟩)⟩ .empty) ⟨7, 619588, (some ⟨(-151558), (-404295), (-42636), 138967⟩)⟩ (.node .empty ⟨9, 624980, (some ⟨(-135796), (-410821), (-50226), 145305⟩)⟩ .empty)) ⟨10, 627757, (some ⟨(-128879), (-410974), (-52446), 145702⟩)⟩ (.node (.node .empty ⟨11, 630576, (some ⟨(-121967), (-411169), (-54650), 146143⟩)⟩ .empty) ⟨12, 633456, (some ⟨(-113243), (-412807), (-58647), 148729⟩)⟩ (.node .empty ⟨13, 636368, (some ⟨(-106313), (-413068), (-60855), 149276⟩)⟩ .empty)))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨15, 642322, (some ⟨(-90587), (-415054), (-67150), 152673⟩)⟩ .empty) ⟨16, 645357, (some ⟨(-82886), (-411677), (-69020), 151323⟩)⟩ (.node .empty ⟨17, 648426, (some ⟨(-73362), (-409711), (-72884), 152351⟩)⟩ .empty)) ⟨18, 651527, (some ⟨(-66539), (-410053), (-75032), 153096⟩)⟩ (.node (.node .empty ⟨19, 654640, (some ⟨(-57183), (-408103), (-78878), 154270⟩)⟩ .empty) ⟨20, 657772, (some ⟨(-49931), (-404822), (-80543), 153095⟩)⟩ .empty))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨14, 639325, (some ⟨(-97530), (-414744), (-64938), 152032⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨14, 639325, (some ⟨(-97530), (-414744), (-64938), 152032⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨3, 609519, (some ⟨(-179990), (-393786), (-30231), 129872⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨3, 609519, (some ⟨(-179990), (-393786), (-30231), 129872⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨22, 664092, (some ⟨(-35468), (-394906), (-83193), 148972⟩)⟩ .empty) ⟨23, 667266, (some ⟨(-28663), (-391785), (-84661), 147933⟩)⟩ (.node .empty ⟨24, 670435, (some ⟨(-19712), (-386579), (-87834), 147611⟩)⟩ .empty)) ⟨26, 676757, (some ⟨(-6590), (-374075), (-89358), 142215⟩)⟩ (.node (.node .empty ⟨27, 679881, (some ⟨1671, (-366078), (-91716), 140438⟩)⟩ .empty) ⟨28, 682978, (some ⟨7625, (-357224), (-91695), 136343⟩)⟩ (.node .empty ⟨29, 686066, (some ⟨13288, (-348695), (-91610), 132433⟩)⟩ .empty)))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨31, 692074, (some ⟨23538, (-327217), (-90095), 122222⟩)⟩ .empty) ⟨32, 694983, (some ⟨28018, (-314730), (-88710), 116175⟩)⟩ (.node .empty ⟨33, 697852, (some ⟨32148, (-302955), (-87322), 110516⟩)⟩ .empty)) ⟨35, 703324, (some ⟨40639, (-277968), (-85520), 100114⟩)⟩ (.node (.node .empty ⟨37, 708442, (some ⟨46843, (-250658), (-82179), 88223⟩)⟩ .empty) ⟨39, 713113, (some ⟨48941, (-219359), (-75095), 72374⟩)⟩ .empty))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨30, 689090, (some ⟨18581, (-337700), (-90874), 127185⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨30, 689090, (some ⟨18581, (-337700), (-90874), 127185⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node .empty ⟨42, 719297, (some ⟨52827, (-191348), (-68999), 58820⟩)⟩ .empty) ⟨43, 721337, (some ⟨56565, (-193740), (-70563), 60705⟩)⟩ (.node .empty ⟨44, 723415, (some ⟨60375, (-196178), (-72158), 62627⟩)⟩ .empty)) ⟨45, 725532, (some ⟨65522, (-199144), (-75488), 66344⟩)⟩ (.node (.node .empty ⟨46, 727688, (some ⟨69505, (-201686), (-77186), 68383⟩)⟩ .empty) ⟨47, 729886, (some ⟨73568, (-204277), (-78917), 70461⟩)⟩ (.node .empty ⟨49, 731760, (some ⟨28974, (-72081), (-29560), 0⟩)⟩ .empty)))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨53, 734562, (some ⟨31886, (-65074), (-30789), 1⟩)⟩ .empty) ⟨55, 735806, (some ⟨32987, (-62161), (-31297), 0⟩)⟩ (.node .empty ⟨57, 736958, (some ⟨34123, (-60349), (-31623), 1⟩)⟩ .empty)) ⟨59, 738025, (some ⟨34816, (-57518), (-32109), 0⟩)⟩ (.node (.node .empty ⟨62, 739486, (some ⟨35849, (-54414), (-32648), 1⟩)⟩ .empty) ⟨65, 740794, (some ⟨36106, (-50362), (-33329), 1⟩)⟩ .empty))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨51, 733217, (some ⟨30540, (-68028), (-30268), 0⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨51, 733217, (some ⟨30540, (-68028), (-30268), 0⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨41, 717296, (some ⟨49160, (-189001), (-67464), 56970⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨41, 717296, (some ⟨49160, (-189001), (-67464), 56970⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨21, 660926, (some ⟨(-42397), (-398051), (-81667), 150036⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨21, 660926, (some ⟨(-42397), (-398051), (-81667), 150036⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-32), 496489, none⟩ g1r
private theorem g1_point : checker1 ⟨(-32), 496489, none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 9 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-343), (-113629), (some ⟨4998, (-9596), (-5941), (-31757)⟩)⟩ .empty) ⟨(-238), (-113493), (some ⟨4998, (-9596), (-5941), (-31757)⟩)⟩ .empty) ⟨(-164), (-111640), (some ⟨11124, (-21922), (-14826), (-18671)⟩)⟩ (.node .empty ⟨(-152), (-110322), (some ⟨15600, (-30858), (-21022), (-9423)⟩)⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-143), (-107866), (some ⟨12862, (-23605), (-26593), (-6438)⟩)⟩ .empty) ⟨(-139), (-106193), (some ⟨12607, (-24141), (-29878), (-2907)⟩)⟩ .empty) ⟨(-135), (-103282), (some ⟨11623, (-22253), (-33576), 0⟩)⟩ (.node .empty ⟨(-132), (-100838), (some ⟨8310, (-15408), (-36053), 0⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-147), (-109190), (some ⟨14643, (-27571), (-24021), (-7630)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-147), (-109190), (some ⟨14643, (-27571), (-24021), (-7630)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllr : Staircase := (.node (.node (.node (.node .empty ⟨(-126), (-93506), (some ⟨2089, (-6519), (-42079), 3229⟩)⟩ .empty) ⟨(-123), (-88972), (some ⟨6, (-4764), (-46120), 6834⟩)⟩ .empty) ⟨(-120), (-83063), (some ⟨(-730), (-5224), (-51284), 12219⟩)⟩ (.node .empty ⟨(-117), (-76648), (some ⟨(-3500), (-2985), (-56493), 16898⟩)⟩ .empty)) ⟨(-114), (-69672), (some ⟨(-7025), 31, (-62279), 21949⟩)⟩ (.node (.node .empty ⟨(-111), (-61647), (some ⟨(-10623), 2802, (-69075), 28105⟩)⟩ .empty) ⟨(-108), (-52263), (some ⟨(-13163), 3570, (-77683), 36713⟩)⟩ (.node .empty ⟨(-105), (-41249), (some ⟨(-15879), 4336, (-87863), 46893⟩)⟩ .empty)))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-129), (-97698), (some ⟨3906, (-8027), (-38486), 0⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-129), (-97698), (some ⟨3906, (-8027), (-38486), 0⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-99), (-15361), (some ⟨(-23840), 7068, (-113534), 72564⟩)⟩ .empty) ⟨(-97), (-3860), (some ⟨(-26763), 7957, (-124452), 83482⟩)⟩ .empty) ⟨(-95), 8888, (some ⟨(-30689), 9459, (-136378), 95408⟩)⟩ (.node .empty ⟨(-93), 22800, (some ⟨(-35255), 11321, (-149725), 108755⟩)⟩ .empty)) ⟨(-91), 38128, (some ⟨(-40894), 13890, (-164460), 123490⟩)⟩ (.node (.node .empty ⟨(-89), 55255, (some ⟨(-47016), 16674, (-181477), 140507⟩)⟩ .empty) ⟨(-87), 75388, (some ⟨(-53954), 19938, (-200970), 160000⟩)⟩ (.node .empty ⟨(-86), 86855, (some ⟨(-57957), 21960, (-211555), 170585⟩)⟩ .empty)))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-84), 111838, (some ⟨(-65842), 25571, (-235878), 194908⟩)⟩ .empty) ⟨(-83), 125514, (some ⟨(-71751), 29247, (-247790), 206820⟩)⟩ .empty) ⟨(-82), 135750, (some ⟨(-102659), 42914, (-223472), 182502⟩)⟩ (.node .empty ⟨(-81), 146546, (some ⟨(-238690), 99036, (-40970), 0⟩)⟩ .empty)) ⟨(-80), 153689, (some ⟨(-243897), 97546, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-79), 160839, (some ⟨(-249934), 98328, (-40970), 0⟩)⟩ .empty) ⟨(-78), 168737, (some ⟨(-255041), 97357, (-40970), 0⟩)⟩ (.node .empty ⟨(-77), 176607, (some ⟨(-260773), 97790, (-40970), 0⟩)⟩ .empty)))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-85), 98986, (some ⟨(-62163), 24088, (-222922), 181952⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-85), 98986, (some ⟨(-62163), 24088, (-222922), 181952⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-102), (-29173), (some ⟨(-19236), 5356, (-99777), 58807⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-102), (-29173), (some ⟨(-19236), 5356, (-99777), 58807⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-75), 192505, (some ⟨(-271956), 98418, (-40970), 0⟩)⟩ .empty) ⟨(-74), 200458, (some ⟨(-277537), 98743, (-40970), 0⟩)⟩ .empty) ⟨(-73), 208243, (some ⟨(-283938), 100213, (-40970), 0⟩)⟩ (.node .empty ⟨(-72), 216135, (some ⟨(-290209), 101455, (-40970), 0⟩)⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-70), 232087, (some ⟨(-302820), 103824, (-40970), 0⟩)⟩ .empty) ⟨(-69), 240192, (some ⟨(-308011), 103542, (-40970), 0⟩)⟩ .empty) ⟨(-68), 248279, (some ⟨(-314480), 104827, (-40970), 0⟩)⟩ (.node .empty ⟨(-67), 256436, (some ⟨(-320403), 105443, (-40970), 0⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-71), 224185, (some ⟨(-295500), 101314, (-40970), 0⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-71), 224185, (some ⟨(-295500), 101314, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-65), 272502, (some ⟨(-338165), 111177, (-33376), (-7594)⟩)⟩ .empty) ⟨(-64), 277928, (some ⟨(-353916), 116356, (-10237), (-30733)⟩)⟩ .empty) ⟨(-63), 284490, (some ⟨(-362207), 117103, 0, (-40970)⟩)⟩ (.node .empty ⟨(-62), 292086, (some ⟨(-367086), 117103, 0, (-40970)⟩)⟩ .empty)) ⟨(-61), 299800, (some ⟨(-370796), 115883, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-60), 307576, (some ⟨(-375625), 115883, 0, (-40970)⟩)⟩ .empty) ⟨(-59), 315475, (some ⟨(-378316), 113827, 0, (-40970)⟩)⟩ (.node .empty ⟨(-58), 324743, (some ⟨(-365813), 71243, 0, (-26295)⟩)⟩ .empty)))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-66), 264523, (some ⟨(-329108), 108200, (-37428), (-3542)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-66), 264523, (some ⟨(-329108), 108200, (-37428), (-3542)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-56), 338966, (some ⟨(-348218), 640, 0, (-462)⟩)⟩ .empty) ⟨(-55), 344776, (some ⟨(-346415), (-5021), 0, 0⟩)⟩ .empty) ⟨(-54), 350547, (some ⟨(-346022), (-8310), 0, 0⟩)⟩ (.node .empty ⟨(-53), 356039, (some ⟨(-343675), (-13082), 0, 0⟩)⟩ .empty)) ⟨(-52), 361413, (some ⟨(-341357), (-17527), 0, 0⟩)⟩ (.node (.node .empty ⟨(-51), 366650, (some ⟨(-339355), (-21539), 0, 0⟩)⟩ .empty) ⟨(-50), 370836, (some ⟨(-325402), (-34012), 0, 0⟩)⟩ (.node .empty ⟨(-49), 376066, (some ⟨(-312350), (-44823), 0, 0⟩)⟩ .empty)))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-45), 382681, (some ⟨(-228025), (-201628), 0, 46919⟩)⟩ .empty) ⟨(-42), 390116, (some ⟨(-231974), (-205536), 0, 49162⟩)⟩ .empty) ⟨(-39), 397661, (some ⟨(-235859), (-210562), 0, 51807⟩)⟩ (.node .empty ⟨(-36), 405294, (some ⟨(-239638), (-216910), 0, 54945⟩)⟩ .empty)) ⟨(-33), 413382, (some ⟨(-228421), (-227040), (-6815), 62350⟩)⟩ (.node (.node .empty ⟨(-30), 421834, (some ⟨(-220365), (-236511), (-12655), 69419⟩)⟩ .empty) ⟨(-27), 430844, (some ⟨(-212674), (-242697), (-17863), 74317⟩)⟩ (.node .empty ⟨(-25), 437205, (some ⟨(-205048), (-249145), (-23298), 80078⟩)⟩ .empty)))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-47), 379159, (some ⟨(-224603), (-197025), 0, 44142⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-47), 379159, (some ⟨(-224603), (-197025), 0, 44142⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-57), 332823, (some ⟨(-349288), 15542, 0, (-6224)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-57), 332823, (some ⟨(-349288), 15542, 0, (-6224)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-76), 184890, (some ⟨(-265381), 96502, (-40970), 0⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-76), 184890, (some ⟨(-265381), 96502, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-21), 450227, (some ⟨(-192494), (-253396), (-30445), 84366⟩)⟩ .empty) ⟨(-19), 455997, (some ⟨(-189422), (-254610), (-31345), 84137⟩)⟩ .empty) ⟨(-17), 463451, (some ⟨(-181073), (-255185), (-35446), 85749⟩)⟩ (.node .empty ⟨(-16), 468077, (some ⟨(-178967), (-253823), (-35490), 84237⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-14), 476239, (some ⟨(-170196), (-254943), (-39845), 86429⟩)⟩ .empty) ⟨(-13), 480409, (some ⟨(-167964), (-253860), (-39832), 85030⟩)⟩ .empty) ⟨(-12), 484325, (some ⟨(-165847), (-252760), (-39624), 83469⟩)⟩ (.node .empty ⟨(-11), 488083, (some ⟨(-163315), (-252036), (-39757), 82360⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-15), 472382, (some ⟨(-176254), (-253037), (-36054), 83413⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-15), 472382, (some ⟨(-176254), (-253037), (-36054), 83413⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-9), 495980, (some ⟨(-154551), (-253395), (-43633), 84411⟩)⟩ .empty) ⟨(-8), 499692, (some ⟨(-152278), (-252590), (-43263), 82869⟩)⟩ .empty) ⟨(-7), 503628, (some ⟨(-149071), (-247778), (-42577), 79235⟩)⟩ (.node .empty ⟨(-6), 507293, (some ⟨(-146489), (-247312), (-42388), 78024⟩)⟩ .empty)) ⟨(-5), 511205, (some ⟨(-143817), (-242948), (-41203), 74259⟩)⟩ (.node (.node .empty ⟨(-4), 514907, (some ⟨(-139590), (-242037), (-42250), 73936⟩)⟩ .empty) ⟨(-3), 518782, (some ⟨(-132783), (-240903), (-45704), 75626⟩)⟩ (.node .empty ⟨(-2), 522418, (some ⟨(-127719), (-237104), (-46966), 74383⟩)⟩ .empty)))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-10), 492036, (some ⟨(-157008), (-254120), (-43718), 85682⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-10), 492036, (some ⟨(-157008), (-254120), (-43718), 85682⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node (.node .empty ⟨0, 529342, (some ⟨(-118198), (-229497), (-49217), 71901⟩)⟩ .empty) ⟨1, 533169, (some ⟨(-113730), (-225962), (-50274), 70817⟩)⟩ .empty) ⟨2, 537113, (some ⟨(-109404), (-222386), (-51288), 69747⟩)⟩ (.node .empty ⟨3, 541201, (some ⟨(-118948), (-209266), (-35769), 50313⟩)⟩ .empty)) ⟨4, 544636, (some ⟨(-118298), (-201508), (-31429), 42936⟩)⟩ (.node (.node .empty ⟨5, 547909, (some ⟨(-112603), (-195682), (-32804), 41517⟩)⟩ .empty) ⟨6, 551059, (some ⟨(-108764), (-189150), (-32188), 38134⟩)⟩ (.node .empty ⟨7, 554215, (some ⟨(-105114), (-181509), (-31342), 34268⟩)⟩ .empty)))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node (.node .empty ⟨9, 560273, (some ⟨(-98823), (-164798), (-28870), 25690⟩)⟩ .empty) ⟨10, 563171, (some ⟨(-95994), (-157282), (-27682), 21871⟩)⟩ .empty) ⟨11, 566037, (some ⟨(-93703), (-147353), (-25808), 16795⟩)⟩ (.node .empty ⟨12, 568771, (some ⟨(-91667), (-138265), (-23971), 12124⟩)⟩ .empty)) ⟨13, 571459, (some ⟨(-89953), (-128643), (-21957), 7255⟩)⟩ (.node (.node .empty ⟨14, 574255, (some ⟨(-88658), (-119021), (-19706), 2282⟩)⟩ .empty) ⟨15, 576763, (some ⟨(-86324), (-112946), (-19204), 0⟩)⟩ (.node .empty ⟨16, 579320, (some ⟨(-83535), (-112275), (-19609), 0⟩)⟩ .empty)))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨8, 557251, (some ⟨(-101798), (-173853), (-30299), 30325⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨8, 557251, (some ⟨(-101798), (-173853), (-30299), 30325⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-1), 525937, (some ⟨(-122867), (-233296), (-48127), 73132⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-1), 525937, (some ⟨(-122867), (-233296), (-48127), 73132⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node (.node .empty ⟨20, 588698, (some ⟨(-72706), (-108880), (-21309), 1⟩)⟩ .empty) ⟨22, 593983, (some ⟨(-66189), (-113418), (-23333), 2645⟩)⟩ .empty) ⟨24, 598693, (some ⟨(-63301), (-105777), (-22022), 1⟩)⟩ (.node .empty ⟨26, 603080, (some ⟨(-58976), (-102797), (-22608), 0⟩)⟩ .empty)) ⟨28, 607180, (some ⟨(-54930), (-100051), (-23150), 0⟩)⟩ (.node (.node .empty ⟨30, 611005, (some ⟨(-51151), (-97376), (-23675), 0⟩)⟩ .empty) ⟨32, 614462, (some ⟨(-47409), (-95589), (-24051), 1⟩)⟩ (.node .empty ⟨34, 617433, (some ⟨(-41924), (-99808), (-23462), 1⟩)⟩ .empty)))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node (.node .empty ⟨38, 623485, (some ⟨(-35140), (-94376), (-24509), 1⟩)⟩ .empty) ⟨40, 626258, (some ⟨(-32235), (-91521), (-25045), 1⟩)⟩ .empty) ⟨42, 628874, (some ⟨(-29369), (-89176), (-25495), 0⟩)⟩ (.node .empty ⟨44, 631345, (some ⟨(-26696), (-86919), (-25927), 0⟩)⟩ .empty)) ⟨46, 633520, (some ⟨(-39943), (-65454), (-11780), (-17448)⟩)⟩ (.node (.node .empty ⟨48, 635450, (some ⟨(-38304), (-63327), (-11401), (-18216)⟩)⟩ .empty) ⟨50, 637272, (some ⟨(-36721), (-61398), (-11058), (-18913)⟩)⟩ (.node .empty ⟨52, 639067, (some ⟨(-34962), (-59876), (-10983), (-19279)⟩)⟩ .empty)))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨36, 620547, (some ⟨(-38319), (-97290), (-23957), 1⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨36, 620547, (some ⟨(-38319), (-97290), (-23957), 1⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node (.node .empty ⟨57, 643378, (some ⟨(-27699), (-59618), (-14028), (-16428)⟩)⟩ .empty) ⟨60, 645195, (some ⟨(-25823), (-80651), (-18411), 0⟩)⟩ .empty) ⟨63, 647264, (some ⟨(-20925), (-79953), (-19700), 0⟩)⟩ (.node .empty ⟨66, 649388, (some ⟨(-16038), (-78879), (-21093), 0⟩)⟩ .empty)) ⟨69, 651548, (some ⟨(-11444), (-77899), (-22287), 0⟩)⟩ (.node (.node .empty ⟨72, 653726, (some ⟨(-7109), (-77044), (-23301), 0⟩)⟩ .empty) ⟨75, 655903, (some ⟨(-2686), (-75524), (-24571), 0⟩)⟩ (.node .empty ⟨78, 658064, (some ⟨1495, (-74024), (-25715), 0⟩)⟩ .empty)))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node (.node .empty ⟨84, 662319, (some ⟨9382, (-70228), (-28065), 0⟩)⟩ .empty) ⟨88, 665052, (some ⟨14142, (-67415), (-29533), 0⟩)⟩ .empty) ⟨92, 667712, (some ⟨18398, (-65868), (-30375), 0⟩)⟩ (.node .empty ⟨96, 670412, (some ⟨22380, (-66603), (-30336), 1⟩)⟩ .empty)) ⟨100, 673211, (some ⟨26328, (-67464), (-30274), 0⟩)⟩ (.node (.node .empty ⟨105, 676228, (some ⟨29134, (-60649), (-31469), 1⟩)⟩ .empty) ⟨111, 679624, (some ⟨31046, (-53409), (-32715), 0⟩)⟩ (.node .empty ⟨121, 683258, (some ⟨14185, (-23818), (-15392), (-21903)⟩)⟩ .empty)))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨81, 660210, (some ⟨5673, (-71704), (-27135), 0⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨81, 660210, (some ⟨5673, (-71704), (-27135), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨54, 640867, (some ⟨(-33049), (-58690), (-11150), (-19349)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨54, 640867, (some ⟨(-33049), (-58690), (-11150), (-19349)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨18, 584156, (some ⟨(-77920), (-109870), (-20658), 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨18, 584156, (some ⟨(-77920), (-109870), (-20658), 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-23), 443668, (some ⟨(-200104), (-253053), (-26554), 83059⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-23), 443668, (some ⟨(-200104), (-253053), (-26554), 83059⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 9 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-267), (-168457), (some ⟨4995, (-9590), (-5937), (-31764)⟩)⟩ .empty) ⟨(-190), (-166923), (some ⟨8699, (-17875), (-12869), (-21963)⟩)⟩ (.node .empty ⟨(-180), (-165593), (some ⟨11205, (-22887), (-17783), (-15336)⟩)⟩ .empty)) ⟨(-171), (-162251), (some ⟨9057, (-18074), (-22968), (-11827)⟩)⟩ (.node (.node .empty ⟨(-162), (-155624), (some ⟨7590, (-17632), (-30787), (-4007)⟩)⟩ .empty) ⟨(-153), (-145345), (some ⟨(-2007), (-3963), (-39182), 0⟩)⟩ (.node .empty ⟨(-145), (-128206), (some ⟨(-11591), 3783, (-50757), 9787⟩)⟩ .empty)))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-133), (-83390), (some ⟨(-28131), 9926, (-83471), 42501⟩)⟩ .empty) ⟨(-129), (-61798), (some ⟨(-36032), 12968, (-100611), 59641⟩)⟩ (.node .empty ⟨(-125), (-35270), (some ⟨(-48061), 19352, (-120550), 79580⟩)⟩ .empty)) ⟨(-122), (-27809), (some ⟨(-122533), 50563, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-119), (-13671), (some ⟨(-133491), 50210, (-40970), 0⟩)⟩ .empty) ⟨(-116), 482, (some ⟨(-144253), 50913, (-40970), 0⟩)⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-138), (-105026), (some ⟨(-19956), 6736, (-67256), 26286⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-138), (-105026), (some ⟨(-19956), 6736, (-67256), 26286⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-110), 31362, (some ⟨(-167718), 55378, (-40970), 0⟩)⟩ .empty) ⟨(-107), 47649, (some ⟨(-182662), 60007, (-37534), (-3436)⟩)⟩ (.node .empty ⟨(-105), 58666, (some ⟨(-192507), 62916, (-35980), (-4990)⟩)⟩ .empty)) ⟨(-103), 69694, (some ⟨(-203408), 66668, (-33831), (-7139)⟩)⟩ (.node (.node .empty ⟨(-101), 80950, (some ⟨(-213770), 69700, (-32089), (-8881)⟩)⟩ .empty) ⟨(-99), 92376, (some ⟨(-225969), 73993, (-28067), (-12903)⟩)⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-95), 113535, (some ⟨(-256070), 83623, 0, (-40970)⟩)⟩ .empty) ⟨(-94), 118906, (some ⟨(-259554), 83623, 0, (-40970)⟩)⟩ (.node .empty ⟨(-93), 124350, (some ⟨(-263038), 83623, 0, (-40970)⟩)⟩ .empty)) ⟨(-92), 129866, (some ⟨(-266523), 83623, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-91), 135455, (some ⟨(-270007), 83623, 0, (-40970)⟩)⟩ .empty) ⟨(-90), 141116, (some ⟨(-273491), 83623, 0, (-40970)⟩)⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-97), 103329, (some ⟨(-241355), 78912, (-13969), (-27001)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-97), 103329, (some ⟨(-241355), 78912, (-13969), (-27001)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-113), 15653, (some ⟨(-156036), 53320, (-40970), 0⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-113), 15653, (some ⟨(-156036), 53320, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-88), 151755, (some ⟨(-274025), 69464, 0, (-36449)⟩)⟩ .empty) ⟨(-87), 157916, (some ⟨(-264075), 33304, 0, (-23294)⟩)⟩ (.node .empty ⟨(-86), 162687, (some ⟨(-257645), 6912, 0, (-13542)⟩)⟩ .empty)) ⟨(-85), 167205, (some ⟨(-258134), (-494), 0, (-10591)⟩)⟩ (.node (.node .empty ⟨(-84), 171472, (some ⟨(-258414), (-8680), 0, (-7292)⟩)⟩ .empty) ⟨(-83), 175772, (some ⟨(-260472), (-11761), 0, (-5869)⟩)⟩ (.node .empty ⟨(-82), 179798, (some ⟨(-260222), (-21112), 0, (-2169)⟩)⟩ .empty)))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-80), 187477, (some ⟨(-258102), (-31484), 0, 0⟩)⟩ .empty) ⟨(-79), 191597, (some ⟨(-259920), (-31945), 0, 0⟩)⟩ (.node .empty ⟨(-78), 195094, (some ⟨(-253391), (-39391), 0, 0⟩)⟩ .empty)) ⟨(-77), 198998, (some ⟨(-254146), (-40527), 0, 0⟩)⟩ (.node (.node .empty ⟨(-76), 202918, (some ⟨(-248379), (-46731), 0, 0⟩)⟩ .empty) ⟨(-74), 208878, (some ⟨(-223629), (-67003), 0, 0⟩)⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-81), 183959, (some ⟨(-262055), (-24714), 0, (-538)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-81), 183959, (some ⟨(-262055), (-24714), 0, (-538)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-68), 224630, (some ⟨(-207638), (-114636), 0, 15462⟩)⟩ .empty) ⟨(-65), 232285, (some ⟨(-212461), (-119702), 0, 18246⟩)⟩ (.node .empty ⟨(-62), 240492, (some ⟨(-216224), (-122861), 0, 19653⟩)⟩ .empty)) ⟨(-59), 249296, (some ⟨(-218263), (-128535), (-966), 22692⟩)⟩ (.node (.node .empty ⟨(-56), 258722, (some ⟨(-214888), (-134596), (-4420), 26826⟩)⟩ .empty) ⟨(-53), 268556, (some ⟨(-209030), (-138445), (-8879), 30241⟩)⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-47), 290084, (some ⟨(-203017), (-144378), (-14155), 34137⟩)⟩ .empty) ⟨(-45), 297314, (some ⟨(-205818), (-142212), (-11167), 29763⟩)⟩ (.node .empty ⟨(-43), 304725, (some ⟨(-203156), (-141562), (-11629), 28391⟩)⟩ .empty)) ⟨(-41), 312377, (some ⟨(-199515), (-138517), (-11847), 25565⟩)⟩ (.node (.node .empty ⟨(-39), 320222, (some ⟨(-195121), (-139623), (-13517), 26024⟩)⟩ .empty) ⟨(-37), 328265, (some ⟨(-192018), (-139763), (-13703), 24861⟩)⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-50), 279228, (some ⟨(-205468), (-143941), (-12574), 34351⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-50), 279228, (some ⟨(-205468), (-143941), (-12574), 34351⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-71), 217508, (some ⟨(-203456), (-112505), 0, 14240⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-71), 217508, (some ⟨(-203456), (-112505), 0, 14240⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-89), 146503, (some ⟨(-275642), 82343, 0, (-40970)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-89), 146503, (some ⟨(-275642), 82343, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-33), 343939, (some ⟨(-183121), (-136262), (-14607), 21277⟩)⟩ .empty) ⟨(-31), 351625, (some ⟨(-179376), (-133966), (-13957), 18433⟩)⟩ (.node .empty ⟨(-29), 359218, (some ⟨(-173053), (-130925), (-15450), 17227⟩)⟩ .empty)) ⟨(-27), 366756, (some ⟨(-167992), (-126183), (-15393), 14154⟩)⟩ (.node (.node .empty ⟨(-25), 374514, (some ⟨(-162679), (-122205), (-15858), 12012⟩)⟩ .empty) ⟨(-23), 381829, (some ⟨(-155904), (-122931), (-18994), 14158⟩)⟩ (.node .empty ⟨(-21), 389070, (some ⟨(-150653), (-115029), (-19147), 10620⟩)⟩ .empty)))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-17), 402850, (some ⟨(-144498), (-101288), (-15584), 1311⟩)⟩ .empty) ⟨(-15), 409442, (some ⟨(-140915), (-100060), (-15269), 0⟩)⟩ (.node .empty ⟨(-13), 415933, (some ⟨(-136257), (-98998), (-16255), 0⟩)⟩ .empty)) ⟨(-11), 422342, (some ⟨(-131652), (-97723), (-17255), 0⟩)⟩ (.node (.node .empty ⟨(-9), 428505, (some ⟨(-127215), (-96724), (-18122), 0⟩)⟩ .empty) ⟨(-7), 434188, (some ⟨(-123356), (-99589), (-17838), 0⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-19), 396060, (some ⟨(-147755), (-105518), (-16674), 4368⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-19), 396060, (some ⟨(-147755), (-105518), (-16674), 4368⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-3), 445741, (some ⟨(-114269), (-96959), (-19624), 0⟩)⟩ .empty) ⟨(-2), 448528, (some ⟨(-112068), (-97182), (-19810), 0⟩)⟩ (.node .empty ⟨(-1), 451361, (some ⟨(-109858), (-97326), (-20014), 0⟩)⟩ .empty)) ⟨0, 454161, (some ⟨(-107728), (-95527), (-20713), 0⟩)⟩ (.node (.node .empty ⟨1, 456842, (some ⟨(-105543), (-95592), (-20923), 0⟩)⟩ .empty) ⟨2, 459565, (some ⟨(-103356), (-95652), (-21130), 0⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨4, 464827, (some ⟨(-99222), (-93948), (-21974), 0⟩)⟩ .empty) ⟨5, 467442, (some ⟨(-97089), (-93808), (-22212), 0⟩)⟩ (.node .empty ⟨6, 469951, (some ⟨(-94935), (-93832), (-22405), 0⟩)⟩ .empty)) ⟨7, 472489, (some ⟨(-93169), (-91981), (-23032), 0⟩)⟩ (.node (.node .empty ⟨8, 474992, (some ⟨(-91054), (-91953), (-23225), 0⟩)⟩ .empty) ⟨9, 477374, (some ⟨(-88873), (-92181), (-23357), 0⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨3, 462257, (some ⟨(-101393), (-93824), (-21796), 0⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨3, 462257, (some ⟨(-101393), (-93824), (-21796), 0⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-5), 439902, (some ⟨(-118773), (-98558), (-18675), 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-5), 439902, (some ⟨(-118773), (-98558), (-18675), 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨11, 482012, (some ⟨(-84267), (-93142), (-23506), 0⟩)⟩ .empty) ⟨12, 484246, (some ⟨(-82133), (-92918), (-23734), 0⟩)⟩ (.node .empty ⟨13, 486501, (some ⟨(-79571), (-94143), (-23622), 1⟩)⟩ .empty)) ⟨15, 491063, (some ⟨(-76482), (-91923), (-24056), 0⟩)⟩ (.node (.node .empty ⟨17, 495779, (some ⟨(-73584), (-89762), (-24477), 1⟩)⟩ .empty) ⟨19, 500410, (some ⟨(-70185), (-88951), (-24683), 1⟩)⟩ (.node .empty ⟨21, 504328, (some ⟨(-89641), (-59651), (-5219), (-23941)⟩)⟩ .empty)))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨25, 511160, (some ⟨(-84983), (-57932), (-5060), (-24484)⟩)⟩ .empty) ⟨27, 514430, (some ⟨(-81933), (-58019), (-5794), (-23799)⟩)⟩ (.node .empty ⟨30, 519163, (some ⟨(-77346), (-58243), (-7108), (-22543)⟩)⟩ .empty)) ⟨33, 523623, (some ⟨(-78437), (-73636), (-8895), (-10084)⟩)⟩ (.node (.node .empty ⟨37, 528596, (some ⟨(-68616), (-83134), (-16292), 0⟩)⟩ .empty) ⟨41, 534462, (some ⟨(-60640), (-81198), (-19003), 0⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨23, 507789, (some ⟨(-88029), (-57902), (-4421), (-25064)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨23, 507789, (some ⟨(-88029), (-57902), (-4421), (-25064)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨48, 545147, (some ⟨(-48101), (-77282), (-23022), 0⟩)⟩ .empty) ⟨51, 549750, (some ⟨(-43261), (-75848), (-24340), 0⟩)⟩ (.node .empty ⟨54, 554084, (some ⟨(-38647), (-74267), (-25593), 0⟩)⟩ .empty)) ⟨57, 558401, (some ⟨(-34268), (-72624), (-26757), 0⟩)⟩ (.node (.node .empty ⟨60, 562708, (some ⟨(-30155), (-70474), (-28010), 0⟩)⟩ .empty) ⟨63, 567115, (some ⟨(-26333), (-68915), (-28936), 1⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨69, 576370, (some ⟨(-18690), (-71082), (-28734), 1⟩)⟩ .empty) ⟨72, 580436, (some ⟨(-16010), (-68600), (-29203), 0⟩)⟩ (.node .empty ⟨76, 586106, (some ⟨(-12505), (-66062), (-29699), 0⟩)⟩ .empty)) ⟨81, 591789, (some ⟨(-8362), (-63393), (-30230), 0⟩)⟩ (.node (.node .empty ⟨88, 598936, (some ⟨(-4087), (-59451), (-27554), (-3422)⟩)⟩ .empty) ⟨104, 609318, (some ⟨(-5968), (-37098), (-15552), (-19110)⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨66, 571716, (some ⟨(-22530), (-70126), (-28813), 1⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨66, 571716, (some ⟨(-22530), (-70126), (-28813), 1⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨45, 540442, (some ⟨(-53283), (-79068), (-21379), 0⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨45, 540442, (some ⟨(-53283), (-79068), (-21379), 0⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨10, 479803, (some ⟨(-87263), (-90322), (-23952), 0⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨10, 479803, (some ⟨(-87263), (-90322), (-23952), 0⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-35), 336072, (some ⟨(-186337), (-138822), (-15524), 24527⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-35), 336072, (some ⟨(-186337), (-138822), (-15524), 24527⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 9 c d
def g4llll : Staircase := (.node (.node (.node .empty ⟨(-192), (-69432), none⟩ .empty) ⟨(-191), (-68090), none⟩ .empty) ⟨(-190), (-66734), none⟩ (.node .empty ⟨(-189), (-65362), none⟩ .empty))
private theorem g4llll_ok : g4llll.pass checker4 = true := by decide +kernel
def g4lllr : Staircase := (.node (.node (.node .empty ⟨(-187), (-62569), none⟩ .empty) ⟨(-186), (-61149), none⟩ .empty) ⟨(-185), (-59712), none⟩ (.node .empty ⟨(-184), (-58258), none⟩ .empty))
private theorem g4lllr_ok : g4lllr.pass checker4 = true := by decide +kernel
def g4lll : Staircase := .node g4llll ⟨(-188), (-63974), none⟩ g4lllr
private theorem g4lll_point : checker4 ⟨(-188), (-63974), none⟩ = true := by decide +kernel
private theorem g4lll_ok : g4lll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lll_point,g4llll_ok⟩,g4lllr_ok⟩
def g4llrl : Staircase := (.node (.node (.node .empty ⟨(-182), (-55298), none⟩ .empty) ⟨(-181), (-53792), none⟩ .empty) ⟨(-180), (-52269), none⟩ (.node .empty ⟨(-179), (-50727), none⟩ .empty))
private theorem g4llrl_ok : g4llrl.pass checker4 = true := by decide +kernel
def g4llrr : Staircase := (.node (.node (.node .empty ⟨(-177), (-47589), none⟩ .empty) ⟨(-176), (-45992), none⟩ .empty) ⟨(-175), (-44376), none⟩ (.node .empty ⟨(-174), (-42741), none⟩ .empty))
private theorem g4llrr_ok : g4llrr.pass checker4 = true := by decide +kernel
def g4llr : Staircase := .node g4llrl ⟨(-178), (-49167), none⟩ g4llrr
private theorem g4llr_point : checker4 ⟨(-178), (-49167), none⟩ = true := by decide +kernel
private theorem g4llr_ok : g4llr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4llr_point,g4llrl_ok⟩,g4llrr_ok⟩
def g4ll : Staircase := .node g4lll ⟨(-183), (-56787), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-183), (-56787), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrll : Staircase := (.node (.node (.node .empty ⟨(-172), (-39411), none⟩ .empty) ⟨(-171), (-37716), none⟩ .empty) ⟨(-170), (-36001), none⟩ (.node .empty ⟨(-169), (-34265), none⟩ .empty))
private theorem g4lrll_ok : g4lrll.pass checker4 = true := by decide +kernel
def g4lrlr : Staircase := (.node (.node (.node .empty ⟨(-167), (-30731), none⟩ .empty) ⟨(-166), (-28931), none⟩ .empty) ⟨(-165), (-27110), none⟩ (.node .empty ⟨(-164), (-25267), none⟩ .empty))
private theorem g4lrlr_ok : g4lrlr.pass checker4 = true := by decide +kernel
def g4lrl : Staircase := .node g4lrll ⟨(-168), (-32508), none⟩ g4lrlr
private theorem g4lrl_point : checker4 ⟨(-168), (-32508), none⟩ = true := by decide +kernel
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lrl_point,g4lrll_ok⟩,g4lrlr_ok⟩
def g4lrrl : Staircase := (.node (.node (.node .empty ⟨(-162), (-21513), none⟩ .empty) ⟨(-161), (-19601), none⟩ .empty) ⟨(-160), (-17667), none⟩ (.node .empty ⟨(-159), (-15709), none⟩ .empty))
private theorem g4lrrl_ok : g4lrrl.pass checker4 = true := by decide +kernel
def g4lrrr : Staircase := (.node (.node (.node .empty ⟨(-157), (-11720), none⟩ .empty) ⟨(-156), (-9689), none⟩ .empty) ⟨(-155), (-7633), none⟩ (.node .empty ⟨(-154), (-5552), none⟩ .empty))
private theorem g4lrrr_ok : g4lrrr.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := .node g4lrrl ⟨(-158), (-13726), none⟩ g4lrrr
private theorem g4lrr_point : checker4 ⟨(-158), (-13726), none⟩ = true := by decide +kernel
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lrr_point,g4lrrl_ok⟩,g4lrrr_ok⟩
def g4lr : Staircase := .node g4lrl ⟨(-163), (-23401), none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-163), (-23401), none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-173), (-41086), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-173), (-41086), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rlll : Staircase := (.node (.node (.node .empty ⟨(-152), (-1313), none⟩ .empty) ⟨(-122), (-722), (some ⟨(-193777), 59915, 0, (-40970)⟩)⟩ .empty) ⟨(-106), 50639, (some ⟨(-194081), (-40827), 0, (-2411)⟩)⟩ (.node .empty ⟨(-93), 84637, (some ⟨(-181355), (-69797), 0, 0⟩)⟩ .empty))
private theorem g4rlll_ok : g4rlll.pass checker4 = true := by decide +kernel
def g4rllr : Staircase := (.node (.node (.node .empty ⟨(-75), 139033, (some ⟨(-183503), (-72225), (-5504), 0⟩)⟩ .empty) ⟨(-69), 160288, (some ⟨(-175463), (-70339), (-10116), 0⟩)⟩ .empty) ⟨(-64), 178439, (some ⟨(-170841), (-70475), (-12393), 0⟩)⟩ (.node .empty ⟨(-60), 192894, (some ⟨(-167614), (-71941), (-13431), 0⟩)⟩ .empty))
private theorem g4rllr_ok : g4rllr.pass checker4 = true := by decide +kernel
def g4rll : Staircase := .node g4rlll ⟨(-83), 113439, (some ⟨(-190606), (-72521), (-164), 0⟩)⟩ g4rllr
private theorem g4rll_point : checker4 ⟨(-83), 113439, (some ⟨(-190606), (-72521), (-164), 0⟩)⟩ = true := by decide +kernel
private theorem g4rll_ok : g4rll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rll_point,g4rlll_ok⟩,g4rllr_ok⟩
def g4rlrl : Staircase := (.node (.node (.node .empty ⟨(-53), 218049, (some ⟨(-159912), (-72049), (-16085), 0⟩)⟩ .empty) ⟨(-50), 228814, (some ⟨(-156319), (-71387), (-17351), 0⟩)⟩ .empty) ⟨(-47), 239159, (some ⟨(-153230), (-73279), (-17639), 0⟩)⟩ (.node .empty ⟨(-45), 245870, (some ⟨(-150792), (-73359), (-18232), 0⟩)⟩ .empty))
private theorem g4rlrl_ok : g4rlrl.pass checker4 = true := by decide +kernel
def g4rlrr : Staircase := (.node (.node (.node .empty ⟨(-41), 259476, (some ⟨(-145743), (-73027), (-19499), 0⟩)⟩ .empty) ⟨(-39), 266167, (some ⟨(-143199), (-73392), (-19930), 0⟩)⟩ .empty) ⟨(-37), 272619, (some ⟨(-140619), (-73119), (-20532), 0⟩)⟩ (.node .empty ⟨(-35), 278710, (some ⟨(-137979), (-73392), (-20953), 0⟩)⟩ .empty))
private theorem g4rlrr_ok : g4rlrr.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := .node g4rlrl ⟨(-43), 252498, (some ⟨(-148374), (-74211), (-18549), 0⟩)⟩ g4rlrr
private theorem g4rlr_point : checker4 ⟨(-43), 252498, (some ⟨(-148374), (-74211), (-18549), 0⟩)⟩ = true := by decide +kernel
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rlr_point,g4rlrl_ok⟩,g4rlrr_ok⟩
def g4rl : Staircase := .node g4rll ⟨(-56), 207264, (some ⟨(-163534), (-72642), (-14739), 0⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-56), 207264, (some ⟨(-163534), (-72642), (-14739), 0⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrll : Staircase := (.node (.node (.node .empty ⟨(-31), 291753, (some ⟨(-132771), (-72643), (-22098), 0⟩)⟩ .empty) ⟨(-29), 298246, (some ⟨(-130294), (-71711), (-22780), 0⟩)⟩ .empty) ⟨(-27), 304650, (some ⟨(-127284), (-73065), (-22849), 0⟩)⟩ (.node .empty ⟨(-25), 310937, (some ⟨(-125203), (-70759), (-23830), 0⟩)⟩ .empty))
private theorem g4rrll_ok : g4rrll.pass checker4 = true := by decide +kernel
def g4rrlr : Staircase := (.node (.node (.node .empty ⟨(-21), 323267, (some ⟨(-119121), (-72380), (-24195), 0⟩)⟩ .empty) ⟨(-19), 329298, (some ⟨(-120054), (-66093), (-22057), (-3882)⟩)⟩ .empty) ⟨(-17), 335469, (some ⟨(-121951), (-59781), (-17394), (-10182)⟩)⟩ (.node .empty ⟨(-15), 341314, (some ⟨(-123576), (-54135), (-12886), (-16122)⟩)⟩ .empty))
private theorem g4rrlr_ok : g4rrlr.pass checker4 = true := by decide +kernel
def g4rrl : Staircase := .node g4rrll ⟨(-23), 317111, (some ⟨(-121728), (-73049), (-23656), 0⟩)⟩ g4rrlr
private theorem g4rrl_point : checker4 ⟨(-23), 317111, (some ⟨(-121728), (-73049), (-23656), 0⟩)⟩ = true := by decide +kernel
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rrl_point,g4rrll_ok⟩,g4rrlr_ok⟩
def g4rrr : Staircase := (.node (.node (.node (.node .empty ⟨(-9), 359314, (some ⟨(-125399), (-44504), (-640), (-30300)⟩)⟩ .empty) ⟨(-5), 368333, (some ⟨(-120029), (-45645), (-1541), (-29320)⟩)⟩ .empty) ⟨0, 378906, (some ⟨(-113691), (-46510), (-2780), (-28069)⟩)⟩ (.node .empty ⟨7, 394540, (some ⟨(-115421), (-74942), (-4765), (-6469)⟩)⟩ .empty)) ⟨17, 413655, (some ⟨(-94431), (-76272), (-16837), 0⟩)⟩ (.node (.node .empty ⟨30, 439907, (some ⟨(-74547), (-70169), (-23751), 0⟩)⟩ .empty) ⟨50, 482805, (some ⟨(-50694), (-63614), (-26700), (-2611)⟩)⟩ (.node .empty ⟨75, 528131, (some ⟨(-33594), (-50860), (-16324), (-15469)⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-12), 349454, (some ⟨(-122566), (-52145), (-7071), (-22654)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-12), 349454, (some ⟨(-122566), (-52145), (-7071), (-22654)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-33), 285174, (some ⟨(-135489), (-72152), (-21778), 0⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-33), 285174, (some ⟨(-135489), (-72152), (-21778), 0⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-153), (-3445), none⟩ g4r
private theorem g4_point : checker4 ⟨(-153), (-3445), none⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box031
