module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box006
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨2500,3125,10250,10500⟩
def d : ℤ := 144
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-575), (-41967), (some ⟨2823, (-22582), (-2857), (-25547)⟩)⟩ .empty) ⟨(-479), (-41943), (some ⟨5363, (-42906), (-5428), (-11667)⟩)⟩ .empty) ⟨(-435), (-41920), (some ⟨7844, (-59754), (-7972), 0⟩)⟩ (.node (.node .empty ⟨(-416), (-41722), (some ⟨9668, (-67909), (-9932), 6018⟩)⟩ .empty) ⟨(-407), (-41621), (some ⟨10484, (-73644), (-10771), 9986⟩)⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-383), (-41268), (some ⟨13213, (-91694), (-13635), 22660⟩)⟩ .empty) ⟨(-369), (-41007), (some ⟨15227, (-105672), (-15714), 32360⟩)⟩ .empty) ⟨(-362), (-40853), (some ⟨16392, (-113755), (-16916), 37969⟩)⟩ (.node (.node .empty ⟨(-356), (-40709), (some ⟨17534, (-120234), (-18175), 42708⟩)⟩ .empty) ⟨(-349), (-40516), (some ⟨18944, (-129903), (-19636), 49436⟩)⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-394), (-41449), (some ⟨11876, (-82413), (-12255), 16220⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-394), (-41449), (some ⟨11876, (-82413), (-12255), 16220⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-333), (-40015), (some ⟨23040, (-156130), (-23816), 67598⟩)⟩ .empty) ⟨(-323), (-39624), (some ⟨26037, (-176446), (-26915), 81725⟩)⟩ .empty) ⟨(-313), (-39159), (some ⟨29592, (-200532), (-30589), 98473⟩)⟩ (.node (.node .empty ⟨(-303), (-38607), (some ⟨33876, (-226891), (-35176), 117269⟩)⟩ .empty) ⟨(-291), (-37792), (some ⟨40144, (-268869), (-41684), 146546⟩)⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-271), (-35908), (some ⟨54651, (-361834), (-57003), 212129⟩)⟩ .empty) ⟨(-262), (-34750), (some ⟨63499, (-415632), (-66534), 250634⟩)⟩ .empty) ⟨(-258), (-34151), (some ⟨68081, (-445623), (-71335), 271675⟩)⟩ (.node (.node .empty ⟨(-253), (-33323), (some ⟨74370, (-481323), (-78277), 297739⟩)⟩ .empty) ⟨(-248), (-32383), (some ⟨81581, (-527998), (-85868), 330584⟩)⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-279), (-36756), (some ⟨48114, (-318554), (-50184), 181855⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-279), (-36756), (some ⟨48114, (-318554), (-50184), 181855⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-340), (-40251), (some ⟨21214, (-143760), (-21929), 58996⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-340), (-40251), (some ⟨21214, (-143760), (-21929), 58996⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-241), (-30843), (some ⟨93396, (-604463), (-98303), 384393⟩)⟩ .empty) ⟨(-236), (-29550), (some ⟨103050, (-659521), (-108966), 424556⟩)⟩ .empty) ⟨(-232), (-28378), (some ⟨112014, (-716889), (-118444), 465050⟩)⟩ (.node (.node .empty ⟨(-227), (-26711), (some ⟨124381, (-787303), (-132123), 516452⟩)⟩ .empty) ⟨(-223), (-25185), (some ⟨136027, (-861022), (-144494), 568647⟩)⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-213), (-20402), (some ⟨170922, (-1058634), (-183253), 713227⟩)⟩ .empty) ⟨(-207), (-16668), (some ⟨199168, (-1233579), (-213537), 837863⟩)⟩ .empty) ⟨(-202), (-12886), (some ⟨224964, (-1364016), (-243467), 936945⟩)⟩ (.node (.node .empty ⟨(-197), (-8323), (some ⟨259014, (-1570469), (-280317), 1084959⟩)⟩ .empty) ⟨(-192), (-2782), (some ⟨295808, (-1756581), (-323188), 1226502⟩)⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-218), (-22986), (some ⟨152143, (-952546), (-162368), 635543⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-218), (-22986), (some ⟨152143, (-952546), (-162368), 635543⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-183), 10645, (some ⟨387401, (-2254009), (-427337), 1596078⟩)⟩ .empty) ⟨(-179), 18550, (some ⟨435322, (-2482673), (-484877), 1774165⟩)⟩ .empty) ⟨(-175), 28083, (some ⟨491218, (-2747055), (-552528), 1981069⟩)⟩ (.node (.node .empty ⟨(-171), 39653, (some ⟨556871, (-3054888), (-632618), 2223155⟩)⟩ .empty) ⟨(-168), 49979, (some ⟨609586, (-3281563), (-699486), 2408206⟩)⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-162), 76086, (some ⟨741020, (-3810960), (-865587), 2842672⟩)⟩ .empty) ⟨(-159), 92556, (some ⟨790126, (-3923385), (-942461), 2972245⟩)⟩ .empty) ⟨(-156), 111827, (some ⟨856704, (-4146671), (-1038416), 3180630⟩)⟩ (.node .empty ⟨(-153), 134329, (some ⟨913041, (-4275641), (-1131119), 3333787⟩)⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-165), 62014, (some ⟨673854, (-3528546), (-779082), 2609691⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-165), 62014, (some ⟨673854, (-3528546), (-779082), 2609691⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-187), 4036, (some ⟨342850, (-2015116), (-376392), 1417801⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-187), 4036, (some ⟨342850, (-2015116), (-376392), 1417801⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-245), (-31758), (some ⟨86377, (-559035), (-90916), 352425⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-245), (-31758), (some ⟨86377, (-559035), (-90916), 352425⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-149), 170005, (some ⟨943350, (-4147798), (-1222830), 3343962⟩)⟩ .empty) ⟨(-147), 190423, (some ⟨938568, (-3975111), (-1253020), 3275484⟩)⟩ .empty) ⟨(-145), 212553, (some ⟨913816, (-3706746), (-1265594), 3139067⟩)⟩ (.node (.node .empty ⟨(-143), 236249, (some ⟨887707, (-3454858), (-1277340), 3011692⟩)⟩ .empty) ⟨(-142), 248601, (some ⟨840425, (-3163911), (-1250047), 2828001⟩)⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-140), 274060, (some ⟨737932, (-2591760), (-1185566), 2458347⟩)⟩ .empty) ⟨(-139), 287020, (some ⟨684161, (-2318098), (-1149581), 2277586⟩)⟩ .empty) ⟨(-138), 300023, (some ⟨609958, (-1973795), (-1091724), 2039227⟩)⟩ (.node (.node .empty ⟨(-137), 312956, (some ⟨543199, (-1682164), (-1040077), 1835672⟩)⟩ .empty) ⟨(-136), 325700, (some ⟨447083, (-1300604), (-955971), 1555014⟩)⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-141), 261224, (some ⟨795459, (-2899902), (-1224391), 2660944⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-141), 261224, (some ⟨795459, (-2899902), (-1224391), 2660944⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-134), 350090, (some ⟨262261, (-662555), (-788097), 1064507⟩)⟩ .empty) ⟨(-133), 361458, (some ⟨164840, (-379792), (-694387), 831709⟩)⟩ .empty) ⟨(-132), 372100, (some ⟨66402, (-135152), (-595985), 616385⟩)⟩ (.node (.node .empty ⟨(-131), 382016, (some ⟨0, 0, (-531292), 490322⟩)⟩ .empty) ⟨(-130), 391900, (some ⟨0, 0, (-543648), 502678⟩)⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-128), 404903, none⟩ .empty) ⟨(-127), 407994, none⟩ .empty) ⟨(-126), 411104, none⟩ (.node (.node .empty ⟨(-125), 414232, none⟩ .empty) ⟨(-124), 417030, (some ⟨(-451384), 123338, 0, 0⟩)⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-129), 400901, (some ⟨(-408596), 182726, (-40970), 0⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-129), 400901, (some ⟨(-408596), 182726, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-135), 338125, (some ⟨358836, (-979561), (-877818), 1313333⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-135), 338125, (some ⟨358836, (-979561), (-877818), 1313333⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-122), 421646, (some ⟨(-514186), (-199717), 107656, 89260⟩)⟩ .empty) ⟨(-121), 422254, (some ⟨(-517876), (-333081), 123080, 149192⟩)⟩ .empty) ⟨(-120), 422557, (some ⟨(-516375), (-398361), 125560, 183324⟩)⟩ (.node (.node .empty ⟨(-118), 422874, (some ⟨(-512179), (-463825), 124246, 220706⟩)⟩ .empty) ⟨(-115), 423111, (some ⟨(-507623), (-509576), 121026, 248743⟩)⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-109), 423352, (some ⟨(-502412), (-550988), 116542, 275427⟩)⟩ .empty) ⟨(-99), 423600, (some ⟨(-497104), (-587568), 111543, 299867⟩)⟩ .empty) ⟨(-93), 423729, (some ⟨(-494566), (-604174), 109072, 311133⟩)⟩ (.node (.node .empty ⟨(-84), 423919, (some ⟨(-489133), (-625444), 104182, 325025⟩)⟩ .empty) ⟨(-77), 424073, (some ⟨(-486423), (-642755), 101508, 336827⟩)⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-113), 423209, (some ⟨(-505387), (-528187), 119173, 260598⟩)⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-113), 423209, (some ⟨(-505387), (-528187), 119173, 260598⟩)⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-61), 424469, (some ⟨(-479598), (-686052), 94741, 366412⟩)⟩ .empty) ⟨(-55), 424638, (some ⟨(-476618), (-704595), 91763, 379148⟩)⟩ .empty) ⟨(-50), 424790, (some ⟨(-474289), (-720194), 89494, 389669⟩)⟩ (.node (.node .empty ⟨(-44), 424989, (some ⟨(-470730), (-741962), 85913, 404692⟩)⟩ .empty) ⟨(-37), 425245, (some ⟨(-466169), (-769844), 81319, 423940⟩)⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-22), 425912, (some ⟨(-455576), (-839179), 70910, 470969⟩)⟩ .empty) ⟨(-13), 426415, (some ⟨(-446747), (-893263), 62017, 508292⟩)⟩ .empty) ⟨(-5), 426955, (some ⟨(-438042), (-949603), 53425, 546618⟩)⟩ (.node .empty ⟨8, 428083, (some ⟨(-416588), (-1064566), 32580, 624911⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-29), 425578, (some ⟨(-460888), (-804407), 76131, 447384⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-29), 425578, (some ⟨(-460888), (-804407), 76131, 447384⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-69), 424262, (some ⟨(-483039), (-663952), 98142, 351354⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-69), 424262, (some ⟨(-483039), (-663952), 98142, 351354⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-123), 419875, (some ⟨(-479322), 60994, 40970, 0⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-123), 419875, (some ⟨(-479322), 60994, 40970, 0⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-151), 151320, (some ⟨946508, (-4326893), (-1192310), 3416223⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-151), 151320, (some ⟨946508, (-4326893), (-1192310), 3416223⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨22, 429735, (some ⟨(-387188), (-1230862), 4256, 737308⟩)⟩ .empty) ⟨26, 430327, (some ⟨(-382747), (-1293213), 0, 778186⟩)⟩ .empty) ⟨28, 430703, (some ⟨(-382701), (-1328669), 0, 800868⟩)⟩ (.node (.node .empty ⟨30, 431154, (some ⟨(-382656), (-1366074), 0, 824803⟩)⟩ .empty) ⟨32, 431674, (some ⟨(-381967), (-1399663), 0, 844815⟩)⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨34, 432270, (some ⟨(-381504), (-1436950), 0, 867613⟩)⟩ .empty) ⟨35, 432601, (some ⟨(-380951), (-1453228), 0, 876725⟩)⟩ .empty) ⟨36, 432955, (some ⟨(-381473), (-1480445), 0, 895365⟩)⟩ (.node (.node .empty ⟨37, 433326, (some ⟨(-380187), (-1498657), (-886), 906314⟩)⟩ .empty) ⟨38, 433707, (some ⟨(-377487), (-1519122), (-3460), 919890⟩)⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨33, 431960, (some ⟨(-382058), (-1421045), 0, 858712⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨33, 431960, (some ⟨(-382058), (-1421045), 0, 858712⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨42, 435312, (some ⟨(-361466), (-1598480), (-18544), 973065⟩)⟩ .empty) ⟨43, 435736, (some ⟨(-358382), (-1621248), (-21488), 988195⟩)⟩ .empty) ⟨44, 436170, (some ⟨(-355226), (-1644554), (-24501), 1003683⟩)⟩ (.node (.node .empty ⟨45, 436616, (some ⟨(-351996), (-1668413), (-27586), 1019539⟩)⟩ .empty) ⟨46, 437070, (some ⟨(-348687), (-1692842), (-30744), 1035773⟩)⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨48, 438014, (some ⟨(-341830), (-1743480), (-37291), 1069426⟩)⟩ .empty) ⟨49, 438502, (some ⟨(-335868), (-1757884), (-42166), 1077625⟩)⟩ .empty) ⟨50, 439000, (some ⟨(-332220), (-1784482), (-45640), 1095286⟩)⟩ (.node (.node .empty ⟨51, 439511, (some ⟨(-328482), (-1811735), (-49198), 1113380⟩)⟩ .empty) ⟨52, 440034, (some ⟨(-324652), (-1839663), (-52846), 1131924⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨47, 437536, (some ⟨(-345300), (-1717858), (-33978), 1052398⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨47, 437536, (some ⟨(-345300), (-1717858), (-33978), 1052398⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨40, 434492, (some ⟨(-367422), (-1554495), (-12858), 943834⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨40, 434492, (some ⟨(-367422), (-1554495), (-12858), 943834⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨54, 441117, (some ⟨(-314286), (-1884342), (-61853), 1160150⟩)⟩ .empty) ⟨55, 441678, (some ⟨(-310154), (-1914091), (-65777), 1179884⟩)⟩ .empty) ⟨56, 442252, (some ⟨(-305917), (-1944597), (-69800), 1200121⟩)⟩ (.node (.node .empty ⟨57, 442841, (some ⟨(-301571), (-1975886), (-73927), 1220878⟩)⟩ .empty) ⟨58, 443446, (some ⟨(-297113), (-2007984), (-78160), 1242171⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨60, 444703, (some ⟨(-287844), (-2074720), (-86962), 1286442⟩)⟩ .empty) ⟨61, 445356, (some ⟨(-280623), (-2093683), (-92874), 1297487⟩)⟩ .empty) ⟨62, 446022, (some ⟨(-275674), (-2128879), (-97562), 1320814⟩)⟩ (.node (.node .empty ⟨63, 446707, (some ⟨(-270592), (-2165020), (-102375), 1344769⟩)⟩ .empty) ⟨64, 447411, (some ⟨(-265372), (-2202141), (-107319), 1369372⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨59, 444066, (some ⟨(-292539), (-2040919), (-82504), 1264019⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨59, 444066, (some ⟨(-292539), (-2040919), (-82504), 1264019⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨66, 448867, (some ⟨(-252123), (-2261593), (-118860), 1407153⟩)⟩ .empty) ⟨67, 449626, (some ⟨(-246462), (-2301363), (-124207), 1433489⟩)⟩ .empty) ⟨68, 450406, (some ⟨(-240642), (-2342246), (-129705), 1460563⟩)⟩ (.node (.node .empty ⟨69, 451207, (some ⟨(-234657), (-2384284), (-135358), 1488401⟩)⟩ .empty) ⟨70, 452032, (some ⟨(-228502), (-2427522), (-141172), 1517034⟩)⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨73, 454636, (some ⟨(-206652), (-2543349), (-160694), 1591983⟩)⟩ .empty) ⟨75, 456491, (some ⟨(-190413), (-2617866), (-174846), 1639499⟩)⟩ .empty) ⟨77, 458455, (some ⟨(-175587), (-2719535), (-188777), 1706711⟩)⟩ (.node .empty ⟨79, 460539, (some ⟨(-157710), (-2802326), (-204352), 1759585⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨71, 452876, (some ⟨(-219860), (-2451690), (-148251), 1531336⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨71, 452876, (some ⟨(-219860), (-2451690), (-148251), 1531336⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨65, 448130, (some ⟨(-257632), (-2222896), (-113656), 1381527⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨65, 448130, (some ⟨(-257632), (-2222896), (-113656), 1381527⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨53, 440570, (some ⟨(-320726), (-1868289), (-56584), 1150931⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨53, 440570, (some ⟨(-320726), (-1868289), (-56584), 1150931⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨83, 465072, (some ⟨(-121225), (-3007741), (-237245), 1893307⟩)⟩ .empty) ⟨85, 467555, (some ⟨(-102329), (-3134299), (-254905), 1976832⟩)⟩ .empty) ⟨87, 470188, (some ⟨(-80355), (-3237592), (-274050), 2042952⟩)⟩ (.node (.node .empty ⟨89, 472980, (some ⟨(-57207), (-3346129), (-294195), 2112425⟩)⟩ .empty) ⟨91, 475963, (some ⟨(-32813), (-3460433), (-315389), 2185617⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨97, 486125, (some ⟨47904, (-3883538), (-386920), 2459546⟩)⟩ .empty) ⟨100, 492003, (some ⟨94911, (-4079732), (-426790), 2583783⟩)⟩ .empty) ⟨103, 498502, (some ⟨145616, (-4341337), (-471485), 2753011⟩)⟩ (.node (.node .empty ⟨106, 505705, (some ⟨201383, (-4574532), (-518625), 2900886⟩)⟩ .empty) ⟨109, 513701, (some ⟨262099, (-4827366), (-569792), 3061260⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨94, 480792, (some ⟨5711, (-3662518), (-349550), 2316444⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨94, 480792, (some ⟨5711, (-3662518), (-349550), 2316444⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨115, 532472, (some ⟨398535, (-5330992), (-681817), 3376944⟩)⟩ .empty) ⟨118, 543455, (some ⟨473939, (-5575330), (-742030), 3528004⟩)⟩ .empty) ⟨121, 555671, (some ⟨555091, (-5836893), (-806480), 3689901⟩)⟩ (.node (.node .empty ⟨124, 569209, (some ⟨637243, (-6031336), (-868275), 3805294⟩)⟩ .empty) ⟨126, 579013, (some ⟨692499, (-6136859), (-908387), 3865705⟩)⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨130, 600587, (some ⟨800257, (-6264605), (-981901), 3930599⟩)⟩ .empty) ⟨132, 612340, (some ⟨843228, (-6194524), (-1004412), 3873911⟩)⟩ .empty) ⟨134, 624707, (some ⟨893796, (-6213197), (-1035691), 3877103⟩)⟩ (.node .empty ⟨136, 637626, (some ⟨926029, (-6057421), (-1045685), 3765258⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨128, 589475, (some ⟨742575, (-6156361), (-940771), 3868204⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨128, 589475, (some ⟨742575, (-6156361), (-940771), 3868204⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨112, 522588, (some ⟨328369, (-5102143), (-625473), 3235594⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨112, 522588, (some ⟨328369, (-5102143), (-625473), 3235594⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨140, 664709, (some ⟨956736, (-5535142), (-1030308), 3407510⟩)⟩ .empty) ⟨141, 671622, (some ⟨951703, (-5327773), (-1013493), 3269134⟩)⟩ .empty) ⟨142, 678542, (some ⟨946436, (-5132592), (-996926), 3139413⟩)⟩ (.node (.node .empty ⟨143, 685435, (some ⟨940970, (-4948443), (-980622), 3017494⟩)⟩ .empty) ⟨144, 692265, (some ⟨928244, (-4667652), (-959121), 2842739⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨146, 705576, (some ⟨878168, (-4118264), (-888845), 2485102⟩)⟩ .empty) ⟨147, 711969, (some ⟨837897, (-3778547), (-839413), 2266095⟩)⟩ .empty) ⟨148, 718127, (some ⟨794993, (-3446266), (-788347), 2053150⟩)⟩ (.node (.node .empty ⟨149, 723993, (some ⟨745192, (-3098434), (-731452), 1831662⟩)⟩ .empty) ⟨150, 729522, (some ⟨691469, (-2753773), (-671821), 1613645⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨145, 698992, (some ⟨906437, (-4404784), (-926931), 2671072⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨145, 698992, (some ⟨906437, (-4404784), (-926931), 2671072⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨152, 739355, (some ⟨564805, (-2044373), (-537499), 1169866⟩)⟩ .empty) ⟨153, 743563, (some ⟨493106, (-1691762), (-464317), 952097⟩)⟩ .empty) ⟨154, 747235, (some ⟨417581, (-1351708), (-388970), 744225⟩)⟩ (.node (.node .empty ⟨155, 750337, (some ⟨340857, (-1036131), (-314014), 553614⟩)⟩ .empty) ⟨156, 752841, (some ⟨262660, (-744535), (-239233), 379998⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨158, 756018, (some ⟨114408, (-274579), (-101726), 108011⟩)⟩ .empty) ⟨159, 756856, (some ⟨94860, (-219171), (-83511), 77094⟩)⟩ .empty) ⟨160, 757220, (some ⟨33221, (-75570), (-29067), 0⟩)⟩ (.node .empty ⟨161, 757499, (some ⟨33499, (-74733), (-29212), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨157, 754741, (some ⟨186864, (-490261), (-168207), 231283⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨157, 754741, (some ⟨186864, (-490261), (-168207), 231283⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨151, 734659, (some ⟨628250, (-2386357), (-604111), 1382925⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨151, 734659, (some ⟨628250, (-2386357), (-604111), 1382925⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨138, 651009, (some ⟨947095, (-5826773), (-1043754), 3605480⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨138, 651009, (some ⟨947095, (-5826773), (-1043754), 3605480⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨81, 462742, (some ⟨(-138954), (-2888995), (-220674), 1814937⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨81, 462742, (some ⟨(-138954), (-2888995), (-220674), 1814937⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨16, 428965, (some ⟨(-402009), (-1156847), 18166, 687818⟩)⟩ g1r
private theorem g1_point : checker1 ⟨16, 428965, (some ⟨(-402009), (-1156847), 18166, 687818⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-735), (-83934), (some ⟨2806, (-22447), (-2840), (-25640)⟩)⟩ .empty) ⟨(-596), (-83569), (some ⟨3260, (-26247), (-3314), (-23046)⟩)⟩ .empty) ⟨(-533), (-83539), (some ⟨5539, (-42376), (-5951), (-11502)⟩)⟩ (.node (.node .empty ⟨(-506), (-83226), (some ⟨7030, (-54413), (-7761), (-2991)⟩)⟩ .empty) ⟨(-493), (-83118), (some ⟨8461, (-59264), (-9470), 833⟩)⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-469), (-82359), (some ⟨10935, (-76825), (-12398), 13232⟩)⟩ .empty) ⟨(-453), (-81598), (some ⟨13138, (-90855), (-15160), 23576⟩)⟩ .empty) ⟨(-434), (-80428), (some ⟨16572, (-115072), (-19347), 40944⟩)⟩ (.node .empty ⟨(-414), (-78459), (some ⟨21718, (-150012), (-25700), 66266⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-483), (-82880), (some ⟨9355, (-65407), (-10582), 5292⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-483), (-82880), (some ⟨9355, (-65407), (-10582), 5292⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-371), (-72368), (some ⟨43181, (-283739), (-53071), 165792⟩)⟩ .empty) ⟨(-356), (-67619), (some ⟨57477, (-374333), (-71277), 232940⟩)⟩ .empty) ⟨(-342), (-60963), (some ⟨76515, (-481232), (-96707), 315574⟩)⟩ (.node .empty ⟨(-330), (-51928), (some ⟨98761, (-589331), (-128272), 404230⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-312), (-31314), (some ⟨149229, (-821428), (-203073), 600927⟩)⟩ .empty) ⟨(-305), (-18637), (some ⟨174089, (-916004), (-243810), 690251⟩)⟩ .empty) ⟨(-299), (-6381), (some ⟨199240, (-996063), (-286401), 771491⟩)⟩ (.node .empty ⟨(-294), 7228, (some ⟨215219, (-1022897), (-321686), 818286⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-320), (-42261), (some ⟨124962, (-721653), (-165353), 511454⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-320), (-42261), (some ⟨124962, (-721653), (-165353), 511454⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-390), (-75644), (some ⟨31270, (-211843), (-37695), 111717⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-390), (-75644), (some ⟨31270, (-211843), (-37695), 111717⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-286), 34192, (some ⟨228257, (-980231), (-374577), 843233⟩)⟩ .empty) ⟨(-283), 46027, (some ⟨224187, (-916992), (-388373), 821478⟩)⟩ .empty) ⟨(-280), 59096, (some ⟨222009, (-871785), (-404908), 812415⟩)⟩ (.node (.node .empty ⟨(-277), 73304, (some ⟨205969, (-763158), (-408945), 757655⟩)⟩ .empty) ⟨(-274), 88532, (some ⟨175950, (-606662), (-399016), 664752⟩)⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-270), 107986, (some ⟨123883, (-386513), (-372146), 523628⟩)⟩ .empty) ⟨(-268), 118066, (some ⟨73481, (-213193), (-331079), 394516⟩)⟩ .empty) ⟨(-266), 127263, (some ⟨38687, (-113048), (-305613), 319820⟩)⟩ (.node .empty ⟨(-264), 137021, (some ⟨11553, (-45429), (-287525), 269325⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-272), 98040, (some ⟨146553, (-477133), (-382417), 580618⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-272), 98040, (some ⟨146553, (-477133), (-382417), 580618⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-262), 146774, (some ⟨(-12375), 4786, (-272692), 231722⟩)⟩ .empty) ⟨(-261), 152008, (some ⟨(-12841), 5086, (-278580), 237610⟩)⟩ .empty) ⟨(-260), 156475, (some ⟨(-38285), 16461, (-253116), 212146⟩)⟩ (.node .empty ⟨(-259), 160946, (some ⟨(-211498), 94232, (-40970), 0⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-257), 165707, (some ⟨(-228772), 100726, (-23806), (-17164)⟩)⟩ .empty) ⟨(-256), 167718, (some ⟨(-235265), 103346, (-17858), (-23112)⟩)⟩ .empty) ⟨(-255), 169296, (some ⟨(-250702), 109531, 0, (-40970)⟩)⟩ (.node .empty ⟨(-254), 171107, (some ⟨(-251728), 94316, 0, (-32191)⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-258), 163180, (some ⟨(-213562), 94568, (-40970), 0⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-258), 163180, (some ⟨(-213562), 94568, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-263), 141963, (some ⟨5097, (-31129), (-286516), 261685⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-263), 141963, (some ⟨5097, (-31129), (-286516), 261685⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-290), 19873, (some ⟨224775, (-1019644), (-349719), 842042⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-290), 19873, (some ⟨224775, (-1019644), (-349719), 842042⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-252), 174568, (some ⟨(-254447), 66297, 0, (-14404)⟩)⟩ .empty) ⟨(-251), 176156, (some ⟨(-255015), 40933, 0, 0⟩)⟩ .empty) ⟨(-250), 177802, (some ⟨(-256287), 40317, 0, 0⟩)⟩ (.node (.node .empty ⟨(-249), 179459, (some ⟨(-257502), 39562, 0, 0⟩)⟩ .empty) ⟨(-248), 181116, (some ⟨(-259748), 36709, 1559, 0⟩)⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-246), 183631, (some ⟨(-285562), (-20084), 39296, 0⟩)⟩ .empty) ⟨(-245), 184606, (some ⟨(-288984), (-42825), 44940, 7539⟩)⟩ .empty) ⟨(-243), 185425, (some ⟨(-295837), (-235636), 68160, 95284⟩)⟩ (.node .empty ⟨(-239), 185898, (some ⟨(-296372), (-265332), 71008, 108992⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-247), 182607, (some ⟨(-284889), (-19537), 39317, 0⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-247), 182607, (some ⟨(-284889), (-19537), 39317, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-220), 186869, (some ⟨(-289515), (-328059), 65199, 148725⟩)⟩ .empty) ⟨(-205), 187410, (some ⟨(-285228), (-353447), 61113, 165729⟩)⟩ .empty) ⟨(-190), 187963, (some ⟨(-281403), (-377722), 57292, 182343⟩)⟩ (.node .empty ⟨(-178), 188559, (some ⟨(-277633), (-398708), 53572, 196717⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-155), 190004, (some ⟨(-268952), (-450764), 44600, 233187⟩)⟩ .empty) ⟨(-145), 190783, (some ⟨(-261669), (-474284), 38038, 248508⟩)⟩ .empty) ⟨(-127), 193048, (some ⟨(-250068), (-539245), 26394, 293352⟩)⟩ (.node .empty ⟨(-111), 195028, (some ⟨(-234694), (-625222), 10917, 352727⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-170), 188964, (some ⟨(-274771), (-415380), 50615, 208428⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-170), 188964, (some ⟨(-274771), (-415380), 50615, 208428⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-229), 186526, (some ⟨(-293006), (-306812), 68329, 134965⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-229), 186526, (some ⟨(-293006), (-306812), 68329, 134965⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-85), 204260, (some ⟨(-200647), (-861014), (-24645), 513571⟩)⟩ .empty) ⟨(-75), 210593, (some ⟨(-178985), (-994236), (-47416), 604783⟩)⟩ .empty) ⟨(-66), 217887, (some ⟨(-151985), (-1126211), (-74651), 694240⟩)⟩ (.node (.node .empty ⟨(-59), 224963, (some ⟨(-126041), (-1244540), (-100760), 774825⟩)⟩ .empty) ⟨(-52), 233471, (some ⟨(-95447), (-1380614), (-131564), 867759⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-38), 256792, (some ⟨(-9628), (-1730467), (-219718), 1113650⟩)⟩ .empty) ⟨(-32), 269931, (some ⟨36460, (-1911199), (-266788), 1240325⟩)⟩ .empty) ⟨(-27), 283070, (some ⟨81421, (-2038169), (-311321), 1330052⟩)⟩ (.node .empty ⟨(-22), 298383, (some ⟨131885, (-2217842), (-363083), 1457862⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-45), 243687, (some ⟨(-54289), (-1544062), (-174163), 984037⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-45), 243687, (some ⟨(-54289), (-1544062), (-174163), 984037⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-14), 328600, (some ⟨225769, (-2436632), (-456968), 1619110⟩)⟩ .empty) ⟨(-10), 347019, (some ⟨278286, (-2556989), (-510129), 1709518⟩)⟩ .empty) ⟨(-6), 366029, (some ⟨330455, (-2628419), (-562058), 1767949⟩)⟩ (.node .empty ⟨(-2), 384931, (some ⟨381812, (-2674257), (-613178), 1810673⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨4, 423061, (some ⟨447564, (-2668319), (-677558), 1823712⟩)⟩ .empty) ⟨6, 436764, (some ⟨461182, (-2619256), (-689830), 1795222⟩)⟩ .empty) ⟨8, 450783, (some ⟨465068, (-2516629), (-691439), 1729702⟩)⟩ (.node .empty ⟨10, 464570, (some ⟨464589, (-2415793), (-688392), 1663261⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨1, 403284, (some ⟨416377, (-2676452), (-647127), 1821026⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨1, 403284, (some ⟨416377, (-2676452), (-647127), 1821026⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-18), 312487, (some ⟨176943, (-2322404), (-407926), 1534445⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-18), 312487, (some ⟨176943, (-2322404), (-407926), 1534445⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-97), 198148, (some ⟨(-224040), (-742385), (-831), 432734⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-97), 198148, (some ⟨(-224040), (-742385), (-831), 432734⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-253), 172876, (some ⟨(-252881), 68839, 0, (-16278)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-253), 172876, (some ⟨(-252881), 68839, 0, (-16278)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨14, 490002, (some ⟨442515, (-2181051), (-658760), 1498739⟩)⟩ .empty) ⟨16, 502915, (some ⟨401698, (-1937616), (-611942), 1328451⟩)⟩ .empty) ⟨17, 510039, (some ⟨379512, (-1827041), (-586501), 1248829⟩)⟩ (.node (.node .empty ⟨18, 515378, (some ⟨345383, (-1663398), (-548761), 1133863⟩)⟩ .empty) ⟨19, 521183, (some ⟨311423, (-1517049), (-511109), 1029027⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨21, 531351, (some ⟨223475, (-1170625), (-415528), 782114⟩)⟩ .empty) ⟨22, 535903, (some ⟨170884, (-981908), (-359251), 647854⟩)⟩ .empty) ⟨23, 540358, (some ⟨117384, (-807101), (-302052), 521606⟩)⟩ (.node .empty ⟨24, 544534, (some ⟨59030, (-627600), (-240321), 392389⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨20, 526219, (some ⟨268556, (-1340689), (-464450), 904016⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨20, 526219, (some ⟨268556, (-1340689), (-464450), 904016⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨26, 550387, (some ⟨(-23099), (-434242), (-149429), 234754⟩)⟩ .empty) ⟨27, 552808, (some ⟨(-50269), (-393549), (-116529), 189315⟩)⟩ .empty) ⟨28, 554530, (some ⟨(-89479), (-293324), (-74452), 114878⟩)⟩ (.node .empty ⟨29, 556256, (some ⟨(-104469), (-281126), (-54279), 91698⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨31, 559298, (some ⟨(-105854), (-272188), (-49676), 83762⟩)⟩ .empty) ⟨32, 560724, (some ⟨(-113841), (-243520), (-40771), 65691⟩)⟩ .empty) ⟨33, 561901, (some ⟨(-143348), (-164632), (-10101), 11891⟩)⟩ (.node .empty ⟨34, 562961, (some ⟨(-148629), (-142848), (-4534), 0⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨30, 557788, (some ⟨(-107662), (-272000), (-49238), 83614⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨30, 557788, (some ⟨(-107662), (-272000), (-49238), 83614⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨25, 547828, (some ⟨(-182), (-460493), (-177956), 270980⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨25, 547828, (some ⟨(-182), (-460493), (-177956), 270980⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨36, 565027, (some ⟨(-145931), (-142341), (-5044), 0⟩)⟩ .empty) ⟨37, 566028, (some ⟨(-144593), (-142079), (-5297), 0⟩)⟩ .empty) ⟨38, 567050, (some ⟨(-143262), (-141812), (-5550), 0⟩)⟩ (.node (.node .empty ⟨39, 568020, (some ⟨(-141937), (-141539), (-5801), 0⟩)⟩ .empty) ⟨40, 568923, (some ⟨(-146194), (-137646), (-1748), 0⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨42, 570762, (some ⟨(-146697), (-135279), 0, 0⟩)⟩ .empty) ⟨43, 571659, (some ⟨(-145813), (-134906), 0, 0⟩)⟩ .empty) ⟨44, 572546, (some ⟨(-144939), (-134538), 0, 0⟩)⟩ (.node .empty ⟨45, 573422, (some ⟨(-144075), (-134325), 0, 98⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨41, 569853, (some ⟨(-147592), (-135656), 0, 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨41, 569853, (some ⟨(-147592), (-135656), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨48, 574984, (some ⟨(-201664), (-206512), 42588, 71424⟩)⟩ .empty) ⟨55, 575433, (some ⟨(-208071), (-232850), 47074, 92300⟩)⟩ .empty) ⟨70, 575801, (some ⟨(-205753), (-252870), 44836, 106151⟩)⟩ (.node .empty ⟨86, 576113, (some ⟨(-202962), (-269294), 42242, 117375⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨112, 576714, (some ⟨(-197174), (-300944), 36829, 139079⟩)⟩ .empty) ⟨127, 577176, (some ⟨(-192625), (-326073), 32600, 156203⟩)⟩ .empty) ⟨141, 577799, (some ⟨(-185585), (-353020), 26394, 174023⟩)⟩ (.node .empty ⟨154, 578335, (some ⟨(-178570), (-389365), 19833, 198901⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨98, 576394, (some ⟨(-200528), (-282773), 39958, 126638⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨98, 576394, (some ⟨(-200528), (-282773), 39958, 126638⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨46, 574225, (some ⟨(-150880), (-147631), 5499, 12090⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨46, 574225, (some ⟨(-150880), (-147631), 5499, 12090⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨35, 564012, (some ⟨(-147277), (-142597), (-4790), 0⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨35, 564012, (some ⟨(-147277), (-142597), (-4790), 0⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨187, 581670, (some ⟨(-155615), (-545773), 0, 301178⟩)⟩ .empty) ⟨203, 584924, (some ⟨(-132070), (-650733), (-18832), 366724⟩)⟩ .empty) ⟨217, 590279, (some ⟨(-102117), (-771867), (-42858), 444400⟩)⟩ (.node (.node .empty ⟨229, 596373, (some ⟨(-67892), (-895179), (-69784), 522533⟩)⟩ .empty) ⟨240, 603636, (some ⟨(-28479), (-1035945), (-100559), 611829⟩)⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨257, 620522, (some ⟨54041, (-1287049), (-162981), 768587⟩)⟩ .empty) ⟨264, 629308, (some ⟨96194, (-1385090), (-193323), 827886⟩)⟩ .empty) ⟨269, 636960, (some ⟨128252, (-1440298), (-215287), 859802⟩)⟩ (.node .empty ⟨273, 643451, (some ⟨153431, (-1458557), (-231084), 867787⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨249, 612112, (some ⟨11724, (-1159837), (-131141), 689179⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨249, 612112, (some ⟨11724, (-1159837), (-131141), 689179⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨280, 655999, (some ⟨197927, (-1483592), (-257803), 877753⟩)⟩ .empty) ⟨283, 661238, (some ⟨213313, (-1456822), (-264610), 857470⟩)⟩ .empty) ⟨285, 665158, (some ⟨225192, (-1456476), (-270959), 855725⟩)⟩ (.node .empty ⟨287, 668856, (some ⟨233093, (-1423064), (-272879), 832362⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨291, 676980, (some ⟨240050, (-1305120), (-267721), 753269⟩)⟩ .empty) ⟨292, 679082, (some ⟨245350, (-1304755), (-270296), 752592⟩)⟩ .empty) ⟨293, 681135, (some ⟨249498, (-1280556), (-272181), 738990⟩)⟩ (.node .empty ⟨294, 683182, (some ⟨245955, (-1223346), (-265637), 701662⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨289, 672928, (some ⟨239359, (-1381456), (-273151), 803927⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨289, 672928, (some ⟨239359, (-1381456), (-273151), 803927⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨277, 650510, (some ⟨179205, (-1478369), (-246982), 877061⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨277, 650510, (some ⟨179205, (-1478369), (-246982), 877061⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨296, 687059, (some ⟨243918, (-1149854), (-258124), 653854⟩)⟩ .empty) ⟨297, 688705, (some ⟨243350, (-1118320), (-254922), 633445⟩)⟩ .empty) ⟨298, 690476, (some ⟨236798, (-1054482), (-245803), 592539⟩)⟩ (.node .empty ⟨299, 692443, (some ⟨229731, (-991828), (-236366), 552616⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨301, 696304, (some ⟨221195, (-904458), (-223394), 497301⟩)⟩ .empty) ⟨302, 698121, (some ⟨210970, (-834955), (-211313), 453644⟩)⟩ .empty) ⟨303, 699911, (some ⟨212401, (-824743), (-210696), 447280⟩)⟩ (.node .empty ⟨304, 701671, (some ⟨193940, (-722314), (-190940), 383495⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨300, 694393, (some ⟨233754, (-991206), (-238038), 552142⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨300, 694393, (some ⟨233754, (-991206), (-238038), 552142⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨306, 705261, (some ⟨182016, (-643680), (-176118), 335107⟩)⟩ .empty) ⟨307, 706948, (some ⟨158822, (-536578), (-152643), 269625⟩)⟩ .empty) ⟨308, 708141, (some ⟨159004, (-527856), (-151420), 264458⟩)⟩ (.node .empty ⟨309, 709216, (some ⟨131022, (-412052), (-123975), 194522⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨311, 711098, (some ⟨103293, (-301541), (-96244), 128899⟩)⟩ .empty) ⟨312, 711905, (some ⟨97801, (-278672), (-90384), 115542⟩)⟩ .empty) ⟨314, 713221, (some ⟨64882, (-168688), (-59146), 51678⟩)⟩ (.node .empty ⟨317, 714415, (some ⟨42772, (-99987), (-38201), 13005⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨310, 710396, (some ⟨129642, (-400272), (-121591), 187604⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨310, 710396, (some ⟨129642, (-400272), (-121591), 187604⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨305, 703446, (some ⟨187701, (-680939), (-183223), 357967⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨305, 703446, (some ⟨187701, (-680939), (-183223), 357967⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨295, 685152, (some ⟨242199, (-1168541), (-259032), 666091⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨295, 685152, (some ⟨242199, (-1168541), (-259032), 666091⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨172, 580001, (some ⟨(-164990), (-461176), 7325, 247552⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨172, 580001, (some ⟨(-164990), (-461176), 7325, 247552⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨12, 476899, (some ⟨451017, (-2258980), (-671236), 1557389⟩)⟩ g2r
private theorem g2_point : checker2 ⟨12, 476899, (some ⟨451017, (-2258980), (-671236), 1557389⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-786), (-125539), (some ⟨2802, (-22448), (-2839), (-25639)⟩)⟩ .empty) ⟨(-621), (-125161), (some ⟨4534, (-33422), (-5199), (-17266)⟩)⟩ .empty) ⟨(-547), (-119912), (some ⟨10449, (-73999), (-13646), 12963⟩)⟩ (.node (.node .empty ⟨(-506), (-115018), (some ⟨18775, (-129790), (-26194), 55773⟩)⟩ .empty) ⟨(-470), (-100630), (some ⟨34724, (-218444), (-52443), 129422⟩)⟩ .empty))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-431), (-66502), (some ⟨68731, (-344118), (-124141), 264939⟩)⟩ .empty) ⟨(-418), (-45720), (some ⟨72013, (-314591), (-155698), 278597⟩)⟩ .empty) ⟨(-408), (-26216), (some ⟨53748, (-205296), (-165558), 229832⟩)⟩ (.node .empty ⟨(-400), (-9820), (some ⟨17824, (-72337), (-152186), 148476⟩)⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-447), (-85324), (some ⟨53082, (-300438), (-86900), 206808⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-447), (-85324), (some ⟨53082, (-300438), (-86900), 206808⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-390), 8914, (some ⟨(-37130), 16102, (-120067), 79097⟩)⟩ .empty) ⟨(-385), 14764, (some ⟨(-129224), 56810, (-12735), (-28235)⟩)⟩ .empty) ⟨(-381), 18728, (some ⟨(-142559), 47310, 0, (-32027)⟩)⟩ (.node .empty ⟨(-377), 22507, (some ⟨(-145268), 20317, 0, (-15822)⟩)⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-338), 31822, (some ⟨(-167556), (-192862), 36714, 71860⟩)⟩ .empty) ⟨(-307), 33436, (some ⟨(-162110), (-220687), 31342, 90501⟩)⟩ .empty) ⟨(-248), 40516, (some ⟨(-142941), (-309908), 11405, 153297⟩)⟩ (.node .empty ⟨(-221), 49867, (some ⟨(-122683), (-421011), (-12684), 236010⟩)⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-372), 27047, (some ⟨(-148576), (-12069), 1621, 0⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-372), 27047, (some ⟨(-148576), (-12069), 1621, 0⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-395), 1633, (some ⟨(-577), (-22687), (-147676), 119694⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-395), 1633, (some ⟨(-577), (-22687), (-147676), 119694⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-183), 83383, (some ⟨(-58455), (-693653), (-87035), 433466⟩)⟩ .empty) ⟨(-168), 105726, (some ⟨(-8980), (-867846), (-145586), 566801⟩)⟩ .empty) ⟨(-156), 132916, (some ⟨45328, (-1021099), (-210209), 689151⟩)⟩ (.node (.node .empty ⟨(-146), 164248, (some ⟨103549, (-1146383), (-280977), 798343⟩)⟩ .empty) ⟨(-137), 197669, (some ⟨162935, (-1245425), (-355808), 895004⟩)⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-125), 250131, (some ⟨224023, (-1242737), (-440948), 935072⟩)⟩ .empty) ⟨(-121), 268276, (some ⟨224311, (-1177371), (-447710), 897422⟩)⟩ .empty) ⟨(-117), 287494, (some ⟨207871, (-1080101), (-435401), 829482⟩)⟩ (.node .empty ⟨(-113), 307484, (some ⟨154483, (-887730), (-380443), 680540⟩)⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-130), 226791, (some ⟨205812, (-1279848), (-412898), 944133⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-130), 226791, (some ⟨205812, (-1279848), (-412898), 944133⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-107), 327302, (some ⟨(-26398), (-374348), (-185013), 270746⟩)⟩ .empty) ⟨(-105), 331794, (some ⟨(-94979), (-223443), (-109871), 142131⟩)⟩ .empty) ⟨(-103), 335967, (some ⟨(-125818), (-184435), (-73429), 93798⟩)⟩ (.node .empty ⟨(-101), 338607, (some ⟨(-159289), (-118891), (-35943), 35367⟩)⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-99), 341134, (some ⟨(-171729), (-82432), (-23288), 11002⟩)⟩ .empty) ⟨(-98), 342665, (some ⟨(-177697), (-75028), (-16003), 1672⟩)⟩ .empty) ⟨(-97), 344107, (some ⟨(-178567), (-74263), (-14601), 0⟩)⟩ (.node .empty ⟨(-96), 345702, (some ⟨(-179848), (-86138), (-10606), 0⟩)⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-100), 339826, (some ⟨(-163834), (-104453), (-31303), 25947⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-100), 339826, (some ⟨(-163834), (-104453), (-31303), 25947⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-110), 318743, (some ⟨78282, (-650198), (-298656), 493942⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-110), 318743, (some ⟨78282, (-650198), (-298656), 493942⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-202), 61471, (some ⟨(-97512), (-533044), (-41568), 316003⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-202), 61471, (some ⟨(-97512), (-533044), (-41568), 316003⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-94), 348399, (some ⟨(-178743), (-85936), (-10983), 0⟩)⟩ .empty) ⟨(-93), 349639, (some ⟨(-182676), (-73933), (-6977), (-7745)⟩)⟩ .empty) ⟨(-92), 350865, (some ⟨(-183406), (-70247), (-6051), (-9904)⟩)⟩ (.node (.node .empty ⟨(-91), 352002, (some ⟨(-184014), (-66834), (-5268), (-11828)⟩)⟩ .empty) ⟨(-90), 353344, (some ⟨(-185262), (-63461), (-3591), (-14568)⟩)⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-88), 355793, (some ⟨(-187609), (-59142), 0, (-19499)⟩)⟩ .empty) ⟨(-87), 357001, (some ⟨(-187162), (-59746), 0, (-19311)⟩)⟩ .empty) ⟨(-86), 358224, (some ⟨(-186703), (-62938), 0, (-17437)⟩)⟩ (.node .empty ⟨(-85), 359378, (some ⟨(-186996), (-86901), 0, 0⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-89), 354564, (some ⟨(-186060), (-60270), (-2521), (-16669)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-89), 354564, (some ⟨(-186060), (-60270), (-2521), (-16669)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-83), 361742, (some ⟨(-186511), (-86295), 0, 0⟩)⟩ .empty) ⟨(-82), 362911, (some ⟨(-186006), (-86920), 0, 0⟩)⟩ .empty) ⟨(-81), 364075, (some ⟨(-185772), (-86630), 0, 0⟩)⟩ (.node .empty ⟨(-80), 365219, (some ⟨(-187290), (-86451), 1610, 0⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-78), 367594, (some ⟨(-213238), (-85145), 25096, 0⟩)⟩ .empty) ⟨(-75), 369163, (some ⟨(-240938), (-185051), 52850, 59979⟩)⟩ .empty) ⟨(-62), 370468, (some ⟨(-243556), (-255571), 55943, 104802⟩)⟩ (.node .empty ⟨(-42), 371260, (some ⟨(-238893), (-290259), 51582, 128172⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-79), 366198, (some ⟨(-208904), (-80700), 19791, 0⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-79), 366198, (some ⟨(-208904), (-80700), 19791, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-84), 360563, (some ⟨(-186749), (-86595), 0, 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-84), 360563, (some ⟨(-186749), (-86595), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨(-8), 372890, (some ⟨(-230182), (-337790), 43159, 161038⟩)⟩ .empty) ⟨11, 374212, (some ⟨(-224072), (-369162), 37427, 182376⟩)⟩ .empty) ⟨34, 377479, (some ⟨(-208233), (-437295), 22542, 228862⟩)⟩ (.node (.node .empty ⟨57, 382923, (some ⟨(-184739), (-573448), 0, 321436⟩)⟩ .empty) ⟨79, 395025, (some ⟨(-144890), (-742859), (-36074), 433061⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨118, 438150, (some ⟨(-2339), (-1202818), (-162710), 741559⟩)⟩ .empty) ⟨134, 472184, (some ⟨93811, (-1449366), (-245564), 906979⟩)⟩ .empty) ⟨148, 508711, (some ⟨186629, (-1543447), (-318924), 969750⟩)⟩ (.node .empty ⟨158, 540178, (some ⟨233336, (-1459390), (-347282), 913405⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨99, 412743, (some ⟨(-87310), (-947300), (-87082), 568498⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨99, 412743, (some ⟨(-87310), (-947300), (-87082), 568498⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨170, 574248, (some ⟨196408, (-979284), (-285887), 593464⟩)⟩ .empty) ⟨175, 584763, (some ⟨131412, (-656451), (-213157), 380442⟩)⟩ .empty) ⟨182, 596008, (some ⟨22777, (-286430), (-96699), 129455⟩)⟩ (.node .empty ⟨190, 604207, (some ⟨(-46009), (-90958), (-24481), 0⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨284, 616264, (some ⟨(-80761), (-131896), 13898, 38259⟩)⟩ .empty) ⟨333, 618088, (some ⟨(-66742), (-193990), 1602, 80092⟩)⟩ .empty) ⟨373, 626952, (some ⟨(-39659), (-292511), (-18411), 140407⟩)⟩ (.node .empty ⟨419, 646612, (some ⟨33381, (-445629), (-68659), 233104⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨202, 609708, (some ⟨(-61122), (-67609), (-3113), (-19180)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨202, 609708, (some ⟨(-61122), (-67609), (-3113), (-19180)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨165, 559324, (some ⟨226450, (-1218603), (-325556), 752311⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨165, 559324, (some ⟨226450, (-1218603), (-325556), 752311⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-24), 372033, (some ⟨(-234781), (-313483), 47688, 144023⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-24), 372033, (some ⟨(-234781), (-313483), 47688, 144023⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-95), 347036, (some ⟨(-179259), (-85775), (-10887), 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-95), 347036, (some ⟨(-179259), (-85775), (-10887), 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4ll : Staircase := (.node (.node (.node .empty ⟨(-409), (-55703), (some ⟨(-87655), (-160360), 10499, 59506⟩)⟩ .empty) ⟨(-326), (-15122), (some ⟨(-50441), (-304135), (-38118), 173639⟩)⟩ .empty) ⟨(-283), 45281, (some ⟨29407, (-532600), (-148248), 371501⟩)⟩ (.node (.node .empty ⟨(-259), 106031, (some ⟨103595, (-628413), (-265795), 499661⟩)⟩ .empty) ⟨(-244), 140902, (some ⟨63324, (-460958), (-249048), 387900⟩)⟩ .empty))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node .empty ⟨(-224), 163043, (some ⟨(-149684), (-45758), (-16918), (-3259)⟩)⟩ .empty) ⟨(-216), 171065, (some ⟨(-168723), (-17812), 0, (-21960)⟩)⟩ .empty) ⟨(-209), 178907, (some ⟨(-169229), (-53140), 0, 0⟩)⟩ (.node .empty ⟨(-177), 187078, (some ⟨(-211725), (-225185), 47823, 88400⟩)⟩ .empty))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-233), 152394, (some ⟨(-126641), (-70248), (-43051), 30405⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-233), 152394, (some ⟨(-126641), (-70248), (-43051), 30405⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node .empty ⟨(-43), 241773, (some ⟨(-112758), (-651995), (-52221), 386608⟩)⟩ .empty) ⟨(-5), 308317, (some ⟨17777, (-1033537), (-182128), 658477⟩)⟩ .empty) ⟨18, 366661, (some ⟨134614, (-1209561), (-294812), 793935⟩)⟩ (.node (.node .empty ⟨33, 410530, (some ⟨154381, (-984368), (-305198), 649271⟩)⟩ .empty) ⟨45, 431034, (some ⟨51128, (-501600), (-189648), 311503⟩)⟩ .empty))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node .empty ⟨71, 460113, (some ⟨(-117731), (-50878), (-1974), (-27387)⟩)⟩ .empty) ⟨154, 475867, (some ⟨(-144574), (-204574), 27682, 80436⟩)⟩ .empty) ⟨228, 500850, (some ⟨(-99173), (-405701), (-12538), 213979⟩)⟩ (.node .empty ⟨261, 530368, (some ⟨(-35231), (-566988), (-64867), 319719⟩)⟩ .empty))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨57, 446797, (some ⟨(-97730), (-102878), (-28848), 14300⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨57, 446797, (some ⟨(-97730), (-102878), (-28848), 14300⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-102), 198480, (some ⟨(-189514), (-333267), 25973, 162956⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-102), 198480, (some ⟨(-189514), (-333267), 25973, 162956⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box006
