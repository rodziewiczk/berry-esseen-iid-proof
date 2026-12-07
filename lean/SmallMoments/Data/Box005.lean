module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box005
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨5000,10000,10000,11000⟩
def d : ℤ := 144
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-453), (-44714), (some ⟨14036, (-56144), (-14607), 0⟩)⟩ .empty) ⟨(-402), (-44693), (some ⟨14963, (-58628), (-15698), 2130⟩)⟩ .empty) ⟨(-379), (-44605), (some ⟨18532, (-72612), (-19443), 12410⟩)⟩ (.node (.node .empty ⟨(-365), (-44535), (some ⟨21285, (-83401), (-22332), 20341⟩)⟩ .empty) ⟨(-356), (-44480), (some ⟨23354, (-91507), (-24502), 26300⟩)⟩ .empty))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-313), (-44116), (some ⟨38152, (-149493), (-40028), 68928⟩)⟩ .empty) ⟨(-281), (-43605), (some ⟨58422, (-227372), (-61616), 126835⟩)⟩ .empty) ⟨(-258), (-42979), (some ⟨83462, (-324825), (-88025), 198757⟩)⟩ (.node .empty ⟨(-242), (-42306), (some ⟨110328, (-429387), (-116360), 275925⟩)⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-342), (-44390), (some ⟨27150, (-106381), (-28485), 37235⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-342), (-44390), (some ⟨27150, (-106381), (-28485), 37235⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-211), (-39828), (some ⟨207680, (-802835), (-220201), 553895⟩)⟩ .empty) ⟨(-197), (-37639), (some ⟨291487, (-1119311), (-310699), 791693⟩)⟩ .empty) ⟨(-190), (-36054), (some ⟨353699, (-1358204), (-377012), 969407⟩)⟩ (.node (.node .empty ⟨(-184), (-34292), (some ⟨422811, (-1623593), (-450678), 1166831⟩)⟩ .empty) ⟨(-178), (-32010), (some ⟨512405, (-1967633), (-546177), 1422766⟩)⟩ .empty))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-167), (-25703), (some ⟨737202, (-2793606), (-794267), 2054069⟩)⟩ .empty) ⟨(-162), (-21397), (some ⟨901192, (-3415042), (-970951), 2520108⟩)⟩ .empty) ⟨(-158), (-16907), (some ⟨1072142, (-4062855), (-1155134), 3005929⟩)⟩ (.node .empty ⟨(-154), (-11154), (some ⟨1265722, (-4765020), (-1371142), 3547208⟩)⟩ .empty))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-172), (-29000), (some ⟨621599, (-2371105), (-666143), 1730048⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-172), (-29000), (some ⟨621599, (-2371105), (-666143), 1730048⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-224), (-41137), (some ⟨157077, (-611327), (-165664), 410200⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-224), (-41137), (some ⟨157077, (-611327), (-165664), 410200⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-147), 3579, (some ⟨1734165, (-6444309), (-1899227), 4852103⟩)⟩ .empty) ⟨(-144), 12637, (some ⟨2004738, (-7402108), (-2207612), 5602864⟩)⟩ .empty) ⟨(-141), 24204, (some ⟨2406609, (-8885941), (-2650152), 6734232⟩)⟩ (.node (.node .empty ⟨(-139), 33699, (some ⟨2581147, (-9409749), (-2874127), 7194772⟩)⟩ .empty) ⟨(-137), 45020, (some ⟨2952154, (-10762281), (-3287247), 8234818⟩)⟩ .empty))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-133), 75072, (some ⟨3562545, (-12745367), (-4034788), 9888146⟩)⟩ .empty) ⟨(-131), 94969, (some ⟨4009522, (-14256080), (-4566880), 11113906⟩)⟩ .empty) ⟨(-129), 119171, (some ⟨4367310, (-15338844), (-5032097), 12068732⟩)⟩ (.node .empty ⟨(-127), 148565, (some ⟨4583508, (-15808820), (-5374987), 12611838⟩)⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-135), 58634, (some ⟨3184654, (-11464756), (-3586266), 8851410⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-135), 58634, (some ⟨3184654, (-11464756), (-3586266), 8851410⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node .empty ⟨(-124), 204147, (some ⟨4834978, (-16191555), (-5842525), 13227199⟩)⟩ .empty) ⟨(-123), 226001, (some ⟨4661653, (-15343343), (-5738387), 12717911⟩)⟩ .empty) ⟨(-122), 249417, (some ⟨4498031, (-14555427), (-5642138), 12245842⟩)⟩ (.node .empty ⟨(-121), 274287, (some ⟨4175749, (-13215557), (-5374379), 11347887⟩)⟩ .empty))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-119), 326813, (some ⟨3378963, (-10084462), (-4642976), 9142218⟩)⟩ .empty) ⟨(-118), 353300, (some ⟨2759230, (-7907119), (-4016108), 7513010⟩)⟩ .empty) ⟨(-117), 378813, (some ⟨2020246, (-5463249), (-3227392), 5607974⟩)⟩ (.node .empty ⟨(-116), 402284, (some ⟨1321178, (-3308690), (-2448079), 3854048⟩)⟩ .empty))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-120), 300242, (some ⟨3897273, (-12004550), (-5139673), 10528493⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-120), 300242, (some ⟨3897273, (-12004550), (-5139673), 10528493⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-125), 183966, (some ⟨4814504, (-16312674), (-5747662), 13199321⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-125), 183966, (some ⟨4814504, (-16312674), (-5747662), 13199321⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-150), (-3665), (some ⟨1512852, (-5658458), (-1647748), 4237527⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-150), (-3665), (some ⟨1512852, (-5658458), (-1647748), 4237527⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-114), 438551, (some ⟨73128, (-127258), (-911663), 921862⟩)⟩ .empty) ⟨(-113), 450125, (some ⟨(-457113), 179358, (-40970), 0⟩)⟩ .empty) ⟨(-112), 453631, (some ⟨(-474184), 105595, 0, 0⟩)⟩ (.node (.node .empty ⟨(-29), 456239, (some ⟨(-370236), (-803375), 0, 446141⟩)⟩ .empty) ⟨(-9), 456364, (some ⟨(-367585), (-833661), (-1406), 464153⟩)⟩ .empty))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨15, 457544, (some ⟨(-319636), (-1022193), (-50827), 601301⟩)⟩ .empty) ⟨27, 458401, (some ⟨(-285369), (-1158313), (-85883), 699766⟩)⟩ .empty) ⟨52, 461004, (some ⟨(-179815), (-1563030), (-192638), 991970⟩)⟩ (.node .empty ⟨67, 463364, (some ⟨(-83866), (-1924585), (-289138), 1252767⟩)⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨5, 456974, (some ⟨(-343479), (-930083), (-25939), 533637⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨5, 456974, (some ⟨(-343479), (-930083), (-25939), 533637⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨94, 470584, (some ⟨206491, (-3013820), (-580695), 2038314⟩)⟩ .empty) ⟨108, 477234, (some ⟨469183, (-3968720), (-841771), 2725873⟩)⟩ .empty) ⟨117, 483523, (some ⟨709733, (-4815348), (-1078331), 3334487⟩)⟩ (.node .empty ⟨124, 490125, (some ⟨962814, (-5727218), (-1329039), 3990863⟩)⟩ .empty))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨137, 509075, (some ⟨1640863, (-8040555), (-1988792), 5651617⟩)⟩ .empty) ⟨142, 520061, (some ⟨2029195, (-9276842), (-2375871), 6562795⟩)⟩ .empty) ⟨147, 534231, (some ⟨2459242, (-10607816), (-2783942), 7518252⟩)⟩ (.node .empty ⟨151, 548641, (some ⟨2849702, (-11754727), (-3148109), 8339813⟩)⟩ .empty))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨132, 500451, (some ⟨1343401, (-7052154), (-1701825), 4942957⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨132, 500451, (some ⟨1343401, (-7052154), (-1701825), 4942957⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨81, 466473, (some ⟨41406, (-2395431), (-415010), 1592368⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨81, 466473, (some ⟨41406, (-2395431), (-415010), 1592368⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨158, 582735, (some ⟨3597294, (-13735849), (-3822527), 9753152⟩)⟩ .empty) ⟨161, 601702, (some ⟨3906104, (-14415130), (-4085910), 10234019⟩)⟩ .empty) ⟨163, 615970, (some ⟨4021898, (-14453829), (-4161326), 10254161⟩)⟩ (.node (.node .empty ⟨165, 631560, (some ⟨4060317, (-14172682), (-4153882), 10043551⟩)⟩ .empty) ⟨167, 648339, (some ⟨4096589, (-13899704), (-4144905), 9840251⟩)⟩ .empty))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨169, 666081, (some ⟨3911941, (-12792966), (-3908040), 9036927⟩)⟩ .empty) ⟨170, 675186, (some ⟨3826188, (-12290871), (-3798535), 8673454⟩)⟩ .empty) ⟨171, 684355, (some ⟨3681559, (-11587338), (-3630231), 8165777⟩)⟩ (.node .empty ⟨172, 693487, (some ⟨3435089, (-10539879), (-3360706), 7412010⟩)⟩ .empty))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨168, 657110, (some ⟨4001964, (-13328220), (-4023344), 9425083⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨168, 657110, (some ⟨4001964, (-13328220), (-4023344), 9425083⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node .empty ⟨174, 711213, (some ⟨2940311, (-8554529), (-2830279), 5987938⟩)⟩ .empty) ⟨175, 719543, (some ⟨2668341, (-7536373), (-2545986), 5260029⟩)⟩ .empty) ⟨176, 727327, (some ⟨2324385, (-6328171), (-2195106), 4398285⟩)⟩ (.node .empty ⟨177, 734409, (some ⟨1946307, (-5072355), (-1816649), 3505195⟩)⟩ .empty))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨179, 745861, (some ⟨1189075, (-2771861), (-1079127), 1878418⟩)⟩ .empty) ⟨180, 749954, (some ⟨824169, (-1781196), (-734910), 1183480⟩)⟩ .empty) ⟨181, 752826, (some ⟨484639, (-948538), (-423003), 604205⟩)⟩ (.node .empty ⟨1190, 755286, (some ⟨14036, (-56144), (-14607), 0⟩)⟩ .empty))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨178, 740635, (some ⟨1575765, (-3907852), (-1451974), 2679980⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨178, 740635, (some ⟨1575765, (-3907852), (-1451974), 2679980⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨173, 702483, (some ⟨3267179, (-9807409), (-3173707), 6885841⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨173, 702483, (some ⟨3267179, (-9807409), (-3173707), 6885841⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨155, 566532, (some ⟨3311537, (-13102862), (-3577578), 9305658⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨155, 566532, (some ⟨3311537, (-13102862), (-3577578), 9305658⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-115), 422555, (some ⟨624205, (-1377567), (-1621612), 2168181⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-115), 422555, (some ⟨624205, (-1377567), (-1621612), 2168181⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-579), (-89428), (some ⟨14036, (-56144), (-14607), 0⟩)⟩ .empty) ⟨(-516), (-89336), (some ⟨14022, (-56148), (-14602), 0⟩)⟩ .empty) ⟨(-487), (-89300), (some ⟨13992, (-55927), (-14711), 0⟩)⟩ (.node (.node .empty ⟨(-474), (-89269), (some ⟨13970, (-55818), (-14763), 0⟩)⟩ .empty) ⟨(-420), (-88275), (some ⟨25135, (-98907), (-27002), 32280⟩)⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-362), (-86561), (some ⟨58413, (-227246), (-63854), 129010⟩)⟩ .empty) ⟨(-341), (-85047), (some ⟨86018, (-333942), (-94382), 209329⟩)⟩ .empty) ⟨(-317), (-80786), (some ⟨145334, (-562398), (-160181), 381698⟩)⟩ (.node .empty ⟨(-307), (-78773), (some ⟨187462, (-723866), (-207090), 503888⟩)⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-385), (-87479), (some ⟨40770, (-160722), (-43980), 78177⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-385), (-87479), (some ⟨40770, (-160722), (-43980), 78177⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-289), (-70741), (some ⟨308687, (-1169010), (-346912), 850222⟩)⟩ .empty) ⟨(-281), (-65040), (some ⟨404448, (-1525513), (-456220), 1125186⟩)⟩ .empty) ⟨(-274), (-57537), (some ⟨507065, (-1881133), (-580455), 1413235⟩)⟩ (.node .empty ⟨(-268), (-48270), (some ⟨642713, (-2371823), (-739380), 1799393⟩)⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-258), (-24579), (some ⟨924319, (-3299519), (-1097025), 2581564⟩)⟩ .empty) ⟨(-254), (-9065), (some ⟨1068054, (-3749705), (-1288676), 2977797⟩)⟩ .empty) ⟨(-250), 11786, (some ⟨1247809, (-4310785), (-1530504), 3474477⟩)⟩ (.node .empty ⟨(-247), 30362, (some ⟨1320331, (-4448049), (-1663545), 3664100⟩)⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-263), (-37223), (some ⟨767338, (-2785677), (-896191), 2145792⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-263), (-37223), (some ⟨767338, (-2785677), (-896191), 2145792⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-298), (-75904), (some ⟨235086, (-893547), (-263260), 638491⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-298), (-75904), (some ⟨235086, (-893547), (-263260), 638491⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-242), 70180, (some ⟨1400280, (-4501159), (-1862925), 3874894⟩)⟩ .empty) ⟨(-240), 89828, (some ⟨1405382, (-4421322), (-1920942), 3890452⟩)⟩ .empty) ⟨(-238), 110358, (some ⟨1219834, (-3642764), (-1773951), 3373169⟩)⟩ (.node (.node .empty ⟨(-236), 131340, (some ⟨1034919, (-2946197), (-1621494), 2897365⟩)⟩ .empty) ⟨(-235), 143272, (some ⟨1000359, (-2804941), (-1608009), 2817719⟩)⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-233), 165134, (some ⟨599509, (-1516811), (-1188612), 1812203⟩)⟩ .empty) ⟨(-232), 176605, (some ⟨585525, (-1464958), (-1193002), 1792567⟩)⟩ .empty) ⟨(-231), 186093, (some ⟨300409, (-675235), (-859022), 1107159⟩)⟩ (.node .empty ⟨(-230), 195297, (some ⟨205588, (-438830), (-752456), 897294⟩)⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-234), 156078, (some ⟨824665, (-2217770), (-1431653), 2372780⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-234), 156078, (some ⟨824665, (-2217770), (-1431653), 2372780⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-228), 210158, (some ⟨(-41169), 16198, (-429226), 388256⟩)⟩ .empty) ⟨(-227), 216569, (some ⟨(-273667), 107379, (-40970), 0⟩)⟩ .empty) ⟨(-226), 218959, (some ⟨(-283127), 70358, (-20089), 0⟩)⟩ (.node .empty ⟨(-225), 220984, (some ⟨(-291979), 34682, 0, 0⟩)⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-181), 224207, (some ⟨(-231761), (-502898), 0, 263952⟩)⟩ .empty) ⟨(-146), 224475, (some ⟨(-231650), (-502657), 0, 263806⟩)⟩ .empty) ⟨(-122), 225129, (some ⟨(-229639), (-523433), (-2716), 278763⟩)⟩ (.node .empty ⟨(-102), 226421, (some ⟨(-205994), (-610845), (-27169), 342630⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-224), 222770, (some ⟨(-286384), (-21190), 0, 26849⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-224), 222770, (some ⟨(-286384), (-21190), 0, 26849⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-229), 204513, (some ⟨25316, (-51837), (-522078), 502850⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-229), 204513, (some ⟨25316, (-51837), (-522078), 502850⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-244), 52698, (some ⟨1393750, (-4579985), (-1806153), 3860346⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-244), 52698, (some ⟨1393750, (-4579985), (-1806153), 3860346⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-47), 236858, (some ⟨(-57639), (-1176194), (-181687), 755778⟩)⟩ .empty) ⟨(-16), 251223, (some ⟨157966, (-1938087), (-402933), 1313870⟩)⟩ .empty) ⟨6, 270523, (some ⟨483587, (-3081689), (-740146), 2157424⟩)⟩ (.node (.node .empty ⟨21, 298025, (some ⟨877800, (-4296079), (-1141188), 3062180⟩)⟩ .empty) ⟨33, 339294, (some ⟨1380799, (-5744427), (-1655883), 4159372⟩)⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨43, 394946, (some ⟨1897250, (-6934594), (-2181263), 5100088⟩)⟩ .empty) ⟨46, 417240, (some ⟨1995865, (-6971366), (-2278995), 5160311⟩)⟩ .empty) ⟨49, 438442, (some ⟨2093326, (-7006143), (-2376706), 5221183⟩)⟩ (.node .empty ⟨51, 457756, (some ⟨2093956, (-6780508), (-2374138), 5080840⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨39, 370684, (some ⟨1671442, (-6418282), (-1950212), 4689065⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨39, 370684, (some ⟨1671442, (-6418282), (-1950212), 4689065⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨55, 493748, (some ⟨1969112, (-5946074), (-2236997), 4511283⟩)⟩ .empty) ⟨57, 513769, (some ⟨1916331, (-5641951), (-2173060), 4291757⟩)⟩ .empty) ⟨58, 525261, (some ⟨1813869, (-5239197), (-2062029), 3996651⟩)⟩ (.node .empty ⟨59, 534732, (some ⟨1688426, (-4782676), (-1926531), 3658161⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨61, 553523, (some ⟨1306808, (-3527534), (-1522871), 2722362⟩)⟩ .empty) ⟨62, 562451, (some ⟨1193299, (-3199667), (-1393992), 2458787⟩)⟩ .empty) ⟨63, 569850, (some ⟨1097605, (-2946237), (-1279223), 2241720⟩)⟩ (.node .empty ⟨64, 577452, (some ⟨864559, (-2299863), (-1030667), 1741263⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨60, 544048, (some ⟨1500484, (-4144776), (-1727943), 3185462⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨60, 544048, (some ⟨1500484, (-4144776), (-1727943), 3185462⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨53, 476888, (some ⟨2090202, (-6565090), (-2366563), 4944453⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨53, 476888, (some ⟨2090202, (-6565090), (-2366563), 4944453⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨66, 587945, (some ⟨346446, (-1006657), (-487084), 731170⟩)⟩ .empty) ⟨67, 591549, (some ⟨106399, (-492288), (-237746), 319534⟩)⟩ .empty) ⟨68, 593736, (some ⟨45084, (-405313), (-156068), 214087⟩)⟩ (.node .empty ⟨69, 594775, (some ⟨(-45602), (-225888), (-65589), 74866⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨71, 596445, (some ⟨(-97660), (-121836), (-16110), 0⟩)⟩ .empty) ⟨72, 597009, (some ⟨(-95628), (-126794), (-15003), 0⟩)⟩ .empty) ⟨128, 598565, (some ⟨(-138397), (-300309), 0, 141116⟩)⟩ (.node .empty ⟨171, 599430, (some ⟨(-138127), (-307629), 0, 145403⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨70, 595631, (some ⟨(-95814), (-127714), (-18322), 3656⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨70, 595631, (some ⟨(-95814), (-127714), (-18322), 3656⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨234, 603652, (some ⟨(-62406), (-569105), (-73043), 333869⟩)⟩ .empty) ⟨268, 610639, (some ⟨42289, (-924406), (-173566), 590046⟩)⟩ .empty) ⟨292, 618112, (some ⟨189564, (-1389126), (-311789), 923920⟩)⟩ (.node .empty ⟨311, 632284, (some ⟨394446, (-1982867), (-498881), 1348965⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨337, 666800, (some ⟨816369, (-2871516), (-853637), 1986821⟩)⟩ .empty) ⟨345, 684518, (some ⟨835540, (-2618313), (-833818), 1801907⟩)⟩ .empty) ⟨352, 698797, (some ⟨637006, (-1730522), (-607025), 1167001⟩)⟩ (.node .empty ⟨950, 710572, (some ⟨14036, (-56144), (-14607), 0⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨326, 647590, (some ⟨646711, (-2623116), (-724899), 1812690⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨326, 647590, (some ⟨646711, (-2623116), (-724899), 1812690⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨194, 600190, (some ⟨(-120693), (-368542), (-16807), 189188⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨194, 600190, (some ⟨(-120693), (-368542), (-16807), 189188⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨65, 583034, (some ⟨601912, (-1616186), (-754429), 1210780⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨65, 583034, (some ⟨601912, (-1616186), (-754429), 1210780⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-71), 230395, (some ⟨(-142921), (-846448), (-92368), 514488⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-71), 230395, (some ⟨(-142921), (-846448), (-92368), 514488⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3lll : Staircase := (.node (.node (.node .empty ⟨(-776), (-134142), (some ⟨14036, (-56144), (-14607), 0⟩)⟩ .empty) ⟨(-606), (-134040), (some ⟨13990, (-56156), (-14591), 0⟩)⟩ (.node .empty ⟨(-530), (-132393), (some ⟨16020, (-62985), (-17564), 6042⟩)⟩ .empty)) ⟨(-488), (-131515), (some ⟨29002, (-115057), (-32110), 44988⟩)⟩ (.node (.node .empty ⟨(-444), (-125679), (some ⟨63205, (-246016), (-71912), 145840⟩)⟩ .empty) ⟨(-424), (-123556), (some ⟨99317, (-383578), (-114163), 252181⟩)⟩ .empty))
private theorem g3lll_ok : g3lll.pass checker3 = true := by decide +kernel
def g3llr : Staircase := (.node (.node (.node .empty ⟨(-390), (-102389), (some ⟨251459, (-923606), (-303724), 691247⟩)⟩ .empty) ⟨(-378), (-84327), (some ⟨372344, (-1329184), (-462988), 1036559⟩)⟩ (.node .empty ⟨(-368), (-57305), (some ⟨487907, (-1655774), (-641206), 1360912⟩)⟩ .empty)) ⟨(-361), (-30474), (some ⟨552200, (-1781163), (-772555), 1544343⟩)⟩ (.node (.node .empty ⟨(-356), (-7125), (some ⟨530204, (-1610916), (-807396), 1495282⟩)⟩ .empty) ⟨(-352), 10721, (some ⟨417646, (-1164276), (-731027), 1208705⟩)⟩ .empty))
private theorem g3llr_ok : g3llr.pass checker3 = true := by decide +kernel
def g3ll : Staircase := .node g3lll ⟨(-405), (-114870), (some ⟨161670, (-610081), (-190160), 433122⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-405), (-114870), (some ⟨161670, (-610081), (-190160), 433122⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrl : Staircase := (.node (.node (.node .empty ⟨(-346), 38820, (some ⟨139207, (-317556), (-462360), 557770⟩)⟩ .empty) ⟨(-344), 45417, (some ⟨6480, (-20308), (-301842), 270080⟩)⟩ (.node .empty ⟨(-343), 50991, (some ⟨(-4907), (-171), (-293171), 253275⟩)⟩ .empty)) ⟨(-342), 52047, (some ⟨(-47693), 18765, (-227902), 186932⟩)⟩ (.node (.node .empty ⟨(-341), 55041, (some ⟨(-160134), 62832, (-40970), 0⟩)⟩ .empty) ⟨(-340), 56683, (some ⟨(-167089), 35390, (-25456), 0⟩)⟩ .empty))
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := (.node (.node (.node .empty ⟨(-338), 59264, (some ⟨(-177248), (-1612), (-4140), 0⟩)⟩ .empty) ⟨(-301), 62122, (some ⟨(-145097), (-314847), 0, 149931⟩)⟩ (.node .empty ⟨(-255), 63084, (some ⟨(-144901), (-313905), 0, 149227⟩)⟩ .empty)) ⟨(-202), 68522, (some ⟨(-114705), (-425407), (-32855), 232711⟩)⟩ (.node (.node .empty ⟨(-143), 93086, (some ⟨24579, (-936437), (-182659), 612743⟩)⟩ .empty) ⟨(-108), 134814, (some ⟨282069, (-1773416), (-459568), 1247975⟩)⟩ .empty))
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by decide +kernel
def g3lr : Staircase := .node g3lrl ⟨(-339), 58070, (some ⟨(-173040), 13064, (-12631), 0⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-339), 58070, (some ⟨(-173040), 13064, (-12631), 0⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-349), 24875, (some ⟨276368, (-702635), (-601417), 868563⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-349), 24875, (some ⟨276368, (-702635), (-601417), 868563⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rll : Staircase := (.node (.node (.node .empty ⟨(-75), 226662, (some ⟨955843, (-3486867), (-1214238), 2656235⟩)⟩ .empty) ⟨(-69), 257145, (some ⟨1087641, (-3610608), (-1377233), 2821058⟩)⟩ (.node .empty ⟨(-65), 284340, (some ⟨1135986, (-3534695), (-1448442), 2821062⟩)⟩ .empty)) ⟨(-62), 305702, (some ⟨1179423, (-3539758), (-1507452), 2858327⟩)⟩ (.node (.node .empty ⟨(-59), 327856, (some ⟨1106709, (-3166358), (-1440171), 2605382⟩)⟩ .empty) ⟨(-57), 344419, (some ⟨1043830, (-2905317), (-1377827), 2419456⟩)⟩ .empty))
private theorem g3rll_ok : g3rll.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := (.node (.node (.node .empty ⟨(-53), 372831, (some ⟨752793, (-2050758), (-1051272), 1728528⟩)⟩ .empty) ⟨(-51), 386848, (some ⟨589155, (-1642664), (-861041), 1375922⟩)⟩ (.node .empty ⟨(-50), 391623, (some ⟨458579, (-1336835), (-708656), 1107321⟩)⟩ .empty)) ⟨(-48), 400520, (some ⟨108788, (-558112), (-314852), 437530⟩)⟩ (.node (.node .empty ⟨(-47), 402961, (some ⟨(-48682), (-246083), (-142063), 167496⟩)⟩ .empty) ⟨(-46), 405123, (some ⟨(-78086), (-217599), (-97095), 115421⟩)⟩ .empty))
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by decide +kernel
def g3rl : Staircase := .node g3rll ⟨(-55), 358817, (some ⟨871184, (-2348152), (-1193821), 1994374⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-55), 358817, (some ⟨871184, (-2348152), (-1193821), 1994374⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrl : Staircase := (.node (.node (.node .empty ⟨(-44), 407616, (some ⟨(-150761), (-88418), (-16666), 0⟩)⟩ .empty) ⟨(-43), 408811, (some ⟨(-150210), (-88093), (-16861), 0⟩)⟩ (.node .empty ⟨(-42), 410093, (some ⟨(-149135), (-91184), (-16105), 0⟩)⟩ .empty)) ⟨(-41), 411323, (some ⟨(-150486), (-96229), (-12594), 0⟩)⟩ (.node (.node .empty ⟨(-39), 413269, (some ⟨(-164381), (-98127), 0, 0⟩)⟩ .empty) ⟨26, 414604, (some ⟨(-173233), (-375899), 0, 186949⟩)⟩ .empty))
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := (.node (.node (.node .empty ⟨106, 422795, (some ⟨(-112452), (-585380), (-60128), 339249⟩)⟩ .empty) ⟨160, 448999, (some ⟨82167, (-1229030), (-252152), 809497⟩)⟩ (.node .empty ⟨196, 493863, (some ⟨466153, (-2384231), (-625873), 1659292⟩)⟩ .empty)) ⟨224, 576636, (some ⟨969953, (-3325162), (-1077586), 2376422⟩)⟩ (.node (.node .empty ⟨359, 628334, (some ⟨(-50228), (-117941), (-1130), 30505⟩)⟩ .empty) ⟨440, 638978, (some ⟨2793, (-282259), (-50204), 149068⟩)⟩ .empty))
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by decide +kernel
def g3rr : Staircase := .node g3rrl ⟨57, 415333, (some ⟨(-173188), (-375801), 0, 186890⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨57, 415333, (some ⟨(-173188), (-375801), 0, 186890⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-45), 406466, (some ⟨(-123368), (-136197), (-46966), 42735⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-45), 406466, (some ⟨(-123368), (-136197), (-46966), 42735⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-86), 188060, (some ⟨666512, (-2854551), (-882838), 2105732⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-86), 188060, (some ⟨666512, (-2854551), (-882838), 2105732⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4ll : Staircase := (.node (.node (.node .empty ⟨(-370), (-45072), (some ⟨(-90772), (-196254), 0, 78015⟩)⟩ .empty) ⟨(-268), 8027, (some ⟨(-12979), (-474847), (-87440), 289821⟩)⟩ .empty) ⟨(-217), 68623, (some ⟨209429, (-1177473), (-342151), 843610⟩)⟩ (.node .empty ⟨(-191), 120126, (some ⟨527215, (-1894711), (-734350), 1493886⟩)⟩ .empty))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node .empty ⟨(-170), 202419, (some ⟨536168, (-1430652), (-841831), 1314941⟩)⟩ .empty) ⟨(-166), 216692, (some ⟨351438, (-992773), (-627177), 923438⟩)⟩ .empty) ⟨(-163), 223857, (some ⟨116563, (-529936), (-337780), 465947⟩)⟩ (.node .empty ⟨(-160), 227586, (some ⟨(-112385), (-113104), (-63693), 57799⟩)⟩ .empty))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-177), 175295, (some ⟨675198, (-1950414), (-967540), 1683978⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-177), 175295, (some ⟨675198, (-1950414), (-967540), 1683978⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node .empty ⟨(-156), 232500, (some ⟨(-147019), (-58988), (-20929), 0⟩)⟩ .empty) ⟨(-154), 235056, (some ⟨(-163189), (-65324), (-5394), 0⟩)⟩ .empty) ⟨(-152), 237014, (some ⟨(-167257), (-70530), 0, 0⟩)⟩ (.node .empty ⟨(-89), 238877, (some ⟨(-162710), (-353022), 0, 173068⟩)⟩ .empty))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node .empty ⟨65, 361492, (some ⟨214421, (-1568475), (-385704), 1078282⟩)⟩ .empty) ⟨99, 429446, (some ⟨714987, (-2813523), (-889616), 2041585⟩)⟩ .empty) ⟨203, 504876, (some ⟨(-97167), (-210842), 0, 86870⟩)⟩ (.node .empty ⟨250, 531013, (some ⟨(-92309), (-224155), (-4307), 96177⟩)⟩ .empty))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨6, 274585, (some ⟨(-79680), (-636738), (-85581), 383395⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨6, 274585, (some ⟨(-79680), (-636738), (-85581), 383395⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-158), 229911, (some ⟨(-147543), (-57902), (-21092), 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-158), 229911, (some ⟨(-147543), (-57902), (-21092), 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box005
