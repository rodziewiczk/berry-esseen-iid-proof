module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box026
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-30000),(-10000),14000,17000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-192), (-54245), none⟩ .empty) ⟨(-191), (-54212), none⟩ .empty) ⟨(-190), (-54179), none⟩ (.node .empty ⟨(-189), (-54145), none⟩ .empty))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-187), (-54077), none⟩ .empty) ⟨(-186), (-54041), none⟩ .empty) ⟨(-185), (-54006), none⟩ (.node .empty ⟨(-184), (-53969), none⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-188), (-54111), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-188), (-54111), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llr : Staircase := (.node (.node (.node (.node .empty ⟨(-182), (-53895), none⟩ .empty) ⟨(-181), (-53857), none⟩ .empty) ⟨(-180), (-53818), none⟩ (.node .empty ⟨(-179), (-53778), none⟩ .empty)) ⟨(-178), (-53738), none⟩ (.node (.node .empty ⟨(-177), (-53697), none⟩ .empty) ⟨(-176), (-53656), none⟩ (.node .empty ⟨(-175), (-53613), none⟩ .empty)))
private theorem g1llr_ok : g1llr.pass checker1 = true := by decide +kernel
def g1ll : Staircase := .node g1lll ⟨(-183), (-53932), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-183), (-53932), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-173), (-53527), none⟩ .empty) ⟨(-172), (-53482), none⟩ .empty) ⟨(-171), (-53437), none⟩ (.node .empty ⟨(-170), (-53391), none⟩ .empty))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-168), (-53297), none⟩ .empty) ⟨(-167), (-53248), none⟩ .empty) ⟨(-166), (-53199), none⟩ (.node .empty ⟨(-165), (-53148), none⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-169), (-53344), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-169), (-53344), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrr : Staircase := (.node (.node (.node (.node .empty ⟨(-163), (-53045), none⟩ .empty) ⟨(-162), (-52992), none⟩ .empty) ⟨(-161), (-52938), none⟩ (.node .empty ⟨(-160), (-52883), none⟩ .empty)) ⟨(-159), (-52827), none⟩ (.node (.node .empty ⟨(-53), (-52807), (some ⟨(-14086), (-51209), 16785, 0⟩)⟩ .empty) ⟨(-44), (-49659), (some ⟨(-9071), (-52774), 11316, 0⟩)⟩ (.node .empty ⟨(-40), (-43763), (some ⟨(-3160), (-52023), 4389, 0⟩)⟩ .empty)))
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by decide +kernel
def g1lr : Staircase := .node g1lrl ⟨(-164), (-53097), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-164), (-53097), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-174), (-53571), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-174), (-53571), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-36), (-32869), (some ⟨0, (-57109), 0, 7255⟩)⟩ .empty) ⟨(-34), (-24486), (some ⟨0, (-64632), 0, 16480⟩)⟩ .empty) ⟨(-32), (-13371), (some ⟨0, (-80545), 0, 30625⟩)⟩ (.node .empty ⟨(-30), 1577, (some ⟨0, (-92234), 0, 46140⟩)⟩ .empty))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-28), 21951, (some ⟨0, (-108000), 0, 67030⟩)⟩ .empty) ⟨(-27), 34991, (some ⟨0, (-110021), 0, 76909⟩)⟩ .empty) ⟨(-26), 50327, (some ⟨0, (-113583), 0, 88839⟩)⟩ (.node .empty ⟨(-25), 68670, (some ⟨0, (-115073), 0, 101501⟩)⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-29), 10918, (some ⟨0, (-94991), 0, 54021⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-29), 10918, (some ⟨0, (-94991), 0, 54021⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlr : Staircase := (.node (.node (.node (.node .empty ⟨(-23), 113816, none⟩ .empty) ⟨(-22), 126082, none⟩ .empty) ⟨(-21), 139566, none⟩ (.node .empty ⟨(-20), 154407, none⟩ .empty)) ⟨(-19), 170761, none⟩ (.node (.node .empty ⟨(-18), 188796, none⟩ .empty) ⟨(-17), 208693, none⟩ (.node .empty ⟨(-16), 230642, none⟩ .empty)))
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by decide +kernel
def g1rl : Staircase := .node g1rll ⟨(-24), 102642, none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-24), 102642, none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨(-14), 266455, (some ⟨(-464516), 0, 111484, 70514⟩)⟩ .empty) ⟨(-13), 282588, (some ⟨(-559502), (-139875), 184402, 155089⟩)⟩ .empty) ⟨(-12), 294099, (some ⟨(-564245), (-141061), 171090, 141876⟩)⟩ (.node .empty ⟨(-11), 303840, (some ⟨(-611056), (-233511), 209386, 194605⟩)⟩ .empty))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨(-9), 324356, (some ⟨(-656480), (-299301), 237553, 236499⟩)⟩ .empty) ⟨(-8), 334963, (some ⟨(-657740), (-337302), 227818, 237444⟩)⟩ .empty) ⟨(-7), 345972, (some ⟨(-678610), (-383277), 242471, 264506⟩)⟩ (.node .empty ⟨(-6), 357928, (some ⟨(-699891), (-428440), 256814, 291451⟩)⟩ .empty))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨(-10), 313895, (some ⟨(-631013), (-252254), 219294, 207718⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-10), 313895, (some ⟨(-631013), (-252254), 219294, 207718⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrr : Staircase := (.node (.node (.node (.node .empty ⟨(-2), 424868, (some ⟨(-771323), (-640791), 292347, 393775⟩)⟩ .empty) ⟨0, 479855, (some ⟨(-763116), (-747854), 265474, 407754⟩)⟩ .empty) ⟨1, 516848, (some ⟨(-762131), (-813691), 254738, 421488⟩)⟩ (.node .empty ⟨2, 560983, (some ⟨(-717133), (-842191), 216201, 399705⟩)⟩ .empty)) ⟨3, 610133, (some ⟨(-595701), (-776471), 141952, 317007⟩)⟩ (.node (.node .empty ⟨4, 659877, (some ⟨(-473351), (-673033), 83271, 233449⟩)⟩ .empty) ⟨5, 702129, (some ⟨(-269818), (-438782), 17214, 106737⟩)⟩ (.node .empty ⟨6, 730353, (some ⟨(-88495), (-145034), 0, 0⟩)⟩ .empty)))
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by decide +kernel
def g1rr : Staircase := .node g1rrl ⟨(-4), 386554, (some ⟨(-747359), (-533828), 288973, 354768⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-4), 386554, (some ⟨(-747359), (-533828), 288973, 354768⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-15), 254838, none⟩ g1rr
private theorem g1r_point : checker1 ⟨(-15), 254838, none⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-38), (-39331), (some ⟨0, (-51137), 0, 0⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-38), (-39331), (some ⟨0, (-51137), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-144), (-103757), none⟩ .empty) ⟨(-143), (-103605), none⟩ (.node .empty ⟨(-142), (-103450), none⟩ .empty)) ⟨(-141), (-103292), none⟩ (.node (.node .empty ⟨(-140), (-103131), none⟩ .empty) ⟨(-139), (-102966), none⟩ (.node .empty ⟨(-138), (-102797), none⟩ .empty)))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-136), (-102450), none⟩ .empty) ⟨(-135), (-102270), none⟩ (.node .empty ⟨(-134), (-102087), none⟩ .empty)) ⟨(-133), (-101899), none⟩ (.node (.node .empty ⟨(-132), (-101707), none⟩ .empty) ⟨(-131), (-101511), none⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-137), (-102625), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-137), (-102625), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-129), (-101106), none⟩ .empty) ⟨(-128), (-100896), none⟩ (.node .empty ⟨(-127), (-100681), none⟩ .empty)) ⟨(-126), (-100462), none⟩ (.node (.node .empty ⟨(-125), (-100237), none⟩ .empty) ⟨(-124), (-100007), none⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-122), (-99530), none⟩ .empty) ⟨(-121), (-99282), none⟩ (.node .empty ⟨(-120), (-99029), none⟩ .empty)) ⟨(-119), (-98770), none⟩ (.node (.node .empty ⟨(-118), (-98504), none⟩ .empty) ⟨(-117), (-98231), none⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-123), (-99771), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-123), (-99771), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-130), (-101311), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-130), (-101311), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-115), (-97665), none⟩ .empty) ⟨(-114), (-97371), none⟩ (.node .empty ⟨(-113), (-97070), none⟩ .empty)) ⟨(-112), (-96760), none⟩ (.node (.node .empty ⟨(-111), (-96443), none⟩ .empty) ⟨(-110), (-96117), none⟩ (.node .empty ⟨(-109), (-95782), none⟩ .empty)))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-107), (-95085), none⟩ .empty) ⟨(-106), (-94722), none⟩ (.node .empty ⟨(-105), (-94350), none⟩ .empty)) ⟨(-104), (-93966), none⟩ (.node (.node .empty ⟨(-103), (-93572), none⟩ .empty) ⟨(-102), (-93167), none⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-108), (-95438), none⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-108), (-95438), none⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-100), (-92320), none⟩ .empty) ⟨(-99), (-91879), none⟩ (.node .empty ⟨(-98), (-91424), none⟩ .empty)) ⟨(-97), (-90956), none⟩ (.node (.node .empty ⟨(-96), (-90473), none⟩ .empty) ⟨(-95), (-89976), none⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-93), (-88935), none⟩ .empty) ⟨(-92), (-88390), none⟩ (.node .empty ⟨(-91), (-87828), none⟩ .empty)) ⟨(-90), (-87248), none⟩ (.node (.node .empty ⟨(-89), (-86649), none⟩ .empty) ⟨(-88), (-86030), none⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-94), (-89463), none⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-94), (-89463), none⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-101), (-92750), none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-101), (-92750), none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-116), (-97952), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-116), (-97952), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-86), (-84731), none⟩ .empty) ⟨(-85), (-84049), none⟩ (.node .empty ⟨(-84), (-83343), none⟩ .empty)) ⟨(-83), (-82613), none⟩ (.node (.node .empty ⟨(-82), (-81858), none⟩ .empty) ⟨(-81), (-81076), none⟩ (.node .empty ⟨(-80), (-80266), none⟩ .empty)))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-50), (-78903), (some ⟨(-6835), (-18816), 649, (-17676)⟩)⟩ .empty) ⟨(-45), (-59782), (some ⟨(-26483), 11947, 0, (-28681)⟩)⟩ (.node .empty ⟨(-41), (-45816), (some ⟨(-49127), 28634, 0, (-35042)⟩)⟩ .empty)) ⟨(-38), (-30199), (some ⟨(-64847), 39256, 0, (-37588)⟩)⟩ (.node (.node .empty ⟨(-35), (-10890), (some ⟨(-86643), 48513, 3011, (-37959)⟩)⟩ .empty) ⟨(-33), 771, (some ⟨(-121538), 33600, 23257, (-17713)⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-79), (-79427), none⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-79), (-79427), none⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-29), 30969, (some ⟨(-165964), 7703, 34456, 0⟩)⟩ .empty) ⟨(-28), 40350, (some ⟨(-173518), 8691, 34790, 0⟩)⟩ (.node .empty ⟨(-27), 50383, (some ⟨(-181449), 9357, 35102, 0⟩)⟩ .empty)) ⟨(-26), 61073, (some ⟨(-189659), 9295, 35242, 0⟩)⟩ (.node (.node .empty ⟨(-25), 75792, (some ⟨(-197917), 8202, 35052, 0⟩)⟩ .empty) ⟨(-24), 86608, (some ⟨(-203985), (-2011), 30995, 0⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-22), 116646, (some ⟨(-213507), (-14299), 24938, 0⟩)⟩ .empty) ⟨(-21), 132245, (some ⟨(-214575), (-21959), 20140, 0⟩)⟩ (.node .empty ⟨(-20), 149258, (some ⟨(-213942), (-28305), 15081, 0⟩)⟩ .empty)) ⟨(-19), 167628, (some ⟨(-212058), (-33072), 9883, 0⟩)⟩ (.node (.node .empty ⟨(-18), 187297, (some ⟨(-209516), (-36034), 4721, 0⟩)⟩ .empty) ⟨(-17), 208188, (some ⟨(-207237), (-36852), 0, 0⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-23), 102485, (some ⟨(-210439), (-5706), 29358, 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-23), 102485, (some ⟨(-210439), (-5706), 29358, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-31), 14898, (some ⟨(-148665), 16741, 37065, 0⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-31), 14898, (some ⟨(-148665), 16741, 37065, 0⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨(-15), 247345, (some ⟨(-238711), 23777, 5453, (-35517)⟩)⟩ .empty) ⟨(-14), 266702, (some ⟨(-243385), 23304, 4741, (-36229)⟩)⟩ (.node .empty ⟨(-13), 278601, (some ⟨(-274997), 0, 33550, (-7420)⟩)⟩ .empty)) ⟨(-12), 293428, (some ⟨(-291633), (-18217), 39452, 1⟩)⟩ (.node (.node .empty ⟨(-11), 313442, (some ⟨(-296830), (-24666), 38915, 1⟩)⟩ .empty) ⟨(-10), 331305, (some ⟨(-302755), (-36113), 37961, 1⟩)⟩ (.node .empty ⟨(-9), 354643, (some ⟨(-303341), (-35563), 38006, 0⟩)⟩ .empty)))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨(-7), 389770, (some ⟨(-316562), (-79140), 46236, 11861⟩)⟩ .empty) ⟨(-6), 406613, (some ⟨(-319853), (-114719), 52548, 24035⟩)⟩ (.node .empty ⟨(-5), 422665, (some ⟨(-316042), (-122070), 54293, 27199⟩)⟩ .empty)) ⟨(-4), 429578, (some ⟨(-327113), (-144082), 74502, 52307⟩)⟩ (.node (.node .empty ⟨(-3), 441986, (some ⟨(-341681), (-170533), 96572, 80843⟩)⟩ .empty) ⟨(-2), 452541, (some ⟨(-349814), (-192060), 108206, 98377⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨(-8), 370348, (some ⟨(-322462), (-80616), 51570, 17319⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-8), 370348, (some ⟨(-322462), (-80616), 51570, 17319⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨0, 474631, (some ⟨(-333481), (-216057), 93416, 93015⟩)⟩ .empty) ⟨1, 486322, (some ⟨(-334208), (-231552), 95487, 100212⟩)⟩ (.node .empty ⟨2, 498770, (some ⟨(-336205), (-250556), 98934, 110066⟩)⟩ .empty)) ⟨3, 512913, (some ⟨(-337893), (-272723), 102160, 121113⟩)⟩ (.node (.node .empty ⟨4, 537694, (some ⟨(-338001), (-297920), 104151, 132557⟩)⟩ .empty) ⟨5, 554583, (some ⟨(-314942), (-305628), 86265, 120910⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨7, 588992, (some ⟨(-254691), (-297595), 48813, 88244⟩)⟩ .empty) ⟨8, 606797, (some ⟨(-215519), (-270951), 30542, 64260⟩)⟩ (.node .empty ⟨9, 627877, (some ⟨(-191681), (-262412), 21842, 54753⟩)⟩ .empty)) ⟨10, 648748, (some ⟨(-115515), (-176886), 0, 10996⟩)⟩ (.node (.node .empty ⟨11, 663162, (some ⟨(-96360), (-147000), 0, 0⟩)⟩ .empty) ⟨12, 675017, (some ⟨(-56416), (-121435), 0, 0⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨6, 567597, (some ⟨(-275336), (-291156), 59460, 93709⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨6, 567597, (some ⟨(-275336), (-291156), 59460, 93709⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨(-1), 463344, (some ⟨(-352003), (-209356), 111794, 107270⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨(-1), 463344, (some ⟨(-352003), (-209356), 111794, 107270⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-16), 228107, (some ⟨(-231731), 12674, 8181, (-25520)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-16), 228107, (some ⟨(-231731), 12674, 8181, (-25520)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-87), (-85391), none⟩ g2r
private theorem g2_point : checker2 ⟨(-87), (-85391), none⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 7 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-96), (-136253), none⟩ .empty) ⟨(-95), (-135529), none⟩ .empty) ⟨(-94), (-134784), none⟩ (.node (.node .empty ⟨(-93), (-134016), none⟩ .empty) ⟨(-92), (-133225), none⟩ .empty))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-90), (-131567), none⟩ .empty) ⟨(-89), (-130699), none⟩ .empty) ⟨(-88), (-129803), none⟩ (.node .empty ⟨(-87), (-128879), none⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-91), (-132409), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-91), (-132409), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-85), (-126938), none⟩ .empty) ⟨(-84), (-125920), none⟩ .empty) ⟨(-83), (-124867), none⟩ (.node .empty ⟨(-82), (-123778), none⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-80), (-121488), none⟩ .empty) ⟨(-79), (-120283), none⟩ .empty) ⟨(-78), (-119035), none⟩ (.node .empty ⟨(-77), (-117742), none⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-81), (-122653), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-81), (-122653), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-86), (-127924), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-86), (-127924), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-75), (-115016), none⟩ .empty) ⟨(-74), (-113577), none⟩ .empty) ⟨(-73), (-112084), none⟩ (.node .empty ⟨(-72), (-110535), none⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-70), (-107257), none⟩ .empty) ⟨(-69), (-105522), none⟩ .empty) ⟨(-68), (-103719), none⟩ (.node .empty ⟨(-67), (-101844), none⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-71), (-108927), none⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-71), (-108927), none⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-65), (-97863), none⟩ .empty) ⟨(-64), (-95748), none⟩ .empty) ⟨(-63), (-93546), none⟩ (.node .empty ⟨(-62), (-91250), none⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-42), (-58911), (some ⟨(-63855), (-6076), 3519, (-19591)⟩)⟩ .empty) ⟨(-38), (-33640), (some ⟨(-77281), 11825, 0, (-27111)⟩)⟩ .empty) ⟨(-34), (-992), (some ⟨(-104403), 36511, 0, (-40970)⟩)⟩ (.node .empty ⟨(-31), 27582, (some ⟨(-132875), 27715, 11687, (-29283)⟩)⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-47), (-88912), (some ⟨(-54117), (-8805), 12377, (-15310)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-47), (-88912), (some ⟨(-54117), (-8805), 12377, (-15310)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-66), (-99893), none⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-66), (-99893), none⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-76), (-116403), none⟩ g3lr
private theorem g3l_point : checker3 ⟨(-76), (-116403), none⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-26), 68995, (some ⟨(-186985), 3420, 40970, 0⟩)⟩ .empty) ⟨(-24), 88748, (some ⟨(-200150), (-3111), 40711, 1⟩)⟩ .empty) ⟨(-23), 100279, (some ⟨(-205984), (-6181), 40455, 1⟩)⟩ (.node (.node .empty ⟨(-22), 111119, (some ⟨(-210981), (-8853), 40038, 0⟩)⟩ .empty) ⟨(-21), 120683, (some ⟨(-215593), (-10669), 39892, 0⟩)⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-19), 141349, (some ⟨(-224384), (-15193), 39365, 0⟩)⟩ .empty) ⟨(-18), 155121, (some ⟨(-227925), (-20419), 37907, 0⟩)⟩ .empty) ⟨(-17), 168777, (some ⟨(-230761), (-25793), 36232, 0⟩)⟩ (.node .empty ⟨(-16), 183679, (some ⟨(-232766), (-31453), 34229, 0⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-20), 129101, (some ⟨(-220066), (-12743), 39682, 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-20), 129101, (some ⟨(-220066), (-12743), 39682, 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-14), 214754, (some ⟨(-231481), (-45932), 27240, 0⟩)⟩ .empty) ⟨(-13), 231739, (some ⟨(-227530), (-53765), 22250, 0⟩)⟩ .empty) ⟨(-12), 249794, (some ⟨(-222019), (-60119), 17061, 0⟩)⟩ (.node .empty ⟨(-11), 268835, (some ⟨(-216208), (-63538), 12029, (-839)⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-9), 304752, (some ⟨(-224563), (-29068), 11588, (-26959)⟩)⟩ .empty) ⟨(-8), 322305, (some ⟨(-222082), (-30246), 10496, (-27953)⟩)⟩ .empty) ⟨(-7), 339083, (some ⟨(-220315), (-32730), 10205, (-28037)⟩)⟩ (.node .empty ⟨(-6), 353014, (some ⟨(-240624), (-58364), 36106, 0⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-10), 287345, (some ⟨(-217768), (-38420), 9738, (-18846)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-10), 287345, (some ⟨(-217768), (-38420), 9738, (-18846)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-15), 198955, (some ⟨(-233829), (-36774), 32074, 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-15), 198955, (some ⟨(-233829), (-36774), 32074, 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨(-4), 379181, (some ⟨(-235684), (-68066), 34536, 1⟩)⟩ .empty) ⟨(-3), 393550, (some ⟨(-231516), (-72027), 33789, 1⟩)⟩ .empty) ⟨(-2), 407450, (some ⟨(-228147), (-82125), 32036, 1⟩)⟩ (.node .empty ⟨(-1), 422305, (some ⟨(-221748), (-83906), 31407, 0⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨1, 448680, (some ⟨(-209014), (-81482), 31591, 0⟩)⟩ .empty) ⟨2, 460702, (some ⟨(-201264), (-91427), 28595, 0⟩)⟩ .empty) ⟨3, 472662, (some ⟨(-194731), (-92085), 28112, 0⟩)⟩ (.node .empty ⟨4, 483902, (some ⟨(-188572), (-96012), 28468, 1849⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨0, 435402, (some ⟨(-215158), (-84346), 31075, 0⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨0, 435402, (some ⟨(-215158), (-84346), 31075, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨8, 515248, (some ⟨(-173339), (-126768), 37991, 23168⟩)⟩ .empty) ⟨10, 532878, (some ⟨(-158119), (-139029), 32282, 24078⟩)⟩ .empty) ⟨11, 543943, (some ⟨(-147163), (-140463), 26480, 20067⟩)⟩ (.node .empty ⟨12, 555796, (some ⟨(-136244), (-142472), 21575, 17280⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨14, 581130, (some ⟨(-100428), (-123854), 7003, 0⟩)⟩ .empty) ⟨15, 592411, (some ⟨(-88246), (-125963), 3917, 0⟩)⟩ .empty) ⟨16, 603874, (some ⟨(-75263), (-127279), 675, 0⟩)⟩ (.node .empty ⟨18, 619270, (some ⟨(-48870), (-110827), 0, (-2503)⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨13, 567863, (some ⟨(-125299), (-144709), 17303, 15298⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨13, 567863, (some ⟨(-125299), (-144709), 17303, 15298⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨6, 500387, (some ⟨(-185715), (-112782), 40173, 19032⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨6, 500387, (some ⟨(-185715), (-112782), 40173, 19032⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-5), 366897, (some ⟨(-238980), (-63777), 35319, 0⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-5), 366897, (some ⟨(-238980), (-63777), 35319, 0⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-28), 53823, (some ⟨(-162077), 16554, 23834, (-17136)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-28), 53823, (some ⟨(-162077), 16554, 23834, (-17136)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 7 c d
def g4ll : Staircase := (.node (.node (.node (.node .empty ⟨(-48), (-69432), none⟩ .empty) ⟨(-47), (-63974), none⟩ .empty) ⟨(-46), (-58258), none⟩ (.node .empty ⟨(-45), (-52269), none⟩ .empty)) ⟨(-44), (-45992), none⟩ (.node (.node .empty ⟨(-43), (-39411), none⟩ .empty) ⟨(-42), (-32508), none⟩ (.node .empty ⟨(-41), (-25267), none⟩ .empty)))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node (.node .empty ⟨(-39), (-9689), none⟩ .empty) ⟨(-38), (-1313), none⟩ .empty) ⟨(-37), 7484, none⟩ (.node .empty ⟨(-36), 16722, none⟩ .empty)) ⟨(-35), 26426, none⟩ (.node (.node .empty ⟨(-34), 36619, none⟩ .empty) ⟨(-30), 37625, (some ⟨(-123565), 16696, 0, (-37959)⟩)⟩ (.node .empty ⟨(-26), 77352, (some ⟨(-145646), 15711, 6215, (-34755)⟩)⟩ .empty)))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-40), (-17667), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-40), (-17667), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node (.node .empty ⟨(-20), 129232, (some ⟨(-186498), (-10202), 32526, (-7593)⟩)⟩ .empty) ⟨(-17), 156755, (some ⟨(-201713), (-24265), 38948, 1⟩)⟩ .empty) ⟨(-14), 181791, (some ⟨(-206622), (-32999), 36975, 0⟩)⟩ (.node .empty ⟨(-12), 204963, (some ⟨(-207733), (-38952), 35298, 0⟩)⟩ .empty)) ⟨(-10), 229822, (some ⟨(-206834), (-45214), 33118, 0⟩)⟩ (.node (.node .empty ⟨(-8), 257551, (some ⟨(-201866), (-58473), 26851, 0⟩)⟩ .empty) ⟨(-6), 285294, (some ⟨(-194890), (-71563), 19727, 0⟩)⟩ (.node .empty ⟨(-4), 317319, (some ⟨(-177268), (-55363), 7695, (-16481)⟩)⟩ .empty)))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node (.node .empty ⟨(-2), 353982, (some ⟨(-178264), (-41941), 8280, (-28055)⟩)⟩ .empty) ⟨(-1), 368885, (some ⟨(-175388), (-42000), 7998, (-29472)⟩)⟩ .empty) ⟨1, 384496, (some ⟨(-184721), (-63572), 33597, (-595)⟩)⟩ (.node .empty ⟨3, 405508, (some ⟨(-177016), (-75385), 30865, 0⟩)⟩ .empty)) ⟨5, 423734, (some ⟨(-164513), (-77197), 29639, 0⟩)⟩ (.node (.node .empty ⟨8, 453306, (some ⟨(-145124), (-80898), 27032, 0⟩)⟩ .empty) ⟨12, 490709, (some ⟨(-118923), (-85726), 22522, 0⟩)⟩ (.node .empty ⟨17, 522538, (some ⟨(-92475), (-89427), 18256, 0⟩)⟩ .empty)))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨(-3), 335776, (some ⟨(-177371), (-48615), 7521, (-22343)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-3), 335776, (some ⟨(-177371), (-48615), 7521, (-22343)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-23), 106271, (some ⟨(-170143), 850, 21263, (-19707)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-23), 106271, (some ⟨(-170143), 850, 21263, (-19707)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box026
