module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box034
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-10000),(-5000),17000,20000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-192), (-66536), none⟩ .empty) ⟨(-191), (-66503), none⟩ .empty) ⟨(-190), (-66470), none⟩ (.node .empty ⟨(-189), (-66436), none⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-187), (-66368), none⟩ .empty) ⟨(-186), (-66332), none⟩ .empty) ⟨(-185), (-66297), none⟩ (.node .empty ⟨(-184), (-66260), none⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-188), (-66402), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-188), (-66402), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllr : Staircase := (.node (.node (.node (.node .empty ⟨(-182), (-66186), none⟩ .empty) ⟨(-181), (-66148), none⟩ .empty) ⟨(-180), (-66109), none⟩ (.node .empty ⟨(-179), (-66069), none⟩ .empty)) ⟨(-178), (-66029), none⟩ (.node (.node .empty ⟨(-177), (-65988), none⟩ .empty) ⟨(-176), (-65947), none⟩ (.node .empty ⟨(-175), (-65904), none⟩ .empty)))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-183), (-66223), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-183), (-66223), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-173), (-65818), none⟩ .empty) ⟨(-172), (-65773), none⟩ .empty) ⟨(-171), (-65728), none⟩ (.node .empty ⟨(-170), (-65682), none⟩ .empty)) ⟨(-169), (-65635), none⟩ (.node (.node .empty ⟨(-168), (-65588), none⟩ .empty) ⟨(-167), (-65539), none⟩ (.node .empty ⟨(-166), (-65490), none⟩ .empty)))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-164), (-65388), none⟩ .empty) ⟨(-163), (-65336), none⟩ .empty) ⟨(-162), (-65283), none⟩ (.node .empty ⟨(-161), (-65229), none⟩ .empty)) ⟨(-160), (-65174), none⟩ (.node (.node .empty ⟨(-159), (-65118), none⟩ .empty) ⟨(-158), (-65060), none⟩ (.node .empty ⟨(-157), (-65002), none⟩ .empty)))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-165), (-65439), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-165), (-65439), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-174), (-65862), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-174), (-65862), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-155), (-64882), none⟩ .empty) ⟨(-154), (-64820), none⟩ .empty) ⟨(-153), (-64757), none⟩ (.node .empty ⟨(-152), (-64693), none⟩ .empty)) ⟨(-151), (-64628), none⟩ (.node (.node .empty ⟨(-150), (-64561), none⟩ .empty) ⟨(-149), (-64493), none⟩ (.node .empty ⟨(-148), (-64424), none⟩ .empty)))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-146), (-64280), none⟩ .empty) ⟨(-145), (-64207), none⟩ .empty) ⟨(-144), (-64131), none⟩ (.node .empty ⟨(-143), (-64054), none⟩ .empty)) ⟨(-142), (-63976), none⟩ (.node (.node .empty ⟨(-141), (-63896), none⟩ .empty) ⟨(-140), (-63814), none⟩ (.node .empty ⟨(-139), (-63730), none⟩ .empty)))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-147), (-64353), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-147), (-64353), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-137), (-63557), none⟩ .empty) ⟨(-136), (-63468), none⟩ .empty) ⟨(-135), (-63377), none⟩ (.node .empty ⟨(-134), (-63284), none⟩ .empty)) ⟨(-133), (-63189), none⟩ (.node (.node .empty ⟨(-132), (-63091), none⟩ .empty) ⟨(-131), (-62991), none⟩ (.node .empty ⟨(-130), (-62890), none⟩ .empty)))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-128), (-62679), none⟩ .empty) ⟨(-127), (-62569), none⟩ .empty) ⟨(-126), (-62457), none⟩ (.node .empty ⟨(-125), (-62343), none⟩ .empty)) ⟨(-124), (-62226), none⟩ (.node (.node .empty ⟨(-123), (-62106), none⟩ .empty) ⟨(-122), (-61983), none⟩ (.node .empty ⟨(-121), (-61857), none⟩ .empty)))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-129), (-62785), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-129), (-62785), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-138), (-63645), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-138), (-63645), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-156), (-64943), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-156), (-64943), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-119), (-61595), none⟩ .empty) ⟨(-118), (-61460), none⟩ .empty) ⟨(-117), (-61321), none⟩ (.node .empty ⟨(-116), (-61178), none⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-114), (-60881), none⟩ .empty) ⟨(-113), (-60727), none⟩ .empty) ⟨(-112), (-60569), none⟩ (.node .empty ⟨(-111), (-60407), none⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-115), (-61032), none⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-115), (-61032), none⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-109), (-60068), none⟩ .empty) ⟨(-108), (-59892), none⟩ .empty) ⟨(-107), (-59711), none⟩ (.node .empty ⟨(-106), (-59525), none⟩ .empty)) ⟨(-105), (-59334), none⟩ (.node (.node .empty ⟨(-104), (-59138), none⟩ .empty) ⟨(-103), (-58935), none⟩ (.node .empty ⟨(-102), (-58727), none⟩ .empty)))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-110), (-60240), none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-110), (-60240), none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-100), (-58292), none⟩ .empty) ⟨(-99), (-58065), none⟩ .empty) ⟨(-98), (-57831), none⟩ (.node .empty ⟨(-97), (-57589), none⟩ .empty)) ⟨(-96), (-57341), none⟩ (.node (.node .empty ⟨(-95), (-57084), none⟩ .empty) ⟨(-94), (-56820), none⟩ (.node .empty ⟨(-93), (-56547), none⟩ .empty)))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-45), (-52981), (some ⟨564, (-27772), (-764), (-19245)⟩)⟩ .empty) ⟨(-42), (-48484), (some ⟨1807, (-29158), (-2756), (-16737)⟩)⟩ .empty) ⟨(-40), (-44581), (some ⟨2138, (-34509), (-3261), (-12290)⟩)⟩ (.node .empty ⟨(-38), (-39719), (some ⟨3077, (-36919), (-5034), (-9085)⟩)⟩ .empty)) ⟨(-36), (-33583), (some ⟨4912, (-39293), (-8174), (-6168)⟩)⟩ (.node (.node .empty ⟨(-34), (-25773), (some ⟨6234, (-37407), (-12063), (-4175)⟩)⟩ .empty) ⟨(-32), (-15720), (some ⟨7400, (-38077), (-16213), 0⟩)⟩ (.node .empty ⟨(-31), (-9614), (some ⟨7611, (-33826), (-19388), 0⟩)⟩ .empty)))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨(-48), (-56266), (some ⟨452, (-22231), (-611), (-23580)⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-48), (-56266), (some ⟨452, (-22231), (-611), (-23580)⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-101), (-58513), none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-101), (-58513), none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node (.node .empty ⟨(-29), 5278, (some ⟨7393, (-24191), (-26798), 0⟩)⟩ .empty) ⟨(-28), 14331, (some ⟨6576, (-18340), (-30935), 0⟩)⟩ .empty) ⟨(-27), 24640, (some ⟨4446, (-11139), (-35026), 0⟩)⟩ (.node .empty ⟨(-26), 36414, (some ⟨1468, (-3117), (-39424), 0⟩)⟩ .empty)) ⟨(-25), 50771, (some ⟨0, 0, (-44237), 3267⟩)⟩ (.node (.node .empty ⟨(-24), 68060, (some ⟨0, 0, (-50000), 9030⟩)⟩ .empty) ⟨(-23), 88493, (some ⟨0, 0, (-56809), 15839⟩)⟩ (.node .empty ⟨(-22), 113791, none⟩ .empty)))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-20), 142116, none⟩ .empty) ⟨(-19), 158470, none⟩ .empty) ⟨(-18), 176505, none⟩ (.node .empty ⟨(-17), 196402, none⟩ .empty)) ⟨(-16), 218351, none⟩ (.node (.node .empty ⟨(-15), 242547, none⟩ .empty) ⟨(-14), 269175, none⟩ (.node .empty ⟨(-13), 298403, none⟩ .empty)))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨(-21), 127275, none⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-21), 127275, none⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-11), 365068, none⟩ .empty) ⟨(-10), 402483, none⟩ .empty) ⟨(-9), 419956, (some ⟨(-505263), 0, 53895, 12925⟩)⟩ (.node .empty ⟨(-8), 442053, (some ⟨(-512253), (-128063), 78972, 48674⟩)⟩ .empty)) ⟨(-7), 460870, (some ⟨(-504217), (-209413), 87425, 70853⟩)⟩ (.node (.node .empty ⟨(-6), 477918, (some ⟨(-519231), (-220673), 90865, 75857⟩)⟩ .empty) ⟨(-5), 496227, (some ⟨(-497475), (-243271), 82153, 73983⟩)⟩ (.node .empty ⟨(-4), 514800, (some ⟨(-501695), (-282034), 86329, 88749⟩)⟩ .empty)))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-2), 554619, (some ⟨(-456546), (-333010), 71866, 95350⟩)⟩ .empty) ⟨(-1), 576449, (some ⟨(-426126), (-346988), 61612, 93692⟩)⟩ .empty) ⟨0, 599862, (some ⟨(-396097), (-358857), 52052, 92371⟩)⟩ (.node .empty ⟨1, 624604, (some ⟨(-354908), (-355393), 39551, 83911⟩)⟩ .empty)) ⟨2, 649621, (some ⟨(-284205), (-318584), 21220, 61584⟩)⟩ (.node (.node .empty ⟨3, 673254, (some ⟨(-218816), (-278912), 7643, 42637⟩)⟩ .empty) ⟨4, 693807, (some ⟨(-166128), (-227617), 0, 21532⟩)⟩ (.node .empty ⟨5, 711912, (some ⟨(-111093), (-165388), (-4901), 0⟩)⟩ .empty)))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨(-3), 534137, (some ⟨(-472239), (-303818), 76077, 87945⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨(-3), 534137, (some ⟨(-472239), (-303818), 76077, 87945⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-12), 330351, none⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-12), 330351, none⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-30), (-2661), (some ⟨8102, (-29755), (-23178), 0⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-30), (-2661), (some ⟨8102, (-29755), (-23178), 0⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-120), (-61728), none⟩ g1r
private theorem g1_point : checker1 ⟨(-120), (-61728), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-144), (-128339), none⟩ .empty) ⟨(-143), (-128187), none⟩ (.node .empty ⟨(-142), (-128032), none⟩ .empty)) ⟨(-141), (-127874), none⟩ (.node (.node .empty ⟨(-140), (-127713), none⟩ .empty) ⟨(-139), (-127548), none⟩ (.node .empty ⟨(-138), (-127379), none⟩ .empty)))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-136), (-127032), none⟩ .empty) ⟨(-135), (-126852), none⟩ (.node .empty ⟨(-134), (-126669), none⟩ .empty)) ⟨(-133), (-126481), none⟩ (.node (.node .empty ⟨(-132), (-126289), none⟩ .empty) ⟨(-131), (-126093), none⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-137), (-127207), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-137), (-127207), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-129), (-125688), none⟩ .empty) ⟨(-128), (-125478), none⟩ (.node .empty ⟨(-127), (-125263), none⟩ .empty)) ⟨(-126), (-125044), none⟩ (.node (.node .empty ⟨(-125), (-124819), none⟩ .empty) ⟨(-124), (-124589), none⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-122), (-124112), none⟩ .empty) ⟨(-121), (-123864), none⟩ (.node .empty ⟨(-120), (-123611), none⟩ .empty)) ⟨(-119), (-123352), none⟩ (.node (.node .empty ⟨(-118), (-123086), none⟩ .empty) ⟨(-117), (-122813), none⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-123), (-124353), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-123), (-124353), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-130), (-125893), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-130), (-125893), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-115), (-122247), none⟩ .empty) ⟨(-114), (-121953), none⟩ (.node .empty ⟨(-113), (-121652), none⟩ .empty)) ⟨(-112), (-121342), none⟩ (.node (.node .empty ⟨(-111), (-121025), none⟩ .empty) ⟨(-110), (-120699), none⟩ (.node .empty ⟨(-109), (-120364), none⟩ .empty)))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-107), (-119667), none⟩ .empty) ⟨(-106), (-119304), none⟩ (.node .empty ⟨(-105), (-118932), none⟩ .empty)) ⟨(-104), (-118548), none⟩ (.node (.node .empty ⟨(-103), (-118154), none⟩ .empty) ⟨(-102), (-117749), none⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-108), (-120020), none⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-108), (-120020), none⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-100), (-116902), none⟩ .empty) ⟨(-99), (-116461), none⟩ (.node .empty ⟨(-98), (-116006), none⟩ .empty)) ⟨(-97), (-115538), none⟩ (.node (.node .empty ⟨(-96), (-115055), none⟩ .empty) ⟨(-95), (-114558), none⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-93), (-113517), none⟩ .empty) ⟨(-92), (-112972), none⟩ (.node .empty ⟨(-91), (-112410), none⟩ .empty)) ⟨(-90), (-111830), none⟩ (.node (.node .empty ⟨(-89), (-111231), none⟩ .empty) ⟨(-88), (-110612), none⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-94), (-114045), none⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-94), (-114045), none⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-101), (-117332), none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-101), (-117332), none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-116), (-122534), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-116), (-122534), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-86), (-109313), none⟩ .empty) ⟨(-85), (-108631), none⟩ (.node .empty ⟨(-84), (-107925), none⟩ .empty)) ⟨(-83), (-107195), none⟩ (.node (.node .empty ⟨(-53), (-106498), (some ⟨(-1909), (-6577), (-3958), (-31156)⟩)⟩ .empty) ⟨(-48), (-94821), (some ⟨(-7577), 5051, (-6910), (-34060)⟩)⟩ (.node .empty ⟨(-45), (-84030), (some ⟨(-14881), 11161, (-7745), (-33225)⟩)⟩ .empty)))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-41), (-64806), (some ⟨(-37523), 23613, (-6300), (-34670)⟩)⟩ .empty) ⟨(-39), (-52939), (some ⟨(-48497), 27076, (-6706), (-34264)⟩)⟩ (.node .empty ⟨(-37), (-39045), (some ⟨(-60158), 33727, (-6628), (-34342)⟩)⟩ .empty)) ⟨(-36), (-31334), (some ⟨(-66758), 37624, (-6462), (-34508)⟩)⟩ (.node (.node .empty ⟨(-35), (-23112), (some ⟨(-74023), 41574, (-6254), (-34716)⟩)⟩ .empty) ⟨(-33), (-2548), (some ⟨(-96630), 60961, (-1485), (-39485)⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-43), (-74498), (some ⟨(-27163), 21046, (-5856), (-35114)⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-43), (-74498), (some ⟨(-27163), 21046, (-5856), (-35114)⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-31), 15777, (some ⟨(-118546), 67208, 0, (-40970)⟩)⟩ .empty) ⟨(-30), 25952, (some ⟨(-126938), 70273, 0, (-40970)⟩)⟩ (.node .empty ⟨(-29), 37017, (some ⟨(-138624), 70305, 0, (-40970)⟩)⟩ .empty)) ⟨(-28), 48449, (some ⟨(-148372), 73680, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-27), 61325, (some ⟨(-160652), 73680, 0, (-40970)⟩)⟩ .empty) ⟨(-26), 75224, (some ⟨(-172932), 73680, 0, (-40970)⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-24), 105809, (some ⟨(-197493), 75308, 0, (-40970)⟩)⟩ .empty) ⟨(-23), 123061, (some ⟨(-209773), 73680, 0, (-40970)⟩)⟩ (.node .empty ⟨(-22), 141145, (some ⟨(-224775), 67946, 2918, (-38052)⟩)⟩ .empty)) ⟨(-21), 157655, (some ⟨(-243187), 41023, 12451, (-28519)⟩)⟩ (.node (.node .empty ⟨(-20), 168843, (some ⟨(-261418), 2141, 25306, (-15664)⟩)⟩ .empty) ⟨(-19), 182080, (some ⟨(-271273), (-8867), 28319, (-11912)⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-25), 90147, (some ⟨(-185212), 73680, 0, (-40970)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-25), 90147, (some ⟨(-185212), 73680, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-32), 6364, (some ⟨(-107345), 67208, 0, (-40970)⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-32), 6364, (some ⟨(-107345), 67208, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨(-17), 214450, (some ⟨(-286120), (-17461), 29565, (-9949)⟩)⟩ .empty) ⟨(-16), 231435, (some ⟨(-292515), (-22225), 29860, (-9257)⟩)⟩ (.node .empty ⟨(-15), 248776, (some ⟨(-293591), (-24543), 26849, (-12075)⟩)⟩ .empty)) ⟨(-14), 266916, (some ⟨(-296354), (-28399), 25673, (-12930)⟩)⟩ (.node (.node .empty ⟨(-13), 285758, (some ⟨(-295319), (-30333), 22790, (-15652)⟩)⟩ .empty) ⟨(-12), 305245, (some ⟨(-294046), (-32571), 20538, (-17717)⟩)⟩ (.node .empty ⟨(-11), 325170, (some ⟨(-292477), (-35191), 18784, (-19253)⟩)⟩ .empty)))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨(-9), 365635, (some ⟨(-288009), (-41513), 16202, (-21308)⟩)⟩ .empty) ⟨(-8), 386330, (some ⟨(-292296), (-54948), 20725, (-15666)⟩)⟩ (.node .empty ⟨(-7), 405431, (some ⟨(-293344), (-69879), 24198, (-10948)⟩)⟩ .empty)) ⟨(-6), 423909, (some ⟨(-284288), (-71072), 20575, (-14472)⟩)⟩ (.node (.node .empty ⟨(-5), 440896, (some ⟨(-287291), (-109572), 28693, 0⟩)⟩ .empty) ⟨(-4), 457994, (some ⟨(-274327), (-117231), 25580, (-782)⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨(-10), 345342, (some ⟨(-290474), (-38193), 17367, (-20420)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-10), 345342, (some ⟨(-290474), (-38193), 17367, (-20420)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨(-2), 491028, (some ⟨(-243113), (-134047), 19299, (-54)⟩)⟩ .empty) ⟨(-1), 506850, (some ⟨(-225849), (-136352), 15604, (-1459)⟩)⟩ (.node .empty ⟨0, 522121, (some ⟨(-208584), (-137296), 12134, (-2866)⟩)⟩ .empty)) ⟨1, 536814, (some ⟨(-191181), (-138402), 8869, (-3681)⟩)⟩ (.node (.node .empty ⟨2, 550920, (some ⟨(-175218), (-136463), 6024, (-5399)⟩)⟩ .empty) ⟨3, 564473, (some ⟨(-159711), (-134774), 3450, (-6658)⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨5, 589790, (some ⟨(-133028), (-130166), 0, (-8667)⟩)⟩ .empty) ⟨6, 601017, (some ⟨(-122688), (-133998), 0, (-5495)⟩)⟩ (.node .empty ⟨7, 612174, (some ⟨(-114572), (-134954), 0, (-4426)⟩)⟩ .empty)) ⟨8, 623740, (some ⟨(-105822), (-135356), (-612), (-4104)⟩)⟩ (.node (.node .empty ⟨9, 637149, (some ⟨(-91688), (-128268), (-3482), (-8156)⟩)⟩ .empty) ⟨10, 649984, (some ⟨(-75408), (-120530), (-6719), (-11966)⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨4, 577520, (some ⟨(-144638), (-133416), 1091, (-7460)⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨4, 577520, (some ⟨(-144638), (-133416), 1091, (-7460)⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨(-3), 474724, (some ⟨(-259701), (-126803), 22683, (-175)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨(-3), 474724, (some ⟨(-259701), (-126803), 22683, (-175)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-18), 197961, (some ⟨(-279044), (-13067), 29073, (-10808)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-18), 197961, (some ⟨(-279044), (-13067), 29073, (-10808)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-87), (-109973), none⟩ g2r
private theorem g2_point : checker2 ⟨(-87), (-109973), none⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 7 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-96), (-173126), none⟩ .empty) ⟨(-95), (-172402), none⟩ .empty) ⟨(-94), (-171657), none⟩ (.node (.node .empty ⟨(-93), (-170889), none⟩ .empty) ⟨(-92), (-170098), none⟩ .empty))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-90), (-168440), none⟩ .empty) ⟨(-89), (-167572), none⟩ .empty) ⟨(-88), (-166676), none⟩ (.node (.node .empty ⟨(-87), (-165752), none⟩ .empty) ⟨(-86), (-164797), none⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-91), (-169282), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-91), (-169282), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-84), (-162793), none⟩ .empty) ⟨(-83), (-161740), none⟩ .empty) ⟨(-82), (-160651), none⟩ (.node (.node .empty ⟨(-81), (-159526), none⟩ .empty) ⟨(-80), (-158361), none⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-78), (-155908), none⟩ .empty) ⟨(-77), (-154615), none⟩ .empty) ⟨(-76), (-153276), none⟩ (.node (.node .empty ⟨(-75), (-151889), none⟩ .empty) ⟨(-74), (-150450), none⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-79), (-157156), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-79), (-157156), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-85), (-163811), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-85), (-163811), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-72), (-147408), none⟩ .empty) ⟨(-71), (-145800), none⟩ .empty) ⟨(-70), (-144130), none⟩ (.node (.node .empty ⟨(-69), (-142395), none⟩ .empty) ⟨(-68), (-140592), none⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-66), (-136766), none⟩ .empty) ⟨(-65), (-134736), none⟩ .empty) ⟨(-64), (-132621), none⟩ (.node (.node .empty ⟨(-63), (-130419), none⟩ .empty) ⟨(-62), (-128123), none⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-67), (-138717), none⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-67), (-138717), none⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-60), (-123232), none⟩ .empty) ⟨(-59), (-120626), none⟩ .empty) ⟨(-58), (-117903), none⟩ (.node (.node .empty ⟨(-57), (-115059), none⟩ .empty) ⟨(-56), (-112086), none⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-54), (-105721), none⟩ .empty) ⟨(-53), (-102313), none⟩ .empty) ⟨(-52), (-98742), none⟩ (.node .empty ⟨(-51), (-95000), none⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-55), (-108975), none⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-55), (-108975), none⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-61), (-125730), none⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-61), (-125730), none⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-73), (-148957), none⟩ g3lr
private theorem g3l_point : checker3 ⟨(-73), (-148957), none⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-49), (-86956), none⟩ .empty) ⟨(-41), (-84851), (some ⟨(-79619), 33503, 0, (-40970)⟩)⟩ .empty) ⟨(-38), (-63333), (some ⟨(-95623), 34887, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-35), (-37246), (some ⟨(-113067), 34887, 0, (-40970)⟩)⟩ .empty) ⟨(-33), (-17432), (some ⟨(-124696), 34887, 0, (-40970)⟩)⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-29), 26843, (some ⟨(-150548), 27211, 3534, (-37436)⟩)⟩ .empty) ⟨(-28), 39296, (some ⟨(-156068), 26719, 3519, (-37451)⟩)⟩ .empty) ⟨(-27), 52417, (some ⟨(-161842), 25999, 3745, (-37225)⟩)⟩ (.node (.node .empty ⟨(-26), 66048, (some ⟨(-167757), 25049, 4119, (-36851)⟩)⟩ .empty) ⟨(-25), 79579, (some ⟨(-172999), 24338, 4065, (-36905)⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-31), 2426, (some ⟨(-138417), 28436, 2848, (-38122)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-31), 2426, (some ⟨(-138417), 28436, 2848, (-38122)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-23), 108137, (some ⟨(-183891), 22115, 4447, (-36523)⟩)⟩ .empty) ⟨(-22), 123155, (some ⟨(-190589), 19334, 5781, (-35189)⟩)⟩ .empty) ⟨(-21), 137682, (some ⟨(-197038), 15822, 7230, (-33740)⟩)⟩ (.node (.node .empty ⟨(-20), 151042, (some ⟨(-204640), 9382, 10082, (-30888)⟩)⟩ .empty) ⟨(-19), 165646, (some ⟨(-207950), 6985, 9600, (-31370)⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-17), 191594, (some ⟨(-216697), (-7458), 12529, (-27819)⟩)⟩ .empty) ⟨(-16), 207381, (some ⟨(-217167), (-9627), 11420, (-28747)⟩)⟩ .empty) ⟨(-15), 222737, (some ⟨(-217765), (-13189), 10948, (-28922)⟩)⟩ (.node (.node .empty ⟨(-14), 238290, (some ⟨(-217730), (-16640), 10483, (-29100)⟩)⟩ .empty) ⟨(-13), 253932, (some ⟨(-217111), (-20065), 10052, (-29245)⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-18), 178676, (some ⟨(-213399), (-171), 11501, (-29454)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-18), 178676, (some ⟨(-213399), (-171), 11501, (-29454)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-24), 93570, (some ⟨(-178256), 23490, 4073, (-36897)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-24), 93570, (some ⟨(-178256), 23490, 4073, (-36897)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨(-11), 286130, (some ⟨(-213740), (-23983), 8683, (-30288)⟩)⟩ .empty) ⟨(-10), 301652, (some ⟨(-211543), (-27124), 8343, (-30366)⟩)⟩ .empty) ⟨(-9), 310304, (some ⟨(-210940), (-29886), 9292, (-29187)⟩)⟩ (.node (.node .empty ⟨(-8), 324909, (some ⟨(-216136), (-34803), 14246, (-23823)⟩)⟩ .empty) ⟨(-7), 339193, (some ⟨(-213649), (-35943), 13152, (-24822)⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨(-5), 368852, (some ⟨(-206729), (-39143), 10634, (-27074)⟩)⟩ .empty) ⟨(-4), 383624, (some ⟨(-202926), (-41215), 9827, (-27708)⟩)⟩ .empty) ⟨(-3), 398213, (some ⟨(-199070), (-44323), 9408, (-27868)⟩)⟩ (.node (.node .empty ⟨(-2), 412180, (some ⟨(-195014), (-48754), 9383, (-27524)⟩)⟩ .empty) ⟨(-1), 425875, (some ⟨(-189956), (-54467), 9265, (-26584)⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨(-6), 353971, (some ⟨(-209894), (-37046), 11478, (-26404)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨(-6), 353971, (some ⟨(-209894), (-37046), 11478, (-26404)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨1, 451546, (some ⟨(-176089), (-68689), 9124, (-24066)⟩)⟩ .empty) ⟨2, 463824, (some ⟨(-166893), (-71922), 7991, (-23981)⟩)⟩ .empty) ⟨3, 475497, (some ⟨(-156737), (-76314), 6856, (-23309)⟩)⟩ (.node (.node .empty ⟨4, 486614, (some ⟨(-145810), (-80132), 5530, (-22640)⟩)⟩ .empty) ⟨5, 497202, (some ⟨(-134836), (-82144), 4085, (-22421)⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨8, 526356, (some ⟨(-104638), (-85472), 699, (-20957)⟩)⟩ .empty) ⟨10, 543626, (some ⟨(-89663), (-86511), 0, (-19303)⟩)⟩ .empty) ⟨12, 560919, (some ⟨(-76244), (-84507), (-714), (-19533)⟩)⟩ (.node .empty ⟨14, 577232, (some ⟨(-58524), (-78353), (-3832), (-22859)⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨6, 507736, (some ⟨(-126915), (-84469), 4259, (-20653)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨6, 507736, (some ⟨(-126915), (-84469), 4259, (-20653)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨0, 439088, (some ⟨(-184304), (-64224), 9830, (-24275)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨0, 439088, (some ⟨(-184304), (-64224), 9830, (-24275)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-12), 270579, (some ⟨(-215367), (-20599), 8998, (-30255)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-12), 270579, (some ⟨(-215367), (-20599), 8998, (-30255)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-50), (-91075), none⟩ g3r
private theorem g3_point : checker3 ⟨(-50), (-91075), none⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 7 c d
def g4ll : Staircase := (.node (.node (.node (.node .empty ⟨(-48), (-118596), none⟩ .empty) ⟨(-47), (-113138), none⟩ .empty) ⟨(-46), (-107422), none⟩ (.node .empty ⟨(-45), (-101433), none⟩ .empty)) ⟨(-44), (-95156), none⟩ (.node (.node .empty ⟨(-43), (-88575), none⟩ .empty) ⟨(-42), (-81672), none⟩ (.node .empty ⟨(-41), (-74431), none⟩ .empty)))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node (.node .empty ⟨(-39), (-58853), none⟩ .empty) ⟨(-38), (-50477), none⟩ .empty) ⟨(-37), (-41680), none⟩ (.node .empty ⟨(-36), (-32442), none⟩ .empty)) ⟨(-35), (-22738), none⟩ (.node (.node .empty ⟨(-34), (-12545), none⟩ .empty) ⟨(-33), (-1839), none⟩ (.node .empty ⟨(-32), 9404, none⟩ .empty)))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-40), (-66831), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-40), (-66831), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node (.node .empty ⟨(-30), 33600, none⟩ .empty) ⟨(-27), 46083, (some ⟨(-153427), 17053, 3635, (-37335)⟩)⟩ .empty) ⟨(-23), 85346, (some ⟨(-167431), 10817, 4336, (-36634)⟩)⟩ (.node .empty ⟨(-20), 118659, (some ⟨(-176927), (-532), 7284, (-33641)⟩)⟩ .empty)) ⟨(-17), 156810, (some ⟨(-181557), (-3852), 6897, (-33752)⟩)⟩ (.node (.node .empty ⟨(-15), 183494, (some ⟨(-182666), (-5620), 6019, (-34482)⟩)⟩ .empty) ⟨(-13), 210269, (some ⟨(-182897), (-9844), 5802, (-34347)⟩)⟩ (.node .empty ⟨(-11), 234496, (some ⟨(-182205), (-20734), 7218, (-32024)⟩)⟩ .empty)))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node (.node .empty ⟨(-7), 282710, (some ⟨(-175534), (-31107), 7975, (-30402)⟩)⟩ .empty) ⟨(-5), 307051, (some ⟨(-170174), (-32894), 7534, (-30694)⟩)⟩ .empty) ⟨(-3), 331013, (some ⟨(-161968), (-32783), 5527, (-32711)⟩)⟩ (.node .empty ⟨(-1), 355072, (some ⟨(-153596), (-32912), 4160, (-34067)⟩)⟩ .empty)) ⟨1, 379879, (some ⟨(-145164), (-33884), 3342, (-34804)⟩)⟩ (.node (.node .empty ⟨3, 402743, (some ⟨(-136259), (-35648), 2839, (-35028)⟩)⟩ .empty) ⟨6, 428757, (some ⟨(-121373), (-41376), 2644, (-33958)⟩)⟩ (.node .empty ⟨10, 462320, (some ⟨(-94881), (-51806), 1350, (-31497)⟩)⟩ .empty)))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨(-9), 257604, (some ⟨(-178747), (-24829), 6903, (-31997)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-9), 257604, (some ⟨(-178747), (-24829), 6903, (-31997)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-31), 21209, none⟩ g4r
private theorem g4_point : checker4 ⟨(-31), 21209, none⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box034
