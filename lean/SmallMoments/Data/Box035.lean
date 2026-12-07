module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box035
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-5000),0,17000,20000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1llll : Staircase := (.node (.node (.node (.node .empty ⟨(-192), (-66536), none⟩ .empty) ⟨(-191), (-66503), none⟩ .empty) ⟨(-190), (-66470), none⟩ (.node .empty ⟨(-189), (-66436), none⟩ .empty)) ⟨(-188), (-66402), none⟩ (.node (.node .empty ⟨(-187), (-66368), none⟩ .empty) ⟨(-186), (-66332), none⟩ (.node .empty ⟨(-185), (-66297), none⟩ .empty)))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node (.node .empty ⟨(-183), (-66223), none⟩ .empty) ⟨(-182), (-66186), none⟩ .empty) ⟨(-181), (-66148), none⟩ (.node .empty ⟨(-180), (-66109), none⟩ .empty)) ⟨(-179), (-66069), none⟩ (.node (.node .empty ⟨(-178), (-66029), none⟩ .empty) ⟨(-177), (-65988), none⟩ (.node .empty ⟨(-176), (-65947), none⟩ .empty)))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-184), (-66260), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-184), (-66260), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-174), (-65862), none⟩ .empty) ⟨(-173), (-65818), none⟩ .empty) ⟨(-172), (-65773), none⟩ (.node .empty ⟨(-171), (-65728), none⟩ .empty)) ⟨(-170), (-65682), none⟩ (.node (.node .empty ⟨(-169), (-65635), none⟩ .empty) ⟨(-168), (-65588), none⟩ (.node .empty ⟨(-167), (-65539), none⟩ .empty)))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-165), (-65439), none⟩ .empty) ⟨(-164), (-65388), none⟩ .empty) ⟨(-163), (-65336), none⟩ (.node .empty ⟨(-162), (-65283), none⟩ .empty)) ⟨(-161), (-65229), none⟩ (.node (.node .empty ⟨(-160), (-65174), none⟩ .empty) ⟨(-159), (-65118), none⟩ (.node .empty ⟨(-158), (-65060), none⟩ .empty)))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-166), (-65490), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-166), (-65490), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-175), (-65904), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-175), (-65904), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-156), (-64943), none⟩ .empty) ⟨(-155), (-64882), none⟩ .empty) ⟨(-154), (-64820), none⟩ (.node .empty ⟨(-153), (-64757), none⟩ .empty)) ⟨(-152), (-64693), none⟩ (.node (.node .empty ⟨(-151), (-64628), none⟩ .empty) ⟨(-150), (-64561), none⟩ (.node .empty ⟨(-149), (-64493), none⟩ .empty)))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-147), (-64353), none⟩ .empty) ⟨(-146), (-64280), none⟩ .empty) ⟨(-145), (-64207), none⟩ (.node .empty ⟨(-144), (-64131), none⟩ .empty)) ⟨(-143), (-64054), none⟩ (.node (.node .empty ⟨(-142), (-63976), none⟩ .empty) ⟨(-141), (-63896), none⟩ (.node .empty ⟨(-140), (-63814), none⟩ .empty)))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-148), (-64424), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-148), (-64424), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-138), (-63645), none⟩ .empty) ⟨(-137), (-63557), none⟩ .empty) ⟨(-136), (-63468), none⟩ (.node .empty ⟨(-135), (-63377), none⟩ .empty)) ⟨(-134), (-63284), none⟩ (.node (.node .empty ⟨(-133), (-63189), none⟩ .empty) ⟨(-132), (-63091), none⟩ (.node .empty ⟨(-131), (-62991), none⟩ .empty)))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-129), (-62785), none⟩ .empty) ⟨(-128), (-62679), none⟩ (.node .empty ⟨(-127), (-62569), none⟩ .empty)) ⟨(-126), (-62457), none⟩ (.node (.node .empty ⟨(-125), (-62343), none⟩ .empty) ⟨(-124), (-62226), none⟩ (.node .empty ⟨(-123), (-62106), none⟩ .empty)))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-130), (-62890), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-130), (-62890), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-139), (-63730), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-139), (-63730), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-157), (-65002), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-157), (-65002), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node (.node .empty ⟨(-121), (-61857), none⟩ .empty) ⟨(-120), (-61728), none⟩ .empty) ⟨(-119), (-61595), none⟩ (.node .empty ⟨(-118), (-61460), none⟩ .empty)) ⟨(-117), (-61321), none⟩ (.node (.node .empty ⟨(-116), (-61178), none⟩ .empty) ⟨(-115), (-61032), none⟩ (.node .empty ⟨(-114), (-60881), none⟩ .empty)))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-112), (-60569), none⟩ .empty) ⟨(-111), (-60407), none⟩ .empty) ⟨(-110), (-60240), none⟩ (.node .empty ⟨(-109), (-60068), none⟩ .empty)) ⟨(-108), (-59892), none⟩ (.node (.node .empty ⟨(-107), (-59711), none⟩ .empty) ⟨(-106), (-59525), none⟩ (.node .empty ⟨(-105), (-59334), none⟩ .empty)))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-113), (-60727), none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-113), (-60727), none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-103), (-58935), none⟩ .empty) ⟨(-102), (-58727), none⟩ .empty) ⟨(-101), (-58513), none⟩ (.node .empty ⟨(-100), (-58292), none⟩ .empty)) ⟨(-99), (-58065), none⟩ (.node (.node .empty ⟨(-53), (-57881), (some ⟨3375, (-13500), (-4572), (-29510)⟩)⟩ .empty) ⟨(-46), (-56092), (some ⟨3745, (-13803), (-5514), (-28486)⟩)⟩ (.node .empty ⟨(-42), (-51422), (some ⟨4840, (-16595), (-7705), (-24967)⟩)⟩ .empty)))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-38), (-44294), (some ⟨6281, (-20067), (-11047), (-19994)⟩)⟩ .empty) ⟨(-36), (-39405), (some ⟨6982, (-20945), (-13489), (-17222)⟩)⟩ .empty) ⟨(-34), (-33168), (some ⟨7874, (-20997), (-16798), (-14374)⟩)⟩ (.node .empty ⟨(-33), (-29444), (some ⟨8678, (-23141), (-18513), (-11658)⟩)⟩ .empty)) ⟨(-32), (-25227), (some ⟨8609, (-21777), (-20655), (-10253)⟩)⟩ (.node (.node .empty ⟨(-31), (-20405), (some ⟨9542, (-24139), (-22895), (-6923)⟩)⟩ .empty) ⟨(-30), (-14914), (some ⟨9379, (-21412), (-25817), (-5735)⟩)⟩ (.node .empty ⟨(-29), (-8653), (some ⟨8981, (-19595), (-28800), (-3635)⟩)⟩ .empty)))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨(-40), (-48235), (some ⟨5684, (-19487), (-9047), (-22179)⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-40), (-48235), (some ⟨5684, (-19487), (-9047), (-22179)⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-104), (-59138), none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-104), (-59138), none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node (.node .empty ⟨(-27), 6887, (some ⟨6815, (-12446), (-36025), 0⟩)⟩ .empty) ⟨(-26), 16622, (some ⟨2228, (-3435), (-39724), 0⟩)⟩ .empty) ⟨(-25), 28653, (some ⟨0, 0, (-44237), 3267⟩)⟩ (.node .empty ⟨(-24), 43060, (some ⟨0, 0, (-50000), 9030⟩)⟩ .empty)) ⟨(-23), 60089, (some ⟨0, 0, (-56809), 15839⟩)⟩ (.node (.node .empty ⟨(-22), 80345, (some ⟨0, 0, (-64914), 23944⟩)⟩ .empty) ⟨(-21), 104650, (some ⟨0, 0, (-74636), 33666⟩)⟩ (.node .empty ⟨(-20), 131851, (some ⟨(-96939), 83091, (-40970), 0⟩)⟩ .empty)))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-18), 176505, none⟩ .empty) ⟨(-17), 196402, none⟩ .empty) ⟨(-16), 218351, none⟩ (.node .empty ⟨(-15), 242547, none⟩ .empty)) ⟨(-14), 269175, none⟩ (.node (.node .empty ⟨(-13), 298403, none⟩ .empty) ⟨(-12), 330351, none⟩ (.node .empty ⟨(-11), 365068, none⟩ .empty)))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨(-19), 158470, none⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-19), 158470, none⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-9), 442351, none⟩ .empty) ⟨(-8), 469472, (some ⟨(-495793), 0, 40970, 0⟩)⟩ .empty) ⟨(-7), 494451, (some ⟨(-462938), (-115734), 52707, 21382⟩)⟩ (.node .empty ⟨(-6), 513463, (some ⟨(-441817), (-187772), 57858, 38979⟩)⟩ .empty)) ⟨(-5), 530930, (some ⟨(-437301), (-201423), 56242, 40715⟩)⟩ (.node (.node .empty ⟨(-4), 548090, (some ⟨(-418552), (-238151), 54181, 50336⟩)⟩ .empty) ⟨(-3), 565022, (some ⟨(-388109), (-260285), 47029, 53400⟩)⟩ (.node .empty ⟨(-2), 582154, (some ⟨(-357407), (-277629), 39480, 55951⟩)⟩ .empty)))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨0, 618060, (some ⟨(-300000), (-300000), 25000, 59030⟩)⟩ .empty) ⟨1, 637124, (some ⟨(-257853), (-288196), 15070, 50945⟩)⟩ (.node .empty ⟨2, 656173, (some ⟨(-218621), (-277516), 6721, 44984⟩)⟩ .empty)) ⟨3, 674545, (some ⟨(-177940), (-248327), 0, 32002⟩)⟩ (.node (.node .empty ⟨4, 693487, (some ⟨(-148437), (-212945), (-2611), 17018⟩)⟩ .empty) ⟨5, 708555, (some ⟨(-89368), (-158111), (-8609), 0⟩)⟩ (.node .empty ⟨6, 721190, (some ⟨(-66195), (-152434), (-12060), 0⟩)⟩ .empty)))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨(-1), 599761, (some ⟨(-329904), (-288213), 32463, 56749⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨(-1), 599761, (some ⟨(-329904), (-288213), 32463, 56749⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-10), 402483, none⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-10), 402483, none⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-28), (-1420), (some ⟨8067, (-16815), (-32127), (-1596)⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-28), (-1420), (some ⟨8067, (-16815), (-32127), (-1596)⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-122), (-61983), none⟩ g1r
private theorem g1_point : checker1 ⟨(-122), (-61983), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-144), (-128339), none⟩ .empty) ⟨(-143), (-128187), none⟩ (.node .empty ⟨(-142), (-128032), none⟩ .empty)) ⟨(-141), (-127874), none⟩ (.node (.node .empty ⟨(-140), (-127713), none⟩ .empty) ⟨(-139), (-127548), none⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-137), (-127207), none⟩ .empty) ⟨(-136), (-127032), none⟩ (.node .empty ⟨(-135), (-126852), none⟩ .empty)) ⟨(-134), (-126669), none⟩ (.node (.node .empty ⟨(-133), (-126481), none⟩ .empty) ⟨(-132), (-126289), none⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-138), (-127379), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-138), (-127379), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-130), (-125893), none⟩ .empty) ⟨(-129), (-125688), none⟩ (.node .empty ⟨(-128), (-125478), none⟩ .empty)) ⟨(-127), (-125263), none⟩ (.node (.node .empty ⟨(-126), (-125044), none⟩ .empty) ⟨(-125), (-124819), none⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-123), (-124353), none⟩ .empty) ⟨(-122), (-124112), none⟩ .empty) ⟨(-121), (-123864), none⟩ (.node (.node .empty ⟨(-120), (-123611), none⟩ .empty) ⟨(-119), (-123352), none⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-124), (-124589), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-124), (-124589), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-131), (-126093), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-131), (-126093), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-117), (-122813), none⟩ .empty) ⟨(-116), (-122534), none⟩ (.node .empty ⟨(-115), (-122247), none⟩ .empty)) ⟨(-114), (-121953), none⟩ (.node (.node .empty ⟨(-113), (-121652), none⟩ .empty) ⟨(-112), (-121342), none⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-110), (-120699), none⟩ .empty) ⟨(-109), (-120364), none⟩ (.node .empty ⟨(-108), (-120020), none⟩ .empty)) ⟨(-107), (-119667), none⟩ (.node (.node .empty ⟨(-106), (-119304), none⟩ .empty) ⟨(-105), (-118932), none⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-111), (-121025), none⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-111), (-121025), none⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-103), (-118154), none⟩ .empty) ⟨(-102), (-117749), none⟩ (.node .empty ⟨(-101), (-117332), none⟩ .empty)) ⟨(-100), (-116902), none⟩ (.node (.node .empty ⟨(-99), (-116461), none⟩ .empty) ⟨(-98), (-116006), none⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-53), (-110149), (some ⟨(-85), (-1417), (-5912), (-34228)⟩)⟩ .empty) ⟨(-49), (-105727), (some ⟨(-4011), 1719, (-6794), (-34176)⟩)⟩ .empty) ⟨(-46), (-98003), (some ⟨(-8396), 4198, (-8440), (-32530)⟩)⟩ (.node (.node .empty ⟨(-44), (-90958), (some ⟨(-12107), 6053, (-9957), (-31013)⟩)⟩ .empty) ⟨(-42), (-81449), (some ⟨(-17822), 9721, (-11382), (-29588)⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-72), (-115916), (some ⟨3325, (-13301), (-4504), (-29679)⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-72), (-115916), (some ⟨3325, (-13301), (-4504), (-29679)⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-104), (-118548), none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-104), (-118548), none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-118), (-123086), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-118), (-123086), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-40), (-69548), (some ⟨(-23277), 11719, (-14134), (-26836)⟩)⟩ .empty) ⟨(-39), (-62285), (some ⟨(-27571), 13233, (-15442), (-25528)⟩)⟩ (.node .empty ⟨(-38), (-55111), (some ⟨(-47926), 27810, (-8436), (-32534)⟩)⟩ .empty)) ⟨(-37), (-48143), (some ⟨(-53994), 31474, (-8483), (-32487)⟩)⟩ (.node (.node .empty ⟨(-36), (-40343), (some ⟨(-61263), 32902, (-8919), (-32051)⟩)⟩ .empty) ⟨(-35), (-32727), (some ⟨(-68450), 36857, (-8940), (-32030)⟩)⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-33), (-14058), (some ⟨(-84872), 45645, (-8782), (-32188)⟩)⟩ .empty) ⟨(-32), (-3725), (some ⟨(-94244), 50829, (-8487), (-32483)⟩)⟩ (.node .empty ⟨(-31), 7309, (some ⟨(-104529), 56099, (-8106), (-32864)⟩)⟩ .empty)) ⟨(-30), 19035, (some ⟨(-115837), 62183, (-7417), (-33553)⟩)⟩ (.node (.node .empty ⟨(-29), 32046, (some ⟨(-128848), 74998, (-4647), (-36323)⟩)⟩ .empty) ⟨(-28), 44432, (some ⟨(-148421), 86942, 0, (-40970)⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-34), (-23722), (some ⟨(-76296), 41124, (-8895), (-32075)⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-34), (-23722), (some ⟨(-76296), 41124, (-8895), (-32075)⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-26), 70723, (some ⟨(-174618), 91715, 0, (-40970)⟩)⟩ .empty) ⟨(-25), 85910, (some ⟨(-189903), 91715, 0, (-40970)⟩)⟩ (.node .empty ⟨(-24), 102372, (some ⟨(-205189), 91715, 0, (-40970)⟩)⟩ .empty)) ⟨(-23), 120109, (some ⟨(-220475), 91715, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-22), 139235, (some ⟨(-235761), 92270, 0, (-40970)⟩)⟩ .empty) ⟨(-21), 159403, (some ⟨(-251047), 91715, 0, (-40970)⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-19), 202762, (some ⟨(-281916), 29565, 16063, (-24907)⟩)⟩ .empty) ⟨(-18), 220056, (some ⟨(-295007), 2995, 23634, (-17336)⟩)⟩ .empty) ⟨(-17), 237572, (some ⟨(-299748), 0, 22106, (-18864)⟩)⟩ (.node (.node .empty ⟨(-16), 254525, (some ⟨(-304123), (-45401), 30813, (-6373)⟩)⟩ .empty) ⟨(-15), 270079, (some ⟨(-310835), (-52216), 32065, (-4553)⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-20), 180960, (some ⟨(-266333), 91715, 0, (-40970)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-20), 180960, (some ⟨(-266333), 91715, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-27), 57405, (some ⟨(-162912), 86942, 0, (-40970)⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-27), 57405, (some ⟨(-162912), 86942, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨(-13), 302462, (some ⟨(-321739), (-67170), 34185, (-1187)⟩)⟩ .empty) ⟨(-12), 319045, (some ⟨(-318037), (-70596), 31307, (-3780)⟩)⟩ (.node .empty ⟨(-11), 335921, (some ⟨(-320804), (-79522), 32182, (-2161)⟩)⟩ .empty)) ⟨(-10), 353356, (some ⟨(-315143), (-84195), 29572, (-3930)⟩)⟩ (.node (.node .empty ⟨(-9), 372221, (some ⟨(-311262), (-92228), 28491, (-3592)⟩)⟩ .empty) ⟨(-8), 390503, (some ⟨(-302507), (-97572), 25992, (-5018)⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨(-6), 426560, (some ⟨(-281670), (-110346), 21795, (-6285)⟩)⟩ .empty) ⟨(-5), 444493, (some ⟨(-269253), (-118046), 19660, (-5821)⟩)⟩ .empty) ⟨(-4), 461761, (some ⟨(-255111), (-126070), 17337, (-4918)⟩)⟩ (.node (.node .empty ⟨(-3), 476882, (some ⟨(-238705), (-130691), 14502, (-4984)⟩)⟩ .empty) ⟨(-2), 492717, (some ⟨(-221341), (-134331), 11557, (-4989)⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨(-7), 408611, (some ⟨(-292732), (-103571), 23852, (-5954)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-7), 408611, (some ⟨(-292732), (-103571), 23852, (-5954)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨0, 521990, (some ⟨(-185380), (-136885), 5630, (-5454)⟩)⟩ .empty) ⟨1, 535666, (some ⟨(-168443), (-133581), 3134, (-6988)⟩)⟩ (.node .empty ⟨2, 548527, (some ⟨(-152359), (-130616), 869, (-8089)⟩)⟩ .empty)) ⟨3, 562582, (some ⟨(-140160), (-121315), 0, (-11848)⟩)⟩ (.node (.node .empty ⟨4, 576633, (some ⟨(-127654), (-116202), (-1170), (-13664)⟩)⟩ .empty) ⟨5, 588091, (some ⟨(-115251), (-113046), (-2452), (-14559)⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨7, 609457, (some ⟨(-89846), (-111309), (-5683), (-14029)⟩)⟩ .empty) ⟨8, 619537, (some ⟨(-80221), (-108706), (-6439), (-14729)⟩)⟩ .empty) ⟨9, 627279, (some ⟨(-68626), (-109517), (-7945), (-13342)⟩)⟩ (.node (.node .empty ⟨10, 637005, (some ⟨(-60330), (-108479), (-8408), (-13225)⟩)⟩ .empty) ⟨11, 646439, (some ⟨(-50599), (-108881), (-9553), (-12216)⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨6, 598282, (some ⟨(-101215), (-113089), (-4437), (-13821)⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨6, 598282, (some ⟨(-101215), (-113089), (-4437), (-13821)⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨(-1), 507802, (some ⟨(-203629), (-135013), 8633, (-5693)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨(-1), 507802, (some ⟨(-203629), (-135013), 8633, (-5693)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-14), 286076, (some ⟨(-316892), (-59444), 33235, (-2781)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-14), 286076, (some ⟨(-316892), (-59444), 33235, (-2781)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-41), (-75707), (some ⟨(-21000), 11420, (-12353), (-28617)⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-41), (-75707), (some ⟨(-21000), 11420, (-12353), (-28617)⟩)⟩ = true := by decide +kernel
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
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-66), (-136766), none⟩ .empty) ⟨(-65), (-134736), none⟩ .empty) ⟨(-64), (-132621), none⟩ (.node (.node .empty ⟨(-63), (-130419), none⟩ .empty) ⟨(-47), (-128825), (some ⟨(-40470), 23773, (-3857), (-37113)⟩)⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-67), (-138717), none⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-67), (-138717), none⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-42), (-98825), (some ⟨(-67117), 31158, (-4145), (-36825)⟩)⟩ .empty) ⟨(-41), (-91522), (some ⟨(-73016), 31629, (-4491), (-36479)⟩)⟩ .empty) ⟨(-40), (-83665), (some ⟨(-79223), 33539, (-4498), (-36472)⟩)⟩ (.node (.node .empty ⟨(-39), (-75421), (some ⟨(-86768), 36124, (-4039), (-36931)⟩)⟩ .empty) ⟨(-38), (-67338), (some ⟨(-100560), 44640, 0, (-40970)⟩)⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-36), (-49244), (some ⟨(-115114), 45199, 0, (-40970)⟩)⟩ .empty) ⟨(-35), (-39337), (some ⟨(-122648), 45199, 0, (-40970)⟩)⟩ .empty) ⟨(-34), (-28803), (some ⟨(-130181), 45199, 0, (-40970)⟩)⟩ (.node .empty ⟨(-33), (-17640), (some ⟨(-137714), 45199, 0, (-40970)⟩)⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-37), (-58648), (some ⟨(-108000), 44640, 0, (-40970)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-37), (-58648), (some ⟨(-108000), 44640, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-44), (-112029), (some ⟨(-55697), 29027, (-3831), (-37139)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-44), (-112029), (some ⟨(-55697), 29027, (-3831), (-37139)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-73), (-148957), none⟩ g3lr
private theorem g3l_point : checker3 ⟨(-73), (-148957), none⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-31), 6567, (some ⟨(-152780), 45199, 0, (-40970)⟩)⟩ .empty) ⟨(-30), 19612, (some ⟨(-160313), 45199, 0, (-40970)⟩)⟩ .empty) ⟨(-29), 33333, (some ⟨(-168110), 36476, 2352, (-38618)⟩)⟩ (.node (.node .empty ⟨(-28), 46864, (some ⟨(-175399), 21974, 6187, (-34783)⟩)⟩ .empty) ⟨(-27), 59265, (some ⟨(-181267), 14002, 8111, (-32859)⟩)⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-25), 84312, (some ⟨(-188484), 7560, 8276, (-32694)⟩)⟩ .empty) ⟨(-24), 97788, (some ⟨(-191192), 6865, 7615, (-33355)⟩)⟩ .empty) ⟨(-23), 108110, (some ⟨(-197078), 4391, 8712, (-32258)⟩)⟩ (.node (.node .empty ⟨(-22), 121980, (some ⟨(-202868), 1473, 9827, (-31143)⟩)⟩ .empty) ⟨(-21), 136146, (some ⟨(-204991), 238, 9165, (-31805)⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-26), 71306, (some ⟨(-185666), 8205, 9077, (-31893)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-26), 71306, (some ⟨(-185666), 8205, 9077, (-31893)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-19), 165196, (some ⟨(-210574), (-4616), 9069, (-31516)⟩)⟩ .empty) ⟨(-18), 180348, (some ⟨(-211990), (-6894), 8719, (-31676)⟩)⟩ .empty) ⟨(-17), 195706, (some ⟨(-214012), (-10459), 8867, (-31231)⟩)⟩ (.node (.node .empty ⟨(-16), 210964, (some ⟨(-214812), (-13663), 8757, (-31074)⟩)⟩ .empty) ⟨(-15), 226190, (some ⟨(-215449), (-17586), 8828, (-30676)⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-13), 257064, (some ⟨(-213312), (-23588), 8248, (-30756)⟩)⟩ .empty) ⟨(-12), 272432, (some ⟨(-212091), (-28442), 8406, (-30193)⟩)⟩ .empty) ⟨(-11), 288009, (some ⟨(-208660), (-28911), 7536, (-31024)⟩)⟩ (.node .empty ⟨(-10), 303558, (some ⟨(-205743), (-32687), 7423, (-30823)⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-14), 241733, (some ⟨(-214529), (-20317), 8458, (-30818)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-14), 241733, (some ⟨(-214529), (-20317), 8458, (-30818)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-20), 150396, (some ⟨(-208796), (-2706), 9507, (-31237)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-20), 150396, (some ⟨(-208796), (-2706), 9507, (-31237)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨(-8), 333284, (some ⟨(-197778), (-33071), 6052, (-32162)⟩)⟩ .empty) ⟨(-7), 347827, (some ⟨(-193797), (-33457), 5537, (-32644)⟩)⟩ .empty) ⟨(-6), 363135, (some ⟨(-189633), (-34942), 5219, (-32839)⟩)⟩ (.node (.node .empty ⟨(-5), 378007, (some ⟨(-185347), (-35775), 4857, (-33131)⟩)⟩ .empty) ⟨(-4), 391726, (some ⟨(-181112), (-35959), 4467, (-33506)⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨(-2), 418543, (some ⟨(-172464), (-37032), 3867, (-34017)⟩)⟩ .empty) ⟨(-1), 431480, (some ⟨(-168456), (-38412), 3907, (-33862)⟩)⟩ .empty) ⟨0, 444068, (some ⟨(-164053), (-40047), 3935, (-33697)⟩)⟩ (.node (.node .empty ⟨1, 456306, (some ⟨(-159248), (-42413), 3948, (-33270)⟩)⟩ .empty) ⟨2, 467967, (some ⟨(-156172), (-53668), 6028, (-29250)⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨(-3), 405245, (some ⟨(-176841), (-36360), 4139, (-33801)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨(-3), 405245, (some ⟨(-176841), (-36360), 4139, (-33801)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨4, 488638, (some ⟨(-140300), (-66876), 5698, (-26042)⟩)⟩ .empty) ⟨5, 498129, (some ⟨(-130904), (-68752), 4526, (-26033)⟩)⟩ .empty) ⟨6, 507015, (some ⟨(-121106), (-71066), 3344, (-25667)⟩)⟩ (.node (.node .empty ⟨7, 515279, (some ⟨(-110363), (-74569), 1993, (-24600)⟩)⟩ .empty) ⟨8, 523168, (some ⟨(-99413), (-76838), 441, (-23755)⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨11, 547159, (some ⟨(-72252), (-73769), (-2915), (-24254)⟩)⟩ .empty) ⟨13, 561728, (some ⟨(-57901), (-72174), (-3979), (-23755)⟩)⟩ .empty) ⟨15, 575191, (some ⟨(-44321), (-71278), (-5195), (-22971)⟩)⟩ (.node .empty ⟨17, 587653, (some ⟨(-32399), (-70330), (-6192), (-22381)⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨9, 531481, (some ⟨(-91584), (-72650), (-458), (-25577)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨9, 531481, (some ⟨(-91584), (-72650), (-458), (-25577)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨3, 478536, (some ⟨(-149095), (-59463), 6095, (-28070)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨3, 478536, (some ⟨(-149095), (-59463), 6095, (-28070)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-9), 318493, (some ⟨(-201745), (-32816), 6670, (-31565)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-9), 318493, (some ⟨(-201745), (-32816), 6670, (-31565)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-32), (-5851), (some ⟨(-145247), 45199, 0, (-40970)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-32), (-5851), (some ⟨(-145247), 45199, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 7 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-48), (-118596), none⟩ .empty) ⟨(-47), (-113138), none⟩ .empty) ⟨(-46), (-107422), none⟩ (.node (.node .empty ⟨(-45), (-101433), none⟩ .empty) ⟨(-44), (-95156), none⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-42), (-81672), none⟩ .empty) ⟨(-41), (-74431), none⟩ .empty) ⟨(-40), (-66831), none⟩ (.node .empty ⟨(-39), (-58853), none⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-43), (-88575), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-43), (-88575), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-37), (-41680), none⟩ .empty) ⟨(-36), (-32442), none⟩ .empty) ⟨(-35), (-22738), none⟩ (.node .empty ⟨(-34), (-12545), none⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-32), 9404, none⟩ .empty) ⟨(-31), 21209, none⟩ .empty) ⟨(-30), 33600, none⟩ (.node .empty ⟨(-29), 46599, none⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-33), (-1839), none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-33), (-1839), none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-38), (-50477), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-38), (-50477), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-21), 104704, (some ⟨(-175713), 1963, 4713, (-36257)⟩)⟩ .empty) ⟨(-18), 145302, (some ⟨(-178155), (-2526), 4279, (-36480)⟩)⟩ .empty) ⟨(-16), 171744, (some ⟨(-178188), (-7369), 4283, (-36072)⟩)⟩ (.node .empty ⟨(-14), 199317, (some ⟨(-177012), (-9898), 3899, (-36246)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-12), 221933, (some ⟨(-177167), (-14313), 4846, (-34931)⟩)⟩ .empty) ⟨(-11), 234442, (some ⟨(-177502), (-17305), 5622, (-33905)⟩)⟩ .empty) ⟨(-10), 246840, (some ⟨(-176919), (-20042), 6028, (-33271)⟩)⟩ (.node .empty ⟨(-9), 259548, (some ⟨(-174730), (-21589), 5640, (-33530)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-13), 212914, (some ⟨(-176010), (-11400), 3759, (-36261)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-13), 212914, (some ⟨(-176010), (-11400), 3759, (-36261)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-7), 287194, (some ⟨(-169232), (-32843), 6833, (-31400)⟩)⟩ .empty) ⟨(-6), 300109, (some ⟨(-165812), (-34545), 6565, (-31526)⟩)⟩ .empty) ⟨(-5), 311512, (some ⟨(-161790), (-34676), 5830, (-32250)⟩)⟩ (.node .empty ⟨(-4), 322821, (some ⟨(-157671), (-34693), 5144, (-32934)⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨0, 367115, (some ⟨(-140221), (-34979), 3205, (-34850)⟩)⟩ .empty) ⟨3, 398402, (some ⟨(-126522), (-36719), 2636, (-34850)⟩)⟩ .empty) ⟨7, 434331, (some ⟨(-106328), (-41969), 2167, (-33927)⟩)⟩ (.node .empty ⟨14, 482215, (some ⟨(-63244), (-47334), (-382), (-31381)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-2), 345294, (some ⟨(-149092), (-34752), 4012, (-34062)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-2), 345294, (some ⟨(-149092), (-34752), 4012, (-34062)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-8), 272087, (some ⟨(-172457), (-25182), 5851, (-33020)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-8), 272087, (some ⟨(-172457), (-25182), 5851, (-33020)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-25), 58269, (some ⟨(-166130), 11037, 3630, (-37340)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-25), 58269, (some ⟨(-166130), 11037, 3630, (-37340)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box035
