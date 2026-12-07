module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box036
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨0,5000,17000,20000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1llll : Staircase := (.node (.node (.node (.node .empty ⟨(-192), (-66536), none⟩ .empty) ⟨(-191), (-66503), none⟩ .empty) ⟨(-190), (-66470), none⟩ (.node .empty ⟨(-189), (-66436), none⟩ .empty)) ⟨(-188), (-66402), none⟩ (.node (.node .empty ⟨(-187), (-66368), none⟩ .empty) ⟨(-186), (-66332), none⟩ (.node .empty ⟨(-185), (-66297), none⟩ .empty)))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-183), (-66223), none⟩ .empty) ⟨(-182), (-66186), none⟩ (.node .empty ⟨(-181), (-66148), none⟩ .empty)) ⟨(-180), (-66109), none⟩ (.node (.node .empty ⟨(-179), (-66069), none⟩ .empty) ⟨(-178), (-66029), none⟩ (.node .empty ⟨(-177), (-65988), none⟩ .empty)))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-184), (-66260), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-184), (-66260), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-175), (-65904), none⟩ .empty) ⟨(-174), (-65862), none⟩ (.node .empty ⟨(-173), (-65818), none⟩ .empty)) ⟨(-172), (-65773), none⟩ (.node (.node .empty ⟨(-171), (-65728), none⟩ .empty) ⟨(-170), (-65682), none⟩ (.node .empty ⟨(-169), (-65635), none⟩ .empty)))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-167), (-65539), none⟩ .empty) ⟨(-166), (-65490), none⟩ (.node .empty ⟨(-165), (-65439), none⟩ .empty)) ⟨(-164), (-65388), none⟩ (.node (.node .empty ⟨(-163), (-65336), none⟩ .empty) ⟨(-162), (-65283), none⟩ (.node .empty ⟨(-161), (-65229), none⟩ .empty)))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-168), (-65588), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-168), (-65588), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-176), (-65947), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-176), (-65947), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-159), (-65118), none⟩ .empty) ⟨(-158), (-65060), none⟩ .empty) ⟨(-157), (-65002), none⟩ (.node .empty ⟨(-156), (-64943), none⟩ .empty)) ⟨(-155), (-64882), none⟩ (.node (.node .empty ⟨(-154), (-64820), none⟩ .empty) ⟨(-153), (-64757), none⟩ (.node .empty ⟨(-152), (-64693), none⟩ .empty)))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-150), (-64561), none⟩ .empty) ⟨(-149), (-64493), none⟩ (.node .empty ⟨(-148), (-64424), none⟩ .empty)) ⟨(-147), (-64353), none⟩ (.node (.node .empty ⟨(-146), (-64280), none⟩ .empty) ⟨(-145), (-64207), none⟩ (.node .empty ⟨(-144), (-64131), none⟩ .empty)))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-151), (-64628), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-151), (-64628), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node .empty ⟨(-142), (-63976), none⟩ .empty) ⟨(-141), (-63896), none⟩ (.node .empty ⟨(-140), (-63814), none⟩ .empty)) ⟨(-139), (-63730), none⟩ (.node (.node .empty ⟨(-138), (-63645), none⟩ .empty) ⟨(-137), (-63557), none⟩ (.node .empty ⟨(-136), (-63468), none⟩ .empty)))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-134), (-63284), none⟩ .empty) ⟨(-133), (-63189), none⟩ (.node .empty ⟨(-132), (-63091), none⟩ .empty)) ⟨(-131), (-62991), none⟩ (.node (.node .empty ⟨(-130), (-62890), none⟩ .empty) ⟨(-129), (-62785), none⟩ (.node .empty ⟨(-128), (-62679), none⟩ .empty)))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-135), (-63377), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-135), (-63377), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-143), (-64054), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-143), (-64054), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-160), (-65174), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-160), (-65174), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node (.node .empty ⟨(-126), (-62457), none⟩ .empty) ⟨(-125), (-62343), none⟩ .empty) ⟨(-124), (-62226), none⟩ (.node .empty ⟨(-123), (-62106), none⟩ .empty)) ⟨(-122), (-61983), none⟩ (.node (.node .empty ⟨(-121), (-61857), none⟩ .empty) ⟨(-120), (-61728), none⟩ (.node .empty ⟨(-119), (-61595), none⟩ .empty)))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-117), (-61321), none⟩ .empty) ⟨(-116), (-61178), none⟩ (.node .empty ⟨(-115), (-61032), none⟩ .empty)) ⟨(-114), (-60881), none⟩ (.node (.node .empty ⟨(-113), (-60727), none⟩ .empty) ⟨(-112), (-60569), none⟩ (.node .empty ⟨(-54), (-60512), (some ⟨4071, (-9771), (-5617), (-31431)⟩)⟩ .empty)))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-118), (-61460), none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-118), (-61460), none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨(-43), (-56627), (some ⟨5321, (-12151), (-8145), (-27990)⟩)⟩ .empty) ⟨(-41), (-54476), (some ⟨5680, (-12393), (-9605), (-26476)⟩)⟩ (.node .empty ⟨(-40), (-53219), (some ⟨6151, (-13420), (-10400), (-25276)⟩)⟩ .empty)) ⟨(-39), (-51813), (some ⟨6675, (-14563), (-11286), (-23939)⟩)⟩ (.node (.node .empty ⟨(-38), (-50254), (some ⟨7260, (-15841), (-12277), (-22445)⟩)⟩ .empty) ⟨(-36), (-46536), (some ⟨7659, (-15969), (-14717), (-20011)⟩)⟩ (.node .empty ⟨(-35), (-44323), (some ⟨8603, (-17205), (-16238), (-18210)⟩)⟩ .empty)))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨(-32), (-35858), (some ⟨10156, (-19517), (-21695), (-11939)⟩)⟩ .empty) ⟨(-31), (-32211), (some ⟨11253, (-21625), (-24039), (-8802)⟩)⟩ (.node .empty ⟨(-30), (-28037), (some ⟨10783, (-19154), (-26721), (-7333)⟩)⟩ .empty)) ⟨(-29), (-23255), (some ⟨10179, (-17450), (-29596), (-5127)⟩)⟩ (.node (.node .empty ⟨(-28), (-17768), (some ⟨11382, (-19512), (-33092), (-892)⟩)⟩ .empty) ⟨(-27), (-11271), (some ⟨8650, (-13062), (-36620), 0⟩)⟩ (.node .empty ⟨(-26), (-3296), (some ⟨2890, (-3577), (-39922), 0⟩)⟩ .empty)))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨(-33), (-39037), (some ⟨9197, (-17675), (-19647), (-14679)⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-33), (-39037), (some ⟨9197, (-17675), (-19647), (-14679)⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-47), (-59871), (some ⟨3997, (-9126), (-6118), (-31221)⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-47), (-59871), (some ⟨3997, (-9126), (-6118), (-31221)⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨(-24), 18060, (some ⟨0, 0, (-50000), 9030⟩)⟩ .empty) ⟨(-23), 31684, (some ⟨0, 0, (-56809), 15839⟩)⟩ (.node .empty ⟨(-22), 47888, (some ⟨0, 0, (-64914), 23944⟩)⟩ .empty)) ⟨(-21), 67332, (some ⟨0, 0, (-74636), 33666⟩)⟩ (.node (.node .empty ⟨(-20), 90860, (some ⟨0, 0, (-86400), 45430⟩)⟩ .empty) ⟨(-19), 119606, (some ⟨0, 0, (-100773), 59803⟩)⟩ (.node .empty ⟨(-18), 155098, (some ⟨0, 0, (-118519), 77549⟩)⟩ .empty)))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨(-16), 218351, none⟩ .empty) ⟨(-15), 242547, none⟩ (.node .empty ⟨(-14), 269175, none⟩ .empty)) ⟨(-13), 298403, none⟩ (.node (.node .empty ⟨(-12), 330351, none⟩ .empty) ⟨(-11), 365068, none⟩ (.node .empty ⟨(-10), 402483, none⟩ .empty)))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨(-17), 188623, (some ⟨(-177869), 125555, (-40970), 0⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-17), 188623, (some ⟨(-177869), 125555, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node .empty ⟨(-8), 484198, none⟩ .empty) ⟨(-7), 515781, (some ⟨(-451741), (-57375), 36189, 1⟩)⟩ (.node .empty ⟨(-6), 537876, (some ⟨(-429650), (-107413), 39366, 7348⟩)⟩ .empty)) ⟨(-5), 554703, (some ⟨(-386336), (-174571), 40099, 20726⟩)⟩ (.node (.node .empty ⟨(-4), 570291, (some ⟨(-350861), (-209665), 35144, 28649⟩)⟩ .empty) ⟨(-3), 584561, (some ⟨(-326793), (-239375), 31024, 37949⟩)⟩ (.node .empty ⟨(-2), 598382, (some ⟨(-296275), (-255001), 24078, 41954⟩)⟩ .empty)))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨0, 626495, (some ⟨(-236981), (-277607), 9362, 49707⟩)⟩ .empty) ⟨1, 641216, (some ⟨(-205717), (-274957), 2131, 48053⟩)⟩ (.node .empty ⟨2, 656858, (some ⟨(-191242), (-271635), 0, 44735⟩)⟩ .empty)) ⟨3, 674313, (some ⟨(-166898), (-245570), (-2463), 31951⟩)⟩ (.node (.node .empty ⟨4, 690434, (some ⟨(-115571), (-202667), (-9303), 16926⟩)⟩ .empty) ⟨5, 703448, (some ⟨(-72380), (-150789), (-11790), 0⟩)⟩ (.node .empty ⟨6, 714229, (some ⟨(-49937), (-143412), (-15371), 0⟩)⟩ .empty)))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨(-1), 612243, (some ⟨(-263863), (-269859), 16109, 47101⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨(-1), 612243, (some ⟨(-263863), (-269859), 16109, 47101⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-9), 442351, none⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-9), 442351, none⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-25), 6534, (some ⟨0, 0, (-44237), 3267⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-25), 6534, (some ⟨0, 0, (-44237), 3267⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-127), (-62569), none⟩ g1r
private theorem g1_point : checker1 ⟨(-127), (-62569), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-144), (-128339), none⟩ .empty) ⟨(-143), (-128187), none⟩ (.node .empty ⟨(-142), (-128032), none⟩ .empty)) ⟨(-141), (-127874), none⟩ (.node (.node .empty ⟨(-140), (-127713), none⟩ .empty) ⟨(-139), (-127548), none⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-137), (-127207), none⟩ .empty) ⟨(-136), (-127032), none⟩ .empty) ⟨(-135), (-126852), none⟩ (.node (.node .empty ⟨(-134), (-126669), none⟩ .empty) ⟨(-133), (-126481), none⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-138), (-127379), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-138), (-127379), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-131), (-126093), none⟩ .empty) ⟨(-130), (-125893), none⟩ (.node .empty ⟨(-129), (-125688), none⟩ .empty)) ⟨(-128), (-125478), none⟩ (.node (.node .empty ⟨(-127), (-125263), none⟩ .empty) ⟨(-126), (-125044), none⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-124), (-124589), none⟩ .empty) ⟨(-123), (-124353), none⟩ .empty) ⟨(-122), (-124112), none⟩ (.node (.node .empty ⟨(-121), (-123864), none⟩ .empty) ⟨(-120), (-123611), none⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-125), (-124819), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-125), (-124819), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-132), (-126289), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-132), (-126289), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-118), (-123086), none⟩ .empty) ⟨(-117), (-122813), none⟩ (.node .empty ⟨(-116), (-122534), none⟩ .empty)) ⟨(-115), (-122247), none⟩ (.node (.node .empty ⟨(-114), (-121953), none⟩ .empty) ⟨(-113), (-121652), none⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-111), (-121025), none⟩ .empty) ⟨(-110), (-120699), none⟩ .empty) ⟨(-109), (-120364), none⟩ (.node (.node .empty ⟨(-108), (-120020), none⟩ .empty) ⟨(-107), (-119667), none⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-112), (-121342), none⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-112), (-121342), none⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-105), (-118932), none⟩ .empty) ⟨(-57), (-118676), (some ⟨3900, (-9197), (-5591), (-31699)⟩)⟩ .empty) ⟨(-51), (-116387), (some ⟨(-663), (-951), (-6168), (-34245)⟩)⟩ (.node (.node .empty ⟨(-47), (-110860), (some ⟨(-4087), 1443, (-8207), (-32763)⟩)⟩ .empty) ⟨(-45), (-105674), (some ⟨(-6352), 2382, (-9704), (-31266)⟩)⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-42), (-95316), (some ⟨(-10617), 3981, (-12835), (-28135)⟩)⟩ .empty) ⟨(-41), (-90941), (some ⟨(-12902), 5161, (-14017), (-26953)⟩)⟩ .empty) ⟨(-40), (-85736), (some ⟨(-15030), 6039, (-15573), (-25397)⟩)⟩ (.node (.node .empty ⟨(-39), (-80048), (some ⟨(-17779), 7357, (-17236), (-23734)⟩)⟩ .empty) ⟨(-38), (-73618), (some ⟨(-20932), 8925, (-19136), (-21834)⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-43), (-98985), (some ⟨(-8738), 3115, (-11744), (-29226)⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-43), (-98985), (some ⟨(-8738), 3115, (-11744), (-29226)⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-106), (-119304), none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-106), (-119304), none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-119), (-123352), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-119), (-123352), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-36), (-57866), (some ⟨(-25898), 10007, (-25335), (-15635)⟩)⟩ .empty) ⟨(-35), (-47447), (some ⟨(-28741), 10640, (-29463), (-11507)⟩)⟩ (.node .empty ⟨(-34), (-35612), (some ⟨(-33466), 13406, (-33374), (-7596)⟩)⟩ .empty)) ⟨(-33), (-25010), (some ⟨(-65512), 32804, (-20293), (-20677)⟩)⟩ (.node (.node .empty ⟨(-32), (-15145), (some ⟨(-91719), 48401, (-10102), (-30868)⟩)⟩ .empty) ⟨(-31), (-4331), (some ⟨(-102003), 53767, (-9902), (-31068)⟩)⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-29), 22121, (some ⟨(-125591), 66042, (-8952), (-32018)⟩)⟩ .empty) ⟨(-28), 35804, (some ⟨(-139132), 72973, (-8087), (-32883)⟩)⟩ .empty) ⟨(-27), 50337, (some ⟨(-154025), 80507, (-6831), (-34139)⟩)⟩ (.node (.node .empty ⟨(-26), 66519, (some ⟨(-170496), 88924, (-4958), (-36012)⟩)⟩ .empty) ⟨(-25), 82474, (some ⟨(-188649), 97842, (-2386), (-38584)⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-30), 8676, (some ⟨(-113257), 59715, (-9518), (-31452)⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-30), 8676, (some ⟨(-113257), 59715, (-9518), (-31452)⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-23), 116345, (some ⟨(-225031), 104489, 0, (-40970)⟩)⟩ .empty) ⟨(-22), 135823, (some ⟨(-242445), 104489, 0, (-40970)⟩)⟩ (.node .empty ⟨(-21), 156752, (some ⟨(-259860), 104489, 0, (-40970)⟩)⟩ .empty)) ⟨(-20), 179133, (some ⟨(-277275), 104489, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-19), 202965, (some ⟨(-294690), 104489, 0, (-40970)⟩)⟩ .empty) ⟨(-18), 228249, (some ⟨(-312105), 104489, 0, (-40970)⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-16), 279647, (some ⟨(-326752), 41796, 11508, (-29462)⟩)⟩ .empty) ⟨(-15), 297370, (some ⟨(-318069), (-45937), 27640, (-9501)⟩)⟩ .empty) ⟨(-14), 318682, (some ⟨(-309104), (-71594), 28798, (-6205)⟩)⟩ (.node (.node .empty ⟨(-13), 333949, (some ⟨(-314244), (-79619), 30035, (-4211)⟩)⟩ .empty) ⟨(-12), 349549, (some ⟨(-318332), (-89371), 31124, (-1582)⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-17), 255500, (some ⟨(-326414), 100348, 0, (-40970)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-17), 255500, (some ⟨(-326414), 100348, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-24), 98318, (some ⟨(-207616), 104489, 0, (-40970)⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-24), 98318, (some ⟨(-207616), 104489, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨(-10), 381408, (some ⟨(-304812), (-97303), 26389, (-4714)⟩)⟩ .empty) ⟨(-9), 397849, (some ⟨(-305434), (-110279), 27274, (-1465)⟩)⟩ (.node .empty ⟨(-8), 414411, (some ⟨(-295505), (-116509), 24911, (-1889)⟩)⟩ .empty)) ⟨(-7), 430917, (some ⟨(-284251), (-123375), 22554, (-1815)⟩)⟩ (.node (.node .empty ⟨(-6), 446916, (some ⟨(-271729), (-130624), 20116, (-1301)⟩)⟩ .empty) ⟨(-5), 462534, (some ⟨(-257578), (-138417), 17461, (-235)⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨(-3), 492708, (some ⟨(-221554), (-146289), 10639, 0⟩)⟩ .empty) ⟨(-2), 506984, (some ⟨(-201946), (-147874), 6975, 0⟩)⟩ .empty) ⟨(-1), 520627, (some ⟨(-182077), (-148030), 3261, 0⟩)⟩ (.node (.node .empty ⟨0, 533905, (some ⟨(-163122), (-140488), 511, (-2995)⟩)⟩ .empty) ⟨1, 547259, (some ⟨(-148215), (-122850), 0, (-10353)⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨(-4), 477874, (some ⟨(-240353), (-143260), 14184, 0⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-4), 477874, (some ⟨(-240353), (-143260), 14184, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨3, 571646, (some ⟨(-120987), (-109663), (-2462), (-14825)⟩)⟩ .empty) ⟨4, 582627, (some ⟨(-108415), (-105438), (-3701), (-15890)⟩)⟩ .empty) ⟨5, 592756, (some ⟨(-95235), (-104065), (-5549), (-15470)⟩)⟩ (.node (.node .empty ⟨6, 602303, (some ⟨(-84039), (-101658), (-6752), (-15524)⟩)⟩ .empty) ⟨7, 611529, (some ⟨(-73987), (-99922), (-7627), (-15147)⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨9, 628508, (some ⟨(-57696), (-95937), (-8450), (-15328)⟩)⟩ .empty) ⟨10, 636411, (some ⟨(-48754), (-95658), (-9579), (-14432)⟩)⟩ .empty) ⟨11, 643993, (some ⟨(-40035), (-95655), (-10794), (-13399)⟩)⟩ (.node (.node .empty ⟨12, 651369, (some ⟨(-31314), (-95854), (-12182), (-12159)⟩)⟩ .empty) ⟨13, 658546, (some ⟨(-23907), (-92630), (-12399), (-12634)⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨8, 620230, (some ⟨(-65590), (-97678), (-8025), (-15298)⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨8, 620230, (some ⟨(-65590), (-97678), (-8025), (-15298)⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨2, 559932, (some ⟨(-134929), (-113324), (-890), (-13927)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨2, 559932, (some ⟨(-134929), (-113324), (-890), (-13927)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-11), 365286, (some ⟨(-311912), (-93190), 28613, (-3323)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-11), 365286, (some ⟨(-311912), (-93190), 28613, (-3323)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-37), (-66286), (some ⟨(-23438), 9587, (-21875), (-19095)⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-37), (-66286), (some ⟨(-23438), 9587, (-21875), (-19095)⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 7 c d
def g3lll : Staircase := (.node (.node (.node (.node .empty ⟨(-61), (-175389), (some ⟨1696, (-3731), (-5883), (-33612)⟩)⟩ .empty) ⟨(-52), (-159384), (some ⟨(-11347), 7167, (-8550), (-32420)⟩)⟩ .empty) ⟨(-50), (-151933), (some ⟨(-18778), 12518, (-8576), (-32394)⟩)⟩ (.node .empty ⟨(-49), (-148254), (some ⟨(-28804), 19203, (-4653), (-36317)⟩)⟩ .empty)) ⟨(-48), (-144134), (some ⟨(-33052), 20493, (-4792), (-36178)⟩)⟩ (.node (.node .empty ⟨(-47), (-139679), (some ⟨(-37527), 21716, (-4970), (-36000)⟩)⟩ .empty) ⟨(-46), (-134916), (some ⟨(-42207), 23429, (-5085), (-35885)⟩)⟩ (.node .empty ⟨(-45), (-129041), (some ⟨(-47276), 25632, (-5062), (-35908)⟩)⟩ .empty)))
private theorem g3lll_ok : g3lll.pass checker3 = true := by decide +kernel
def g3llr : Staircase := (.node (.node (.node (.node .empty ⟨(-43), (-116322), (some ⟨(-58511), 29389, (-5207), (-35763)⟩)⟩ .empty) ⟨(-42), (-109450), (some ⟨(-64554), 30726, (-5412), (-35558)⟩)⟩ .empty) ⟨(-41), (-102123), (some ⟨(-70863), 32856, (-5467), (-35503)⟩)⟩ (.node .empty ⟨(-40), (-94368), (some ⟨(-77530), 34609, (-5614), (-35356)⟩)⟩ .empty)) ⟨(-39), (-86098), (some ⟨(-84532), 36233, (-5811), (-35159)⟩)⟩ (.node (.node .empty ⟨(-38), (-77246), (some ⟨(-91862), 37758, (-6059), (-34911)⟩)⟩ .empty) ⟨(-37), (-67823), (some ⟨(-99468), 39241, (-6359), (-34611)⟩)⟩ (.node .empty ⟨(-36), (-58478), (some ⟨(-108938), 42600, (-5773), (-35197)⟩)⟩ .empty)))
private theorem g3llr_ok : g3llr.pass checker3 = true := by decide +kernel
def g3ll : Staircase := .node g3lll ⟨(-44), (-122907), (some ⟨(-52690), 27472, (-5142), (-35828)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-44), (-122907), (some ⟨(-52690), 27472, (-5142), (-35828)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrl : Staircase := (.node (.node (.node (.node .empty ⟨(-34), (-35433), (some ⟨(-134975), 54372, (-464), (-40506)⟩)⟩ .empty) ⟨(-33), (-23732), (some ⟨(-144902), 55170, 0, (-40970)⟩)⟩ .empty) ⟨(-32), (-11273), (some ⟨(-154097), 55170, 0, (-40970)⟩)⟩ (.node .empty ⟨(-31), 1951, (some ⟨(-163292), 55170, 0, (-40970)⟩)⟩ .empty)) ⟨(-30), 15942, (some ⟨(-172487), 55170, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-29), 30699, (some ⟨(-181682), 55170, 0, (-40970)⟩)⟩ .empty) ⟨(-28), 46222, (some ⟨(-190877), 55170, 0, (-40970)⟩)⟩ (.node .empty ⟨(-27), 62512, (some ⟨(-200072), 55170, 0, (-40970)⟩)⟩ .empty)))
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := (.node (.node (.node .empty ⟨(-25), 97385, (some ⟨(-218494), 54762, 111, (-40859)⟩)⟩ .empty) ⟨(-24), 111049, (some ⟨(-219625), 16377, 8346, (-32624)⟩)⟩ (.node .empty ⟨(-23), 127655, (some ⟨(-214936), (-12317), 12415, (-27528)⟩)⟩ .empty)) ⟨(-22), 141026, (some ⟨(-218805), (-15532), 12696, (-26979)⟩)⟩ (.node (.node .empty ⟨(-21), 154718, (some ⟨(-222111), (-18824), 12903, (-26498)⟩)⟩ .empty) ⟨(-20), 168807, (some ⟨(-222120), (-20494), 12036, (-27226)⟩)⟩ (.node .empty ⟨(-19), 183005, (some ⟨(-224271), (-24003), 12153, (-26816)⟩)⟩ .empty)))
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by decide +kernel
def g3lr : Staircase := .node g3lrl ⟨(-26), 79568, (some ⟨(-209267), 55170, 0, (-40970)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-26), 79568, (some ⟨(-209267), 55170, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-35), (-46551), (some ⟨(-123286), 50872, (-2235), (-38735)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-35), (-46551), (some ⟨(-123286), 50872, (-2235), (-38735)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rll : Staircase := (.node (.node (.node (.node .empty ⟨(-17), 212346, (some ⟨(-222284), (-27990), 10735, (-27902)⟩)⟩ .empty) ⟨(-16), 227505, (some ⟨(-220548), (-30080), 10110, (-28353)⟩)⟩ .empty) ⟨(-15), 243538, (some ⟨(-218392), (-32389), 9574, (-28696)⟩)⟩ (.node .empty ⟨(-14), 259339, (some ⟨(-215853), (-34805), 9100, (-28969)⟩)⟩ .empty)) ⟨(-13), 274937, (some ⟨(-213022), (-37210), 8669, (-29200)⟩)⟩ (.node (.node .empty ⟨(-12), 290545, (some ⟨(-209727), (-39725), 8281, (-29378)⟩)⟩ .empty) ⟨(-11), 305737, (some ⟨(-204058), (-39516), 7358, (-30319)⟩)⟩ (.node .empty ⟨(-10), 320842, (some ⟨(-199640), (-41382), 6943, (-30578)⟩)⟩ .empty)))
private theorem g3rll_ok : g3rll.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := (.node (.node (.node .empty ⟨(-8), 349680, (some ⟨(-188084), (-40441), 5562, (-32037)⟩)⟩ .empty) ⟨(-7), 363584, (some ⟨(-182579), (-40014), 5018, (-32617)⟩)⟩ (.node .empty ⟨(-6), 377125, (some ⟨(-177250), (-39699), 4555, (-33106)⟩)⟩ .empty)) ⟨(-5), 390306, (some ⟨(-172059), (-39496), 4160, (-33518)⟩)⟩ (.node (.node .empty ⟨(-4), 403118, (some ⟨(-166967), (-39403), 3817, (-33869)⟩)⟩ .empty) ⟨(-3), 415571, (some ⟨(-161938), (-39439), 3520, (-34163)⟩)⟩ (.node .empty ⟨(-2), 427706, (some ⟨(-156939), (-39696), 3270, (-34353)⟩)⟩ .empty)))
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by decide +kernel
def g3rl : Staircase := .node g3rll ⟨(-9), 335432, (some ⟨(-193757), (-40866), 6192, (-31372)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-9), 335432, (some ⟨(-193757), (-40866), 6192, (-31372)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrl : Staircase := (.node (.node (.node (.node .empty ⟨0, 451107, (some ⟨(-147205), (-41256), 3067, (-34093)⟩)⟩ .empty) ⟨1, 462273, (some ⟨(-142014), (-42783), 2959, (-33839)⟩)⟩ .empty) ⟨2, 472944, (some ⟨(-136470), (-44624), 2843, (-33532)⟩)⟩ (.node .empty ⟨3, 482975, (some ⟨(-130599), (-46699), 2721, (-33186)⟩)⟩ .empty)) ⟨4, 492348, (some ⟨(-124254), (-49065), 2583, (-32786)⟩)⟩ (.node (.node .empty ⟨5, 501360, (some ⟨(-117237), (-51775), 2230, (-32128)⟩)⟩ .empty) ⟨6, 509889, (some ⟨(-109528), (-54813), 1740, (-31292)⟩)⟩ (.node .empty ⟨7, 517731, (some ⟨(-100970), (-58254), 1040, (-30197)⟩)⟩ .empty)))
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := (.node (.node (.node .empty ⟨9, 532081, (some ⟨(-81036), (-66200), (-1485), (-26763)⟩)⟩ .empty) ⟨10, 537534, (some ⟨(-72542), (-66635), (-2436), (-25916)⟩)⟩ (.node .empty ⟨11, 544366, (some ⟨(-65199), (-65628), (-3047), (-25626)⟩)⟩ .empty)) ⟨12, 550927, (some ⟨(-58451), (-64256), (-3534), (-25508)⟩)⟩ (.node (.node .empty ⟨14, 563292, (some ⟨(-45060), (-62503), (-4874), (-24740)⟩)⟩ .empty) ⟨16, 574358, (some ⟨(-33773), (-59993), (-5724), (-24543)⟩)⟩ (.node .empty ⟨18, 584245, (some ⟨(-23448), (-58565), (-6708), (-24012)⟩)⟩ .empty)))
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by decide +kernel
def g3rr : Staircase := .node g3rrl ⟨8, 524869, (some ⟨(-91309), (-62643), 0, (-28490)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨8, 524869, (some ⟨(-91309), (-62643), 0, (-28490)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-1), 439628, (some ⟨(-152104), (-40386), 3169, (-34238)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-1), 439628, (some ⟨(-152104), (-40386), 3169, (-34238)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-18), 197554, (some ⟨(-223693), (-26112), 11481, (-27313)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-18), 197554, (some ⟨(-223693), (-26112), 11481, (-27313)⟩)⟩ = true := by decide +kernel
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
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-37), (-41680), none⟩ .empty) ⟨(-36), (-32442), none⟩ .empty) ⟨(-35), (-22738), none⟩ (.node (.node .empty ⟨(-34), (-12545), none⟩ .empty) ⟨(-33), (-1839), none⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-31), 21209, none⟩ .empty) ⟨(-30), 33600, none⟩ .empty) ⟨(-26), 45299, (some ⟨(-171892), 4142, 5112, (-35858)⟩)⟩ (.node .empty ⟨(-22), 97888, (some ⟨(-179922), (-4014), 5360, (-35275)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-32), 9404, none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-32), 9404, none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-38), (-50477), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-38), (-50477), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-18), 151979, (some ⟨(-179965), (-11220), 4724, (-35311)⟩)⟩ .empty) ⟨(-17), 165519, (some ⟨(-179214), (-13525), 4660, (-35182)⟩)⟩ .empty) ⟨(-16), 178996, (some ⟨(-177864), (-14626), 4391, (-35360)⟩)⟩ (.node (.node .empty ⟨(-15), 192371, (some ⟨(-176280), (-15764), 4155, (-35501)⟩)⟩ .empty) ⟨(-14), 205644, (some ⟨(-174493), (-17591), 4029, (-35475)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-12), 231797, (some ⟨(-170334), (-19129), 3554, (-35821)⟩)⟩ .empty) ⟨(-11), 244679, (some ⟨(-168174), (-19508), 3312, (-36032)⟩)⟩ .empty) ⟨(-10), 257392, (some ⟨(-165448), (-21473), 3239, (-35941)⟩)⟩ (.node .empty ⟨(-9), 269881, (some ⟨(-162966), (-21908), 3034, (-36110)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-13), 218797, (some ⟨(-172447), (-18823), 3835, (-35566)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-13), 218797, (some ⟨(-172447), (-18823), 3835, (-35566)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-7), 294184, (some ⟨(-156652), (-24822), 2822, (-36079)⟩)⟩ .empty) ⟨(-6), 305910, (some ⟨(-155236), (-28498), 3820, (-34775)⟩)⟩ .empty) ⟨(-5), 317121, (some ⟨(-153514), (-33003), 4918, (-33301)⟩)⟩ (.node (.node .empty ⟨(-4), 330213, (some ⟨(-148925), (-34686), 4589, (-33490)⟩)⟩ .empty) ⟨(-3), 341823, (some ⟨(-144014), (-35186), 4037, (-34000)⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨0, 373309, (some ⟨(-128175), (-37371), 1839, (-33910)⟩)⟩ .empty) ⟨2, 394097, (some ⟨(-117324), (-39188), 535, (-32529)⟩)⟩ .empty) ⟨5, 421395, (some ⟨(-103661), (-39247), 0, (-32269)⟩)⟩ (.node .empty ⟨10, 455777, (some ⟨(-80897), (-42186), 1003, (-33256)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-2), 352079, (some ⟨(-138989), (-34728), 3365, (-34711)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-2), 352079, (some ⟨(-138989), (-34728), 3365, (-34711)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-8), 282166, (some ⟨(-160214), (-22758), 2878, (-36195)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-8), 282166, (some ⟨(-160214), (-22758), 2878, (-36195)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-20), 124867, (some ⟨(-181079), (-8429), 5235, (-35032)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-20), 124867, (some ⟨(-181079), (-8429), 5235, (-35032)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box036
