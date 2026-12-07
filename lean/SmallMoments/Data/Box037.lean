module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box037
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨5000,10000,17000,20000⟩
def d : ℤ := 24
def c : ℤ := 40970
def checker1 := pointPass box start 0 8 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-384), (-66536), none⟩ .empty) ⟨(-383), (-66519), none⟩ .empty) ⟨(-382), (-66503), none⟩ (.node (.node .empty ⟨(-381), (-66487), none⟩ .empty) ⟨(-380), (-66470), none⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-378), (-66436), none⟩ .empty) ⟨(-377), (-66419), none⟩ .empty) ⟨(-376), (-66402), none⟩ (.node (.node .empty ⟨(-375), (-66385), none⟩ .empty) ⟨(-374), (-66368), none⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-379), (-66453), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-379), (-66453), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-372), (-66332), none⟩ .empty) ⟨(-371), (-66315), none⟩ .empty) ⟨(-370), (-66297), none⟩ (.node (.node .empty ⟨(-369), (-66279), none⟩ .empty) ⟨(-368), (-66260), none⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-366), (-66223), none⟩ .empty) ⟨(-365), (-66205), none⟩ .empty) ⟨(-364), (-66186), none⟩ (.node (.node .empty ⟨(-363), (-66167), none⟩ .empty) ⟨(-362), (-66148), none⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-367), (-66242), none⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-367), (-66242), none⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-373), (-66350), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-373), (-66350), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-360), (-66109), none⟩ .empty) ⟨(-359), (-66089), none⟩ .empty) ⟨(-358), (-66069), none⟩ (.node (.node .empty ⟨(-357), (-66049), none⟩ .empty) ⟨(-356), (-66029), none⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-354), (-65988), none⟩ .empty) ⟨(-353), (-65968), none⟩ .empty) ⟨(-352), (-65947), none⟩ (.node (.node .empty ⟨(-351), (-65926), none⟩ .empty) ⟨(-350), (-65904), none⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-355), (-66009), none⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-355), (-66009), none⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-348), (-65862), none⟩ .empty) ⟨(-347), (-65840), none⟩ .empty) ⟨(-346), (-65818), none⟩ (.node (.node .empty ⟨(-345), (-65796), none⟩ .empty) ⟨(-344), (-65773), none⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-342), (-65728), none⟩ .empty) ⟨(-341), (-65705), none⟩ .empty) ⟨(-340), (-65682), none⟩ (.node .empty ⟨(-339), (-65659), none⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-343), (-65751), none⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-343), (-65751), none⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-349), (-65883), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-349), (-65883), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-361), (-66128), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-361), (-66128), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-337), (-65612), none⟩ .empty) ⟨(-336), (-65588), none⟩ .empty) ⟨(-335), (-65563), none⟩ (.node (.node .empty ⟨(-334), (-65539), none⟩ .empty) ⟨(-333), (-65514), none⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-331), (-65465), none⟩ .empty) ⟨(-330), (-65439), none⟩ .empty) ⟨(-329), (-65414), none⟩ (.node (.node .empty ⟨(-328), (-65388), none⟩ .empty) ⟨(-327), (-65362), none⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-332), (-65490), none⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-332), (-65490), none⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-325), (-65310), none⟩ .empty) ⟨(-324), (-65283), none⟩ .empty) ⟨(-323), (-65256), none⟩ (.node (.node .empty ⟨(-322), (-65229), none⟩ .empty) ⟨(-321), (-65201), none⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-319), (-65146), none⟩ .empty) ⟨(-318), (-65118), none⟩ .empty) ⟨(-317), (-65089), none⟩ (.node .empty ⟨(-316), (-65060), none⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-320), (-65174), none⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-320), (-65174), none⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-326), (-65336), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-326), (-65336), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-314), (-65002), none⟩ .empty) ⟨(-313), (-64972), none⟩ .empty) ⟨(-312), (-64943), none⟩ (.node (.node .empty ⟨(-311), (-64912), none⟩ .empty) ⟨(-310), (-64882), none⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-308), (-64820), none⟩ .empty) ⟨(-307), (-64789), none⟩ .empty) ⟨(-306), (-64757), none⟩ (.node (.node .empty ⟨(-305), (-64725), none⟩ .empty) ⟨(-304), (-64693), none⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-309), (-64851), none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-309), (-64851), none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-302), (-64628), none⟩ .empty) ⟨(-301), (-64595), none⟩ .empty) ⟨(-300), (-64561), none⟩ (.node (.node .empty ⟨(-299), (-64527), none⟩ .empty) ⟨(-298), (-64493), none⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-296), (-64424), none⟩ .empty) ⟨(-295), (-64388), none⟩ .empty) ⟨(-294), (-64353), none⟩ (.node .empty ⟨(-293), (-64317), none⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-297), (-64458), none⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-297), (-64458), none⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-303), (-64661), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-303), (-64661), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-315), (-65031), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-315), (-65031), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-338), (-65635), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-338), (-65635), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-291), (-64244), none⟩ .empty) ⟨(-290), (-64207), none⟩ .empty) ⟨(-289), (-64169), none⟩ (.node (.node .empty ⟨(-288), (-64131), none⟩ .empty) ⟨(-287), (-64093), none⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-285), (-64015), none⟩ .empty) ⟨(-284), (-63976), none⟩ .empty) ⟨(-283), (-63936), none⟩ (.node (.node .empty ⟨(-282), (-63896), none⟩ .empty) ⟨(-281), (-63855), none⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-286), (-64054), none⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-286), (-64054), none⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-279), (-63772), none⟩ .empty) ⟨(-278), (-63730), none⟩ .empty) ⟨(-277), (-63688), none⟩ (.node (.node .empty ⟨(-276), (-63645), none⟩ .empty) ⟨(-275), (-63601), none⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-273), (-63513), none⟩ .empty) ⟨(-272), (-63468), none⟩ .empty) ⟨(-109), (-63432), (some ⟨4105, (-7434), (-6025), (-32413)⟩)⟩ (.node .empty ⟨(-93), (-62792), (some ⟨4542, (-8225), (-6667), (-31502)⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-274), (-63557), none⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-274), (-63557), none⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-280), (-63814), none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-280), (-63814), none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨(-79), (-58078), (some ⟨7350, (-12831), (-11307), (-25369)⟩)⟩ .empty) ⟨(-75), (-55978), (some ⟨8172, (-14009), (-13372), (-22929)⟩)⟩ .empty) ⟨(-71), (-53358), (some ⟨9260, (-15327), (-15984), (-19966)⟩)⟩ (.node (.node .empty ⟨(-68), (-50921), (some ⟨10645, (-17619), (-18375), (-16825)⟩)⟩ .empty) ⟨(-65), (-47967), (some ⟨11463, (-18649), (-21203), (-13683)⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨(-59), (-40008), (some ⟨14722, (-23174), (-28956), (-4581)⟩)⟩ .empty) ⟨(-56), (-34549), (some ⟨14842, (-22343), (-33931), 0⟩)⟩ .empty) ⟨(-54), (-29727), (some ⟨10771, (-13511), (-37187), 0⟩)⟩ (.node (.node .empty ⟨(-52), (-23432), (some ⟨7463, (-8331), (-40909), 2094⟩)⟩ .empty) ⟨(-50), (-15942), (some ⟨5679, (-6126), (-45544), 6132⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-62), (-44394), (some ⟨12433, (-19893), (-24617), (-9888)⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-62), (-44394), (some ⟨12433, (-19893), (-24617), (-9888)⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨(-46), 3165, (some ⟨4372, (-4465), (-57995), 18118⟩)⟩ .empty) ⟨(-44), 15402, (some ⟨2360, (-2312), (-65609), 25190⟩)⟩ .empty) ⟨(-42), 30014, (some ⟨0, 0, (-74636), 33666⟩)⟩ (.node (.node .empty ⟨(-40), 47660, (some ⟨0, 0, (-86400), 45430⟩)⟩ .empty) ⟨(-39), 57888, (some ⟨0, 0, (-93218), 52248⟩)⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨(-37), 81812, (some ⟨0, 0, (-109166), 68196⟩)⟩ .empty) ⟨(-36), 95839, (some ⟨0, 0, (-118519), 77549⟩)⟩ .empty) ⟨(-35), 111517, (some ⟨0, 0, (-128970), 88000⟩)⟩ (.node .empty ⟨(-34), 129092, (some ⟨0, 0, (-140688), 99718⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨(-38), 69220, (some ⟨0, 0, (-100773), 59803⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨(-38), 69220, (some ⟨0, 0, (-100773), 59803⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-48), (-7170), (some ⟨4961, (-5233), (-51240), 11582⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-48), (-7170), (some ⟨4961, (-5233), (-51240), 11582⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-84), (-60141), (some ⟨6035, (-10536), (-9284), (-28160)⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-84), (-60141), (some ⟨6035, (-10536), (-9284), (-28160)⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨(-32), 171185, (some ⟨0, 0, (-168750), 127780⟩)⟩ .empty) ⟨(-31), 196480, (some ⟨0, 0, (-185613), 144643⟩)⟩ .empty) ⟨(-30), 225260, (some ⟨0, 0, (-204800), 163830⟩)⟩ (.node (.node .empty ⟨(-29), 245949, (some ⟨(-262066), 157239, (-40970), 0⟩)⟩ .empty) ⟨(-28), 263245, (some ⟨(-280217), 164030, (-40970), 0⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨(-26), 298403, none⟩ .empty) ⟨(-25), 314032, none⟩ .empty) ⟨(-24), 330351, none⟩ (.node (.node .empty ⟨(-23), 347365, none⟩ .empty) ⟨(-22), 365068, none⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨(-27), 283455, none⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨(-27), 283455, none⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨(-20), 402483, none⟩ .empty) ⟨(-19), 422134, none⟩ .empty) ⟨(-18), 442351, none⟩ (.node (.node .empty ⟨(-17), 463068, none⟩ .empty) ⟨(-16), 484198, none⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨(-14), 527243, none⟩ .empty) ⟨(-13), 548875, none⟩ .empty) ⟨(-12), 554986, (some ⟨(-402265), (-100566), 32589, 0⟩)⟩ (.node .empty ⟨(-11), 564526, (some ⟨(-354952), (-152659), 31794, 8873⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨(-15), 505632, none⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨(-15), 505632, none⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨(-21), 383449, none⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-21), 383449, none⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨(-9), 579287, (some ⟨(-324993), (-187528), 28608, 17645⟩)⟩ .empty) ⟨(-8), 585541, (some ⟨(-303052), (-207103), 25050, 23528⟩)⟩ .empty) ⟨(-7), 591276, (some ⟨(-283274), (-221720), 21044, 28456⟩)⟩ (.node (.node .empty ⟨(-6), 596677, (some ⟨(-269366), (-235306), 17780, 33863⟩)⟩ .empty) ⟨(-5), 601864, (some ⟨(-255742), (-247611), 14152, 39225⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨(-1), 622264, (some ⟨(-205726), (-270700), 0, 50534⟩)⟩ .empty) ⟨1, 634307, (some ⟨(-199733), (-270202), 0, 47862⟩)⟩ .empty) ⟨3, 648655, (some ⟨(-184874), (-265958), (-2141), 44290⟩)⟩ (.node (.node .empty ⟨4, 656100, (some ⟨(-167500), (-261239), (-5799), 42708⟩)⟩ .empty) ⟨5, 663439, (some ⟨(-148540), (-253100), (-9509), 40004⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨(-3), 611984, (some ⟨(-225692), (-259048), 5944, 44701⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨(-3), 611984, (some ⟨(-225692), (-259048), 5944, 44701⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨7, 677550, (some ⟨(-112870), (-226420), (-14600), 30245⟩)⟩ .empty) ⟨8, 684157, (some ⟨(-95570), (-210581), (-16511), 24781⟩)⟩ .empty) ⟨9, 690364, (some ⟨(-78382), (-191598), (-17825), 18350⟩)⟩ (.node (.node .empty ⟨10, 696039, (some ⟨(-62251), (-171121), (-18509), 11616⟩)⟩ .empty) ⟨11, 701180, (some ⟨(-47384), (-148894), (-18434), 4433⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨13, 710417, (some ⟨(-32879), (-144090), (-20590), 4320⟩)⟩ .empty) ⟨14, 715241, (some ⟨(-28631), (-147277), (-21564), 5737⟩)⟩ .empty) ⟨15, 719859, (some ⟨(-17341), (-124552), (-19850), 0⟩)⟩ (.node .empty ⟨16, 723779, (some ⟨(-8642), (-117975), (-21127), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨12, 705759, (some ⟨(-38313), (-140452), (-18995), 2232⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨12, 705759, (some ⟨(-38313), (-140452), (-18995), 2232⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨6, 670626, (some ⟨(-130700), (-240836), (-12253), 35428⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨6, 670626, (some ⟨(-130700), (-240836), (-12253), 35428⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-10), 572227, (some ⟨(-346359), (-158006), 30327, 9108⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-10), 572227, (some ⟨(-346359), (-158006), 30327, 9108⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-33), 148865, (some ⟨0, 0, (-153869), 112899⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-33), 148865, (some ⟨0, 0, (-153869), 112899⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-292), (-64280), none⟩ g1r
private theorem g1_point : checker1 ⟨(-292), (-64280), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 8 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-288), (-128339), none⟩ .empty) ⟨(-287), (-128263), none⟩ (.node .empty ⟨(-286), (-128187), none⟩ .empty)) ⟨(-285), (-128110), none⟩ (.node (.node .empty ⟨(-284), (-128032), none⟩ .empty) ⟨(-283), (-127953), none⟩ (.node .empty ⟨(-282), (-127874), none⟩ .empty)))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-280), (-127713), none⟩ .empty) ⟨(-279), (-127631), none⟩ (.node .empty ⟨(-278), (-127548), none⟩ .empty)) ⟨(-277), (-127464), none⟩ (.node (.node .empty ⟨(-276), (-127379), none⟩ .empty) ⟨(-275), (-127294), none⟩ (.node .empty ⟨(-274), (-127207), none⟩ .empty)))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-281), (-127794), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-281), (-127794), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-272), (-127032), none⟩ .empty) ⟨(-271), (-126942), none⟩ (.node .empty ⟨(-131), (-126929), (some ⟨4073, (-7376), (-5979), (-32480)⟩)⟩ .empty)) ⟨(-108), (-124393), (some ⟨2477, (-3925), (-6115), (-33558)⟩)⟩ (.node (.node .empty ⟨(-98), (-122106), (some ⟨266, (-2291), (-7013), (-33061)⟩)⟩ .empty) ⟨(-93), (-118912), (some ⟨(-1295), (-1068), (-8458), (-31929)⟩)⟩ (.node .empty ⟨(-89), (-115155), (some ⟨(-1808), (-2023), (-10124), (-29820)⟩)⟩ .empty)))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-83), (-108357), (some ⟨(-4215), (-1015), (-13456), (-26636)⟩)⟩ .empty) ⟨(-80), (-104530), (some ⟨(-6158), 203, (-15661), (-24685)⟩)⟩ (.node .empty ⟨(-77), (-98773), (some ⟨(-8642), 1918, (-18333), (-22413)⟩)⟩ .empty)) ⟨(-75), (-94326), (some ⟨(-10616), 3107, (-20441), (-20529)⟩)⟩ (.node (.node .empty ⟨(-73), (-88968), (some ⟨(-12560), 3816, (-22976), (-17994)⟩)⟩ .empty) ⟨(-71), (-82792), (some ⟨(-14713), 4590, (-25981), (-14989)⟩)⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-86), (-111981), (some ⟨(-3309), (-809), (-11578), (-28685)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-86), (-111981), (some ⟨(-3309), (-809), (-11578), (-28685)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-273), (-127120), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-273), (-127120), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-67), (-67059), (some ⟨(-20931), 7243, (-33463), (-7507)⟩)⟩ .empty) ⟨(-65), (-57031), (some ⟨(-23272), 7696, (-39161), (-1809)⟩)⟩ (.node .empty ⟨(-64), (-51032), (some ⟨(-25352), 8914, (-41980), 1010⟩)⟩ .empty)) ⟨(-63), (-43729), (some ⟨(-28125), 10888, (-44700), 3730⟩)⟩ (.node (.node .empty ⟨(-62), (-35370), (some ⟨(-30663), 11852, (-48146), 7176⟩)⟩ .empty) ⟨(-61), (-26389), (some ⟨(-34029), 14132, (-51363), 10393⟩)⟩ (.node .empty ⟨(-60), (-20486), (some ⟨(-57337), 28358, (-40970), 0⟩)⟩ .empty)))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-58), (-2888), (some ⟨(-74350), 36343, (-40970), 0⟩)⟩ .empty) ⟨(-57), 6208, (some ⟨(-83280), 39637, (-40970), 0⟩)⟩ (.node .empty ⟨(-56), 15533, (some ⟨(-110364), 54352, (-25248), (-15722)⟩)⟩ .empty)) ⟨(-55), 23948, (some ⟨(-118535), 58403, (-24880), (-16090)⟩)⟩ (.node (.node .empty ⟨(-54), 32287, (some ⟨(-134529), 67169, (-17961), (-23009)⟩)⟩ .empty) ⟨(-53), 40008, (some ⟨(-151963), 76163, (-9625), (-31345)⟩)⟩ (.node .empty ⟨(-52), 47828, (some ⟨(-159130), 76601, (-10070), (-30900)⟩)⟩ .empty)))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-59), (-11794), (some ⟨(-65573), 32806, (-40970), 0⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-59), (-11794), (some ⟨(-65573), 32806, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-50), 63663, (some ⟨(-175809), 84587, (-8812), (-32158)⟩)⟩ .empty) ⟨(-49), 72551, (some ⟨(-184707), 88731, (-8028), (-32942)⟩)⟩ (.node .empty ⟨(-48), 81473, (some ⟨(-194038), 93093, (-7078), (-33892)⟩)⟩ .empty)) ⟨(-47), 90743, (some ⟨(-203842), 97695, (-5916), (-35054)⟩)⟩ (.node (.node .empty ⟨(-46), 100454, (some ⟨(-214026), 102218, (-4627), (-36343)⟩)⟩ .empty) ⟨(-45), 110167, (some ⟨(-224914), 107538, (-2888), (-38082)⟩)⟩ (.node .empty ⟨(-44), 120195, (some ⟨(-236113), 112462, (-1067), (-39903)⟩)⟩ .empty)))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-42), 140971, (some ⟨(-256303), 115073, 0, (-40970)⟩)⟩ .empty) ⟨(-41), 151849, (some ⟨(-265892), 115073, 0, (-40970)⟩)⟩ (.node .empty ⟨(-40), 163129, (some ⟨(-275482), 115073, 0, (-40970)⟩)⟩ .empty)) ⟨(-39), 174806, (some ⟨(-285071), 115073, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-38), 186885, (some ⟨(-294661), 115073, 0, (-40970)⟩)⟩ .empty) ⟨(-37), 199362, (some ⟨(-304250), 115073, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-43), 130492, (some ⟨(-246714), 115073, 0, (-40970)⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-43), 130492, (some ⟨(-246714), 115073, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-51), 55647, (some ⟨(-167324), 80715, (-9441), (-31529)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-51), 55647, (some ⟨(-167324), 80715, (-9441), (-31529)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-69), (-75632), (some ⟨(-17066), 5389, (-29586), (-11384)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-69), (-75632), (some ⟨(-17066), 5389, (-29586), (-11384)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-35), 225515, (some ⟨(-323429), 115073, 0, (-40970)⟩)⟩ .empty) ⟨(-34), 239191, (some ⟨(-333018), 115073, 0, (-40970)⟩)⟩ (.node .empty ⟨(-33), 253266, (some ⟨(-342607), 115073, 0, (-40970)⟩)⟩ .empty)) ⟨(-32), 267741, (some ⟨(-352197), 115073, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-31), 282411, (some ⟨(-360367), 113280, 0, (-40970)⟩)⟩ .empty) ⟨(-30), 297356, (some ⟨(-363193), 106231, 0, (-40970)⟩)⟩ (.node .empty ⟨(-29), 312226, (some ⟨(-365090), 99933, 0, (-40970)⟩)⟩ .empty)))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-27), 340848, (some ⟨(-306290), (-60561), 23164, (-12759)⟩)⟩ .empty) ⟨(-26), 348389, (some ⟨(-305372), (-73061), 24835, (-10046)⟩)⟩ (.node .empty ⟨(-25), 355981, (some ⟨(-306526), (-79878), 25642, (-8400)⟩)⟩ .empty)) ⟨(-24), 362798, (some ⟨(-304884), (-92398), 26754, (-5168)⟩)⟩ (.node (.node .empty ⟨(-23), 370243, (some ⟨(-301566), (-93859), 25683, (-5926)⟩)⟩ .empty) ⟨(-22), 377908, (some ⟨(-301427), (-97459), 25636, (-5370)⟩)⟩ (.node .empty ⟨(-21), 385333, (some ⟨(-297249), (-103368), 24244, (-3641)⟩)⟩ .empty)))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-28), 328959, (some ⟨(-355819), 59609, 6655, (-34315)⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-28), 328959, (some ⟨(-355819), 59609, 6655, (-34315)⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-19), 399962, (some ⟨(-286575), (-114642), 20640, 0⟩)⟩ .empty) ⟨(-18), 407290, (some ⟨(-278782), (-116527), 18273, 0⟩)⟩ (.node .empty ⟨(-17), 414795, (some ⟨(-273328), (-118484), 16765, 0⟩)⟩ .empty)) ⟨(-16), 422351, (some ⟨(-267132), (-120161), 15078, 0⟩)⟩ (.node (.node .empty ⟨(-15), 429899, (some ⟨(-257697), (-120748), 12301, 0⟩)⟩ .empty) ⟨(-14), 437516, (some ⟨(-253079), (-122703), 11344, 0⟩)⟩ (.node .empty ⟨(-13), 445179, (some ⟨(-247015), (-124136), 9935, 0⟩)⟩ .empty)))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-11), 460489, (some ⟨(-237040), (-128206), 8282, 0⟩)⟩ .empty) ⟨(-10), 468105, (some ⟨(-231126), (-129930), 7253, 0⟩)⟩ (.node .empty ⟨(-9), 475629, (some ⟨(-225474), (-131993), 6473, 0⟩)⟩ .empty)) ⟨(-8), 482955, (some ⟨(-224145), (-137624), 7828, 0⟩)⟩ (.node (.node .empty ⟨(-7), 489999, (some ⟨(-224277), (-145865), 10441, 0⟩)⟩ .empty) ⟨(-6), 496799, (some ⟨(-214745), (-146782), 8653, 0⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-12), 452854, (some ⟨(-241878), (-126004), 8980, 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-12), 452854, (some ⟨(-241878), (-126004), 8980, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-20), 392679, (some ⟨(-293891), (-112370), 22905, 0⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-20), 392679, (some ⟨(-293891), (-112370), 22905, 0⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨(-4), 509930, (some ⟨(-195137), (-147533), 4992, 0⟩)⟩ .empty) ⟨(-3), 516237, (some ⟨(-185203), (-147368), 3134, 0⟩)⟩ (.node .empty ⟨(-2), 522375, (some ⟨(-175273), (-146842), 1275, 0⟩)⟩ .empty)) ⟨(-1), 528609, (some ⟨(-165212), (-142656), (-191), (-1544)⟩)⟩ (.node (.node .empty ⟨0, 535223, (some ⟨(-155633), (-135974), (-1157), (-4164)⟩)⟩ .empty) ⟨1, 541562, (some ⟨(-146828), (-129234), (-1862), (-6766)⟩)⟩ (.node .empty ⟨2, 547626, (some ⟨(-138634), (-124313), (-2632), (-8502)⟩)⟩ .empty)))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨4, 558967, (some ⟨(-123802), (-115510), (-3883), (-11452)⟩)⟩ .empty) ⟨5, 564268, (some ⟨(-117071), (-111572), (-4393), (-12708)⟩)⟩ (.node .empty ⟨6, 569349, (some ⟨(-110343), (-109145), (-5156), (-13222)⟩)⟩ .empty)) ⟨7, 574106, (some ⟨(-104033), (-106073), (-5706), (-14038)⟩)⟩ (.node (.node .empty ⟨8, 578643, (some ⟨(-98247), (-102693), (-6066), (-15028)⟩)⟩ .empty) ⟨9, 583002, (some ⟨(-92015), (-101063), (-6894), (-15087)⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨3, 553423, (some ⟨(-130975), (-119748), (-3301), (-10057)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨3, 553423, (some ⟨(-130975), (-119748), (-3301), (-10057)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨11, 591509, (some ⟨(-80301), (-98313), (-8320), (-14591)⟩)⟩ .empty) ⟨12, 595416, (some ⟨(-75685), (-95753), (-8382), (-15052)⟩)⟩ (.node .empty ⟨13, 599127, (some ⟨(-71310), (-93428), (-8458), (-15455)⟩)⟩ .empty)) ⟨14, 602911, (some ⟨(-67147), (-91325), (-8550), (-15800)⟩)⟩ (.node (.node .empty ⟨15, 606757, (some ⟨(-63174), (-89433), (-8658), (-16090)⟩)⟩ .empty) ⟨16, 610463, (some ⟨(-59366), (-87743), (-8783), (-16326)⟩)⟩ (.node .empty ⟨18, 617485, (some ⟨(-51589), (-85478), (-9441), (-16207)⟩)⟩ .empty)))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨22, 630279, (some ⟨(-36442), (-83071), (-11454), (-14911)⟩)⟩ .empty) ⟨24, 636116, (some ⟨(-30094), (-81860), (-12012), (-14687)⟩)⟩ (.node .empty ⟨26, 641691, (some ⟨(-22564), (-81923), (-13582), (-13264)⟩)⟩ .empty)) ⟨28, 646945, (some ⟨(-16527), (-81461), (-14290), (-12758)⟩)⟩ (.node (.node .empty ⟨30, 652014, (some ⟨(-9801), (-81718), (-15624), (-11522)⟩)⟩ .empty) ⟨32, 657485, (some ⟨(-4229), (-75470), (-15092), (-13211)⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨20, 624063, (some ⟨(-44207), (-83800), (-10187), (-15895)⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨20, 624063, (some ⟨(-44207), (-83800), (-10187), (-15895)⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨10, 587440, (some ⟨(-84744), (-101930), (-8618), (-13598)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨10, 587440, (some ⟨(-84744), (-101930), (-8618), (-13598)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-5), 503453, (some ⟨(-205006), (-147334), 6836, 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-5), 503453, (some ⟨(-205006), (-147334), 6836, 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-36), 212238, (some ⟨(-313839), 115073, 0, (-40970)⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-36), 212238, (some ⟨(-313839), 115073, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 8 c d
def g3lll : Staircase := (.node (.node (.node (.node .empty ⟨(-140), (-187940), (some ⟨4041, (-7319), (-5932), (-32545)⟩)⟩ .empty) ⟨(-116), (-185185), (some ⟨1064, (-2013), (-6088), (-34191)⟩)⟩ .empty) ⟨(-105), (-178394), (some ⟨(-4190), 1622, (-7672), (-33298)⟩)⟩ (.node .empty ⟨(-100), (-172496), (some ⟨(-7373), 2901, (-9834), (-31136)⟩)⟩ .empty)) ⟨(-96), (-165851), (some ⟨(-10906), 4436, (-12145), (-28825)⟩)⟩ (.node (.node .empty ⟨(-92), (-156792), (some ⟨(-15754), 6752, (-15203), (-25767)⟩)⟩ .empty) ⟨(-89), (-148415), (some ⟨(-20943), 9666, (-17865), (-23105)⟩)⟩ (.node .empty ⟨(-87), (-141658), (some ⟨(-24772), 11619, (-20305), (-20665)⟩)⟩ .empty)))
private theorem g3lll_ok : g3lll.pass checker3 = true := by decide +kernel
def g3llr : Staircase := (.node (.node (.node .empty ⟨(-83), (-127051), (some ⟨(-49204), 24447, (-12913), (-28057)⟩)⟩ .empty) ⟨(-80), (-115809), (some ⟨(-67558), 31772, (-6819), (-34151)⟩)⟩ (.node .empty ⟨(-77), (-103469), (some ⟨(-78306), 35810, (-6817), (-34153)⟩)⟩ .empty)) ⟨(-74), (-90175), (some ⟨(-90034), 39381, (-6960), (-34010)⟩)⟩ (.node (.node .empty ⟨(-71), (-75214), (some ⟨(-102619), 42554, (-7271), (-33699)⟩)⟩ .empty) ⟨(-68), (-58523), (some ⟨(-116091), 45570, (-7691), (-33279)⟩)⟩ (.node .empty ⟨(-65), (-40228), (some ⟨(-130800), 48909, (-8031), (-32939)⟩)⟩ .empty)))
private theorem g3llr_ok : g3llr.pass checker3 = true := by decide +kernel
def g3ll : Staircase := .node g3lll ⟨(-85), (-134942), (some ⟨(-31809), 15184, (-20908), (-20062)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-85), (-134942), (some ⟨(-31809), 15184, (-20908), (-20062)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrl : Staircase := (.node (.node (.node .empty ⟨(-59), 1901, (some ⟨(-173528), 65450, (-1727), (-39243)⟩)⟩ .empty) ⟨(-56), 24870, (some ⟨(-192914), 68031, 0, (-40970)⟩)⟩ (.node .empty ⟨(-53), 50046, (some ⟨(-209921), 68031, 0, (-40970)⟩)⟩ .empty)) ⟨(-51), 68012, (some ⟨(-221260), 68031, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-49), 86922, (some ⟨(-232598), 68031, 0, (-40970)⟩)⟩ .empty) ⟨(-47), 106779, (some ⟨(-243937), 68031, 0, (-40970)⟩)⟩ (.node .empty ⟨(-45), 127578, (some ⟨(-255275), 68031, 0, (-40970)⟩)⟩ .empty)))
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := (.node (.node (.node .empty ⟨(-43), 149325, (some ⟨(-266614), 68031, 0, (-40970)⟩)⟩ .empty) ⟨(-42), 159421, (some ⟨(-254643), 27283, 6754, (-34216)⟩)⟩ (.node .empty ⟨(-41), 167841, (some ⟨(-231021), (-30955), 14553, (-23837)⟩)⟩ .empty)) ⟨(-40), 174937, (some ⟨(-233237), (-33159), 14865, (-23341)⟩)⟩ (.node (.node .empty ⟨(-39), 181779, (some ⟨(-232693), (-33970), 14362, (-23777)⟩)⟩ .empty) ⟨(-37), 195654, (some ⟨(-233966), (-37210), 14191, (-23678)⟩)⟩ (.node .empty ⟨(-35), 210653, (some ⟨(-232820), (-48514), 12854, (-18968)⟩)⟩ .empty)))
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by decide +kernel
def g3lr : Staircase := .node g3lrl ⟨(-44), 138333, (some ⟨(-260944), 68031, 0, (-40970)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-44), 138333, (some ⟨(-260944), 68031, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-62), (-20376), (some ⟨(-149209), 55213, (-6716), (-34254)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-62), (-20376), (some ⟨(-149209), 55213, (-6716), (-34254)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rll : Staircase := (.node (.node (.node (.node .empty ⟨(-31), 238380, (some ⟨(-228450), (-60212), 10039, (-15275)⟩)⟩ .empty) ⟨(-29), 251828, (some ⟨(-224671), (-66601), 7965, (-12745)⟩)⟩ .empty) ⟨(-27), 266332, (some ⟨(-219670), (-73663), 5184, (-9368)⟩)⟩ (.node .empty ⟨(-25), 281374, (some ⟨(-213352), (-81337), 1483, (-4979)⟩)⟩ .empty)) ⟨(-23), 296298, (some ⟨(-208508), (-83067), 595, (-5759)⟩)⟩ (.node (.node .empty ⟨(-21), 311210, (some ⟨(-203250), (-85059), 0, (-6603)⟩)⟩ .empty) ⟨(-19), 325696, (some ⟨(-196931), (-83964), 0, (-9311)⟩)⟩ (.node .empty ⟨(-17), 341031, (some ⟨(-189417), (-80402), 0, (-12816)⟩)⟩ .empty)))
private theorem g3rll_ok : g3rll.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := (.node (.node (.node .empty ⟨(-14), 361876, (some ⟨(-175906), (-64897), 0, (-20930)⟩)⟩ .empty) ⟨(-13), 368753, (some ⟨(-172478), (-63144), 0, (-22101)⟩)⟩ (.node .empty ⟨(-12), 375108, (some ⟨(-168632), (-58762), 0, (-24038)⟩)⟩ .empty)) ⟨(-10), 388413, (some ⟨(-162307), (-56605), 0, (-25612)⟩)⟩ (.node (.node .empty ⟨(-8), 401705, (some ⟨(-158230), (-44910), 3092, (-32520)⟩)⟩ .empty) ⟨(-6), 413467, (some ⟨(-152173), (-44926), 2560, (-32617)⟩)⟩ (.node .empty ⟨(-4), 425077, (some ⟨(-145344), (-47835), 1402, (-31371)⟩)⟩ .empty)))
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by decide +kernel
def g3rl : Staircase := .node g3rll ⟨(-15), 354711, (some ⟨(-179785), (-68467), 0, (-19033)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-15), 354711, (some ⟨(-179785), (-68467), 0, (-19033)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrl : Staircase := (.node (.node (.node .empty ⟨0, 447209, (some ⟨(-133097), (-49056), 116, (-30137)⟩)⟩ .empty) ⟨2, 457434, (some ⟨(-128104), (-48070), 0, (-30289)⟩)⟩ (.node .empty ⟨4, 467125, (some ⟨(-123466), (-47241), 0, (-30524)⟩)⟩ .empty)) ⟨6, 476259, (some ⟨(-118820), (-47224), 0, (-30623)⟩)⟩ (.node (.node .empty ⟨8, 485385, (some ⟨(-113923), (-47961), 0, (-30603)⟩)⟩ .empty) ⟨10, 493938, (some ⟨(-108739), (-49072), 0, (-30525)⟩)⟩ (.node .empty ⟨12, 502468, (some ⟨(-102921), (-51023), 0, (-30321)⟩)⟩ .empty)))
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := (.node (.node (.node .empty ⟨16, 517686, (some ⟨(-89710), (-55783), 274, (-30077)⟩)⟩ .empty) ⟨19, 527871, (some ⟨(-79542), (-54870), (-323), (-29844)⟩)⟩ (.node .empty ⟨22, 537163, (some ⟨(-67293), (-58378), (-2100), (-27738)⟩)⟩ .empty)) ⟨26, 548593, (some ⟨(-52522), (-57687), (-4000), (-26261)⟩)⟩ (.node (.node .empty ⟨30, 558401, (some ⟨(-41268), (-53346), (-4683), (-26536)⟩)⟩ .empty) ⟨35, 569660, (some ⟨(-28367), (-49556), (-6007), (-26112)⟩)⟩ (.node .empty ⟨41, 581453, (some ⟨(-16247), (-45586), (-6911), (-26122)⟩)⟩ .empty)))
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by decide +kernel
def g3rr : Staircase := .node g3rrl ⟨14, 510448, (some ⟨(-97301), (-52898), 1040, (-31166)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨14, 510448, (some ⟨(-97301), (-52898), 1040, (-31166)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-2), 436406, (some ⟨(-139020), (-48854), 685, (-30616)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-2), 436406, (some ⟨(-139020), (-48854), 685, (-30616)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-33), 224664, (some ⟨(-231126), (-54220), 11624, (-17292)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-33), 224664, (some ⟨(-231126), (-54220), 11624, (-17292)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 8 c d
def g4lll : Staircase := (.node (.node (.node (.node .empty ⟨(-96), (-118596), none⟩ .empty) ⟨(-95), (-115898), none⟩ .empty) ⟨(-94), (-113138), none⟩ (.node .empty ⟨(-93), (-110313), none⟩ .empty)) ⟨(-92), (-107422), none⟩ (.node (.node .empty ⟨(-91), (-104462), none⟩ .empty) ⟨(-90), (-101433), none⟩ (.node .empty ⟨(-89), (-98331), none⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-87), (-91905), none⟩ .empty) ⟨(-86), (-88575), none⟩ (.node .empty ⟨(-85), (-85165), none⟩ .empty)) ⟨(-84), (-81672), none⟩ (.node (.node .empty ⟨(-83), (-78095), none⟩ .empty) ⟨(-82), (-74431), none⟩ (.node .empty ⟨(-81), (-70677), none⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-88), (-95156), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-88), (-95156), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-79), (-62890), none⟩ .empty) ⟨(-78), (-58853), none⟩ (.node .empty ⟨(-77), (-54716), none⟩ .empty)) ⟨(-76), (-50477), none⟩ (.node (.node .empty ⟨(-75), (-46132), none⟩ .empty) ⟨(-74), (-41680), none⟩ (.node .empty ⟨(-73), (-37118), none⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-71), (-27649), none⟩ .empty) ⟨(-70), (-22738), none⟩ (.node .empty ⟨(-69), (-17704), none⟩ .empty)) ⟨(-68), (-12545), none⟩ (.node (.node .empty ⟨(-67), (-7257), none⟩ .empty) ⟨(-66), (-1839), none⟩ (.node .empty ⟨(-65), 3714, none⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-72), (-32442), none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-72), (-32442), none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-80), (-66831), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-80), (-66831), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-63), 15235, none⟩ .empty) ⟨(-62), 21209, none⟩ (.node .empty ⟨(-61), 27330, none⟩ .empty)) ⟨(-60), 33600, none⟩ (.node (.node .empty ⟨(-59), 40022, none⟩ .empty) ⟨(-58), 46599, none⟩ (.node .empty ⟨(-57), 53333, none⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-55), 67286, none⟩ .empty) ⟨(-54), 74508, none⟩ (.node .empty ⟨(-47), 78441, (some ⟨(-182361), (-14000), 5237, (-30223)⟩)⟩ .empty)) ⟨(-42), 111257, (some ⟨(-181319), (-18543), 2751, (-28798)⟩)⟩ (.node (.node .empty ⟨(-38), 137691, (some ⟨(-181429), (-19665), 2721, (-30190)⟩)⟩ .empty) ⟨(-35), 158324, (some ⟨(-180742), (-21064), 3053, (-31285)⟩)⟩ (.node .empty ⟨(-32), 178792, (some ⟨(-180502), (-22030), 5014, (-33980)⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-56), 60228, none⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-56), 60228, none⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-27), 212187, (some ⟨(-173233), (-26177), 3472, (-33239)⟩)⟩ .empty) ⟨(-25), 224576, (some ⟨(-170308), (-23001), 3773, (-35280)⟩)⟩ (.node .empty ⟨(-23), 237313, (some ⟨(-167415), (-23807), 3552, (-35434)⟩)⟩ .empty)) ⟨(-21), 249834, (some ⟨(-164379), (-24825), 3370, (-35531)⟩)⟩ (.node (.node .empty ⟨(-19), 262081, (some ⟨(-161158), (-25771), 3194, (-35628)⟩)⟩ .empty) ⟨(-17), 274125, (some ⟨(-157795), (-26543), 3015, (-35743)⟩)⟩ (.node .empty ⟨(-15), 286005, (some ⟨(-154462), (-26750), 2806, (-35934)⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨(-11), 309502, (some ⟨(-148096), (-27616), 2693, (-35975)⟩)⟩ .empty) ⟨(-8), 326528, (some ⟨(-143071), (-29058), 2701, (-35847)⟩)⟩ (.node .empty ⟨(-5), 342524, (some ⟨(-137411), (-31254), 2734, (-35631)⟩)⟩ .empty)) ⟨(-1), 364145, (some ⟨(-128437), (-35093), 2547, (-34992)⟩)⟩ (.node (.node .empty ⟨4, 387416, (some ⟨(-115016), (-40991), 270, (-32012)⟩)⟩ .empty) ⟨11, 420058, (some ⟨(-97650), (-38390), 0, (-32537)⟩)⟩ (.node .empty ⟨22, 459285, (some ⟨(-72939), (-37822), (-1554), (-31592)⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-13), 297792, (some ⟨(-151238), (-27078), 2704, (-36009)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-13), 297792, (some ⟨(-151238), (-27078), 2704, (-36009)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-29), 198791, (some ⟨(-176492), (-25260), 4129, (-33323)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-29), 198791, (some ⟨(-176492), (-25260), 4129, (-33323)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-64), 9404, none⟩ g4r
private theorem g4_point : checker4 ⟨(-64), 9404, none⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box037
