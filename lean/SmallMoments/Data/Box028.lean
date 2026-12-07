module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box028
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-5000),0,14000,17000⟩
def d : ℤ := 24
def c : ℤ := 40970
def checker1 := pointPass box start 0 8 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-384), (-54245), none⟩ .empty) ⟨(-383), (-54228), none⟩ (.node .empty ⟨(-382), (-54212), none⟩ .empty)) ⟨(-381), (-54196), none⟩ (.node (.node .empty ⟨(-380), (-54179), none⟩ .empty) ⟨(-379), (-54162), none⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-377), (-54128), none⟩ .empty) ⟨(-376), (-54111), none⟩ (.node .empty ⟨(-375), (-54094), none⟩ .empty)) ⟨(-374), (-54077), none⟩ (.node (.node .empty ⟨(-373), (-54059), none⟩ .empty) ⟨(-372), (-54041), none⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-378), (-54145), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-378), (-54145), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-370), (-54006), none⟩ .empty) ⟨(-369), (-53988), none⟩ (.node .empty ⟨(-368), (-53969), none⟩ .empty)) ⟨(-367), (-53951), none⟩ (.node (.node .empty ⟨(-366), (-53932), none⟩ .empty) ⟨(-365), (-53914), none⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-363), (-53876), none⟩ .empty) ⟨(-362), (-53857), none⟩ (.node .empty ⟨(-361), (-53837), none⟩ .empty)) ⟨(-360), (-53818), none⟩ (.node (.node .empty ⟨(-359), (-53798), none⟩ .empty) ⟨(-358), (-53778), none⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-364), (-53895), none⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-364), (-53895), none⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-371), (-54024), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-371), (-54024), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-356), (-53738), none⟩ .empty) ⟨(-355), (-53718), none⟩ (.node .empty ⟨(-354), (-53697), none⟩ .empty)) ⟨(-353), (-53677), none⟩ (.node (.node .empty ⟨(-352), (-53656), none⟩ .empty) ⟨(-351), (-53635), none⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-349), (-53592), none⟩ .empty) ⟨(-348), (-53571), none⟩ (.node .empty ⟨(-347), (-53549), none⟩ .empty)) ⟨(-346), (-53527), none⟩ (.node (.node .empty ⟨(-345), (-53505), none⟩ .empty) ⟨(-344), (-53482), none⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-350), (-53613), none⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-350), (-53613), none⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-342), (-53437), none⟩ .empty) ⟨(-341), (-53414), none⟩ (.node .empty ⟨(-340), (-53391), none⟩ .empty)) ⟨(-339), (-53368), none⟩ (.node (.node .empty ⟨(-338), (-53344), none⟩ .empty) ⟨(-337), (-53321), none⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-335), (-53272), none⟩ .empty) ⟨(-334), (-53248), none⟩ .empty) ⟨(-333), (-53223), none⟩ (.node (.node .empty ⟨(-332), (-53199), none⟩ .empty) ⟨(-331), (-53174), none⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-336), (-53297), none⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-336), (-53297), none⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-343), (-53460), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-343), (-53460), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-357), (-53758), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-357), (-53758), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-329), (-53123), none⟩ .empty) ⟨(-328), (-53097), none⟩ (.node .empty ⟨(-327), (-53071), none⟩ .empty)) ⟨(-326), (-53045), none⟩ (.node (.node .empty ⟨(-325), (-53019), none⟩ .empty) ⟨(-324), (-52992), none⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-322), (-52938), none⟩ .empty) ⟨(-321), (-52910), none⟩ (.node .empty ⟨(-320), (-52883), none⟩ .empty)) ⟨(-319), (-52855), none⟩ (.node (.node .empty ⟨(-318), (-52827), none⟩ .empty) ⟨(-317), (-52798), none⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-323), (-52965), none⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-323), (-52965), none⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-315), (-52740), none⟩ .empty) ⟨(-314), (-52711), none⟩ (.node .empty ⟨(-313), (-52681), none⟩ .empty)) ⟨(-312), (-52652), none⟩ (.node (.node .empty ⟨(-311), (-52621), none⟩ .empty) ⟨(-310), (-52591), none⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-308), (-52529), none⟩ .empty) ⟨(-307), (-52498), none⟩ (.node .empty ⟨(-306), (-52466), none⟩ .empty)) ⟨(-305), (-52434), none⟩ (.node (.node .empty ⟨(-304), (-52402), none⟩ .empty) ⟨(-303), (-52370), none⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-309), (-52560), none⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-309), (-52560), none⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-316), (-52769), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-316), (-52769), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-301), (-52304), none⟩ .empty) ⟨(-300), (-52270), none⟩ (.node .empty ⟨(-299), (-52236), none⟩ .empty)) ⟨(-298), (-52202), none⟩ (.node (.node .empty ⟨(-297), (-52167), none⟩ .empty) ⟨(-296), (-52133), none⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-294), (-52062), none⟩ .empty) ⟨(-293), (-52026), none⟩ (.node .empty ⟨(-292), (-51989), none⟩ .empty)) ⟨(-291), (-51953), none⟩ (.node (.node .empty ⟨(-290), (-51916), none⟩ .empty) ⟨(-289), (-51878), none⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-295), (-52097), none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-295), (-52097), none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-287), (-51802), none⟩ .empty) ⟨(-286), (-51763), none⟩ (.node .empty ⟨(-285), (-51724), none⟩ .empty)) ⟨(-284), (-51685), none⟩ (.node (.node .empty ⟨(-283), (-51645), none⟩ .empty) ⟨(-282), (-51605), none⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-280), (-51523), none⟩ .empty) ⟨(-279), (-51481), none⟩ .empty) ⟨(-278), (-51439), none⟩ (.node (.node .empty ⟨(-277), (-51397), none⟩ .empty) ⟨(-276), (-51354), none⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-281), (-51564), none⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-281), (-51564), none⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-288), (-51840), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-288), (-51840), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-302), (-52337), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-302), (-52337), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-330), (-53148), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-330), (-53148), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-274), (-51266), none⟩ .empty) ⟨(-273), (-51222), none⟩ (.node .empty ⟨(-272), (-51177), none⟩ .empty)) ⟨(-271), (-51132), none⟩ (.node (.node .empty ⟨(-270), (-51086), none⟩ .empty) ⟨(-269), (-51040), none⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-267), (-50945), none⟩ .empty) ⟨(-266), (-50898), none⟩ (.node .empty ⟨(-265), (-50849), none⟩ .empty)) ⟨(-264), (-50800), none⟩ (.node (.node .empty ⟨(-263), (-50751), none⟩ .empty) ⟨(-262), (-50700), none⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-268), (-50993), none⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-268), (-50993), none⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-260), (-50599), none⟩ .empty) ⟨(-259), (-50547), none⟩ (.node .empty ⟨(-258), (-50494), none⟩ .empty)) ⟨(-257), (-50441), none⟩ (.node (.node .empty ⟨(-256), (-50388), none⟩ .empty) ⟨(-255), (-50333), none⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-253), (-50223), none⟩ .empty) ⟨(-252), (-50166), none⟩ (.node .empty ⟨(-251), (-50110), none⟩ .empty)) ⟨(-250), (-50052), none⟩ (.node (.node .empty ⟨(-249), (-49994), none⟩ .empty) ⟨(-248), (-49935), none⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-254), (-50278), none⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-254), (-50278), none⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-261), (-50650), none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-261), (-50650), none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨(-246), (-49815), none⟩ .empty) ⟨(-245), (-49754), none⟩ (.node .empty ⟨(-244), (-49692), none⟩ .empty)) ⟨(-96), (-49675), (some ⟨979, (-23505), (-1170), (-23805)⟩)⟩ (.node (.node .empty ⟨(-88), (-46964), (some ⟨1886, (-30176), (-2265), (-18807)⟩)⟩ .empty) ⟨(-83), (-44601), (some ⟨2577, (-35406), (-3171), (-14579)⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨(-76), (-39937), (some ⟨4103, (-43821), (-5331), (-7217)⟩)⟩ .empty) ⟨(-74), (-38209), (some ⟨4510, (-48172), (-5860), (-3865)⟩)⟩ (.node .empty ⟨(-72), (-36231), (some ⟨4974, (-53125), (-6463), (-51)⟩)⟩ .empty)) ⟨(-70), (-33971), (some ⟨6619, (-51148), (-9078), 0⟩)⟩ (.node (.node .empty ⟨(-68), (-31267), (some ⟨8087, (-48543), (-11843), 0⟩)⟩ .empty) ⟨(-66), (-28070), (some ⟨9309, (-45415), (-14764), 0⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-79), (-42167), (some ⟨3343, (-40119), (-4232), (-10573)⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-79), (-42167), (some ⟨3343, (-40119), (-4232), (-10573)⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨(-62), (-19851), (some ⟨11216, (-37829), (-21334), 0⟩)⟩ .empty) ⟨(-60), (-14645), (some ⟨11364, (-32826), (-24809), 0⟩)⟩ (.node .empty ⟨(-59), (-11714), (some ⟨11106, (-29961), (-26569), 0⟩)⟩ .empty)) ⟨(-58), (-8553), (some ⟨10712, (-26916), (-28388), 0⟩)⟩ (.node (.node .empty ⟨(-57), (-5135), (some ⟨10082, (-23633), (-30233), 0⟩)⟩ .empty) ⟨(-56), (-1436), (some ⟨9164, (-20091), (-32092), 0⟩)⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨(-54), 6842, (some ⟨7386, (-14475), (-35960), 1061⟩)⟩ .empty) ⟨(-53), 11451, (some ⟨7831, (-15346), (-38126), 3592⟩)⟩ .empty) ⟨(-52), 16400, (some ⟨6273, (-11580), (-40254), 4008⟩)⟩ (.node (.node .empty ⟨(-51), 21729, (some ⟨5536, (-10024), (-42581), 5679⟩)⟩ .empty) ⟨(-50), 27465, (some ⟨4935, (-8615), (-45127), 7579⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨(-55), 2550, (some ⟨8736, (-18233), (-34023), 914⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨(-55), 2550, (some ⟨8736, (-18233), (-34023), 914⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-64), (-24297), (some ⟨10612, (-42145), (-18049), 0⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-64), (-24297), (some ⟨10612, (-42145), (-18049), 0⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-247), (-49875), none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-247), (-49875), none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨(-48), 40313, (some ⟨1679, (-2643), (-50366), 10392⟩)⟩ .empty) ⟨(-47), 47516, (some ⟨495, (-743), (-53377), 12680⟩)⟩ (.node .empty ⟨(-46), 55337, (some ⟨0, 0, (-56809), 15839⟩)⟩ .empty)) ⟨(-45), 63856, (some ⟨0, 0, (-60681), 19711⟩)⟩ (.node (.node .empty ⟨(-44), 73162, (some ⟨0, 0, (-64914), 23944⟩)⟩ .empty) ⟨(-43), 83359, (some ⟨0, 0, (-69549), 28579⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨(-41), 106860, (some ⟨0, 0, (-80231), 39261⟩)⟩ .empty) ⟨(-40), 120431, (some ⟨0, 0, (-86400), 45430⟩)⟩ (.node .empty ⟨(-39), 135431, (some ⟨0, 0, (-93218), 52248⟩)⟩ .empty)) ⟨(-38), 152052, (some ⟨0, 0, (-100773), 59803⟩)⟩ (.node (.node .empty ⟨(-37), 168498, (some ⟨(-134897), 104437, (-40970), 0⟩)⟩ .empty) ⟨(-36), 181548, (some ⟨(-148673), 111505, (-40970), 0⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨(-42), 94551, (some ⟨0, 0, (-74636), 33666⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨(-42), 94551, (some ⟨0, 0, (-74636), 33666⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨(-34), 208693, none⟩ .empty) ⟨(-33), 219399, none⟩ (.node .empty ⟨(-32), 230642, none⟩ .empty)) ⟨(-31), 242447, none⟩ (.node (.node .empty ⟨(-30), 254838, none⟩ .empty) ⟨(-29), 267837, none⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨(-27), 295746, none⟩ .empty) ⟨(-26), 310694, none⟩ (.node .empty ⟨(-25), 326323, none⟩ .empty)) ⟨(-24), 342642, none⟩ (.node (.node .empty ⟨(-23), 359656, none⟩ .empty) ⟨(-22), 377359, none⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨(-28), 281466, none⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨(-28), 281466, none⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨(-35), 198500, none⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-35), 198500, none⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨(-20), 414774, none⟩ .empty) ⟨(-19), 428180, (some ⟨(-489558), 42186, 40970, 0⟩)⟩ (.node .empty ⟨(-18), 442047, (some ⟨(-488136), 0, 45763, 4793⟩)⟩ .empty)) ⟨(-17), 455368, (some ⟨(-496552), 0, 45141, 4171⟩)⟩ (.node (.node .empty ⟨(-16), 465734, (some ⟨(-489013), (-122253), 67652, 36870⟩)⟩ .empty) ⟨(-15), 474953, (some ⟨(-484352), (-198930), 79391, 61486⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨(-13), 490430, (some ⟨(-481488), (-213626), 76968, 62562⟩)⟩ .empty) ⟨(-12), 498060, (some ⟨(-473818), (-238855), 76661, 69613⟩)⟩ (.node .empty ⟨(-10), 512632, (some ⟨(-463386), (-285479), 76742, 85421⟩)⟩ .empty)) ⟨(-8), 526962, (some ⟨(-444799), (-320155), 71805, 95412⟩)⟩ (.node (.node .empty ⟨(-6), 541596, (some ⟨(-425635), (-349296), 65828, 103944⟩)⟩ .empty) ⟨(-4), 557008, (some ⟨(-405551), (-376163), 59134, 112205⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨(-14), 482529, (some ⟨(-484308), (-201144), 77766, 60231⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨(-14), 482529, (some ⟨(-484308), (-201144), 77766, 60231⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨0, 591957, (some ⟨(-351220), (-411184), 40115, 119492⟩)⟩ .empty) ⟨2, 612088, (some ⟨(-316044), (-422104), 28302, 120608⟩)⟩ (.node .empty ⟨4, 633630, (some ⟨(-273944), (-413481), 15502, 112205⟩)⟩ .empty)) ⟨6, 655741, (some ⟨(-225108), (-391113), 2443, 99031⟩)⟩ (.node (.node .empty ⟨7, 666891, (some ⟨(-212337), (-383989), 0, 93898⟩)⟩ .empty) ⟨8, 678678, (some ⟨(-205802), (-372966), 0, 86063⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨10, 703110, (some ⟨(-155439), (-307068), (-7403), 55801⟩)⟩ .empty) ⟨11, 713230, (some ⟨(-112553), (-238825), (-11512), 29541⟩)⟩ .empty) ⟨12, 721116, (some ⟨(-70873), (-171252), (-13489), 6852⟩)⟩ (.node (.node .empty ⟨13, 727063, (some ⟨(-52830), (-147777), (-14227), 0⟩)⟩ .empty) ⟨14, 732665, (some ⟨(-41837), (-143690), (-15999), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨9, 691101, (some ⟨(-199705), (-362711), 0, 78965⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨9, 691101, (some ⟨(-199705), (-362711), 0, 78965⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨(-2), 573656, (some ⟨(-384723), (-402046), 51929, 120608⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨(-2), 573656, (some ⟨(-384723), (-402046), 51929, 120608⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-21), 395740, none⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-21), 395740, none⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-49), 33640, (some ⟨3228, (-5343), (-47646), 8742⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-49), 33640, (some ⟨3228, (-5343), (-47646), 8742⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-275), (-51310), none⟩ g1r
private theorem g1_point : checker1 ⟨(-275), (-51310), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 8 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-288), (-103757), none⟩ .empty) ⟨(-287), (-103681), none⟩ .empty) ⟨(-286), (-103605), none⟩ (.node (.node .empty ⟨(-285), (-103528), none⟩ .empty) ⟨(-284), (-103450), none⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-282), (-103292), none⟩ .empty) ⟨(-281), (-103212), none⟩ .empty) ⟨(-280), (-103131), none⟩ (.node .empty ⟨(-279), (-103049), none⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-283), (-103371), none⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-283), (-103371), none⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-277), (-102882), none⟩ .empty) ⟨(-276), (-102797), none⟩ .empty) ⟨(-275), (-102712), none⟩ (.node .empty ⟨(-274), (-102625), none⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-272), (-102450), none⟩ .empty) ⟨(-271), (-102360), none⟩ .empty) ⟨(-270), (-102270), none⟩ (.node .empty ⟨(-269), (-102179), none⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-273), (-102538), none⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-273), (-102538), none⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-278), (-102966), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-278), (-102966), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-267), (-101993), none⟩ .empty) ⟨(-266), (-101899), none⟩ .empty) ⟨(-265), (-101804), none⟩ (.node (.node .empty ⟨(-264), (-101707), none⟩ .empty) ⟨(-263), (-101610), none⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-261), (-101412), none⟩ .empty) ⟨(-260), (-101311), none⟩ .empty) ⟨(-259), (-101209), none⟩ (.node .empty ⟨(-258), (-101106), none⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-262), (-101511), none⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-262), (-101511), none⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-256), (-100896), none⟩ .empty) ⟨(-255), (-100789), none⟩ .empty) ⟨(-254), (-100681), none⟩ (.node .empty ⟨(-253), (-100572), none⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-251), (-100350), none⟩ .empty) ⟨(-250), (-100237), none⟩ .empty) ⟨(-249), (-100122), none⟩ (.node .empty ⟨(-248), (-100007), none⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-252), (-100462), none⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-252), (-100462), none⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-257), (-101001), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-257), (-101001), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-268), (-102087), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-268), (-102087), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-246), (-99771), none⟩ .empty) ⟨(-245), (-99651), none⟩ .empty) ⟨(-244), (-99530), none⟩ (.node (.node .empty ⟨(-243), (-99407), none⟩ .empty) ⟨(-242), (-99282), none⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-240), (-99029), none⟩ .empty) ⟨(-239), (-98900), none⟩ .empty) ⟨(-238), (-98770), none⟩ (.node .empty ⟨(-237), (-98638), none⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-241), (-99157), none⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-241), (-99157), none⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-235), (-98368), none⟩ .empty) ⟨(-234), (-98231), none⟩ .empty) ⟨(-233), (-98092), none⟩ (.node .empty ⟨(-232), (-97952), none⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-230), (-97665), none⟩ .empty) ⟨(-229), (-97519), none⟩ .empty) ⟨(-228), (-97371), none⟩ (.node .empty ⟨(-227), (-97222), none⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-231), (-97809), none⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-231), (-97809), none⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-236), (-98504), none⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-236), (-98504), none⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-119), (-97011), (some ⟨1417, (-21904), (-1711), (-24831)⟩)⟩ .empty) ⟨(-103), (-94183), (some ⟨(-804), (-11563), (-3499), (-29315)⟩)⟩ .empty) ⟨(-95), (-86743), (some ⟨(-2607), (-9614), (-6185), (-27507)⟩)⟩ (.node .empty ⟨(-91), (-81624), (some ⟨(-4331), (-6870), (-8028), (-26918)⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-86), (-73893), (some ⟨(-7655), (-2834), (-10789), (-25740)⟩)⟩ .empty) ⟨(-84), (-70399), (some ⟨(-9328), (-922), (-12197), (-25186)⟩)⟩ .empty) ⟨(-82), (-66115), (some ⟨(-11758), 2501, (-13629), (-25213)⟩)⟩ (.node .empty ⟨(-80), (-61261), (some ⟨(-14521), 5954, (-15217), (-25102)⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-88), (-77206), (some ⟨(-5996), (-6119), (-9470), (-25422)⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-88), (-77206), (some ⟨(-5996), (-6119), (-9470), (-25422)⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-76), (-48335), (some ⟨(-19957), 9176, (-19238), (-21732)⟩)⟩ .empty) ⟨(-74), (-39640), (some ⟨(-22771), 9876, (-22025), (-18945)⟩)⟩ .empty) ⟨(-72), (-29187), (some ⟨(-40622), 22143, (-16849), (-24121)⟩)⟩ (.node .empty ⟨(-70), (-19670), (some ⟨(-51514), 29261, (-15416), (-25554)⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-66), (-3030), (some ⟨(-81741), 46917, (-8009), (-32961)⟩)⟩ .empty) ⟨(-64), 6568, (some ⟨(-91057), 52219, (-7639), (-33331)⟩)⟩ .empty) ⟨(-62), 16797, (some ⟨(-101291), 57591, (-7180), (-33790)⟩)⟩ (.node .empty ⟨(-60), 27992, (some ⟨(-112518), 64154, (-6326), (-34644)⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-68), (-12422), (some ⟨(-73237), 42040, (-8242), (-32728)⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-68), (-12422), (some ⟨(-73237), 42040, (-8242), (-32728)⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-78), (-55315), (some ⟨(-17777), 8723, (-16767), (-24203)⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-78), (-55315), (some ⟨(-17777), 8723, (-16767), (-24203)⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-226), (-97070), none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-226), (-97070), none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-247), (-99889), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-247), (-99889), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-56), 52404, (some ⟨(-138481), 78090, (-3773), (-37197)⟩)⟩ .empty) ⟨(-54), 64526, (some ⟨(-156496), 87876, 0, (-40970)⟩)⟩ .empty) ⟨(-52), 78313, (some ⟨(-170060), 90040, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-50), 93797, (some ⟨(-184550), 91416, 0, (-40970)⟩)⟩ .empty) ⟨(-49), 101646, (some ⟨(-192168), 91416, 0, (-40970)⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-47), 118295, (some ⟨(-207404), 91416, 0, (-40970)⟩)⟩ .empty) ⟨(-46), 127095, (some ⟨(-215023), 91416, 0, (-40970)⟩)⟩ .empty) ⟨(-45), 136213, (some ⟨(-222641), 91416, 0, (-40970)⟩)⟩ (.node .empty ⟨(-44), 145648, (some ⟨(-230259), 91416, 0, (-40970)⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-48), 109811, (some ⟨(-199786), 91416, 0, (-40970)⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-48), 109811, (some ⟨(-199786), 91416, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-42), 165471, (some ⟨(-245495), 91416, 0, (-40970)⟩)⟩ .empty) ⟨(-41), 174919, (some ⟨(-260082), 45395, 14018, (-26952)⟩)⟩ .empty) ⟨(-40), 184027, (some ⟨(-268145), 37851, 16731, (-24239)⟩)⟩ (.node .empty ⟨(-39), 192777, (some ⟨(-276618), 25221, 20878, (-20092)⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-37), 209142, (some ⟨(-294119), (-31053), 36618, (-1764)⟩)⟩ .empty) ⟨(-36), 216255, (some ⟨(-297076), (-34665), 36657, (-1424)⟩)⟩ .empty) ⟨(-35), 223611, (some ⟨(-298837), (-36397), 35666, (-2270)⟩)⟩ (.node .empty ⟨(-34), 230887, (some ⟨(-303089), (-39435), 36361, (-1322)⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-38), 201495, (some ⟨(-286398), 0, 28707, (-12263)⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-38), 201495, (some ⟨(-286398), 0, 28707, (-12263)⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-43), 155401, (some ⟨(-237877), 91416, 0, (-40970)⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-43), 155401, (some ⟨(-237877), 91416, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨(-32), 246280, (some ⟨(-310416), (-45424), 37185, 1⟩)⟩ .empty) ⟨(-31), 253677, (some ⟨(-312875), (-48083), 36963, 0⟩)⟩ .empty) ⟨(-30), 261177, (some ⟨(-314537), (-50508), 36340, (-421)⟩)⟩ (.node (.node .empty ⟨(-29), 268088, (some ⟨(-317285), (-53718), 36494, 1⟩)⟩ .empty) ⟨(-28), 275692, (some ⟨(-319170), (-56686), 36246, 0⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨(-26), 293195, (some ⟨(-322272), (-62985), 35721, 0⟩)⟩ .empty) ⟨(-25), 302171, (some ⟨(-323416), (-66311), 35444, 0⟩)⟩ .empty) ⟨(-24), 311252, (some ⟨(-324296), (-69786), 35154, 0⟩)⟩ (.node .empty ⟨(-23), 320477, (some ⟨(-324835), (-73384), 34855, 1⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨(-27), 284364, (some ⟨(-320853), (-59781), 35988, 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-27), 284364, (some ⟨(-320853), (-59781), 35988, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨(-21), 339210, (some ⟨(-324896), (-81051), 34216, 1⟩)⟩ .empty) ⟨(-20), 348473, (some ⟨(-323777), (-85047), 33541, 1⟩)⟩ .empty) ⟨(-19), 357638, (some ⟨(-321400), (-88210), 32372, (-592)⟩)⟩ (.node .empty ⟨(-18), 367019, (some ⟨(-317478), (-90372), 30676, (-1846)⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨(-16), 386052, (some ⟨(-309341), (-95481), 27838, (-3663)⟩)⟩ .empty) ⟨(-15), 395614, (some ⟨(-305071), (-98488), 26650, (-4260)⟩)⟩ .empty) ⟨(-14), 405021, (some ⟨(-300584), (-101545), 25538, (-4770)⟩)⟩ (.node .empty ⟨(-13), 414332, (some ⟨(-295814), (-104707), 24496, (-5185)⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨(-17), 376508, (some ⟨(-313479), (-92816), 29175, (-2856)⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨(-17), 376508, (some ⟨(-313479), (-92816), 29175, (-2856)⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨(-22), 329804, (some ⟨(-325042), (-77135), 34542, 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-22), 329804, (some ⟨(-325042), (-77135), 34542, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-33), 238700, (some ⟨(-307245), (-42589), 37046, (-374)⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-33), 238700, (some ⟨(-307245), (-42589), 37046, (-374)⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨(-11), 432681, (some ⟨(-285054), (-111636), 22338, (-5440)⟩)⟩ .empty) ⟨(-10), 441678, (some ⟨(-279084), (-115324), 21224, (-5336)⟩)⟩ .empty) ⟨(-9), 450522, (some ⟨(-272735), (-119129), 20094, (-5107)⟩)⟩ (.node (.node .empty ⟨(-8), 459198, (some ⟨(-265985), (-123036), 18928, (-4756)⟩)⟩ .empty) ⟨(-7), 467718, (some ⟨(-258819), (-127044), 17711, (-4275)⟩)⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨(-5), 484542, (some ⟨(-243186), (-135354), 15048, (-2881)⟩)⟩ .empty) ⟨(-4), 492671, (some ⟨(-234691), (-139654), 13557, (-1936)⟩)⟩ .empty) ⟨(-3), 500622, (some ⟨(-225727), (-144047), 11923, (-797)⟩)⟩ (.node .empty ⟨(-2), 507894, (some ⟨(-216362), (-147213), 10154, 0⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨(-6), 476227, (some ⟨(-251224), (-131151), 16424, (-3655)⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨(-6), 476227, (some ⟨(-251224), (-131151), 16424, (-3655)⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨0, 522490, (some ⟨(-197510), (-148735), 6637, 0⟩)⟩ .empty) ⟨1, 529748, (some ⟨(-188350), (-148064), 5004, (-430)⟩)⟩ .empty) ⟨2, 536834, (some ⟨(-179597), (-146394), 3544, (-1205)⟩)⟩ (.node .empty ⟨3, 543697, (some ⟨(-170656), (-145842), 1968, (-1356)⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨5, 557259, (some ⟨(-155283), (-138727), 0, (-4285)⟩)⟩ .empty) ⟨6, 564205, (some ⟨(-149944), (-131159), 0, (-7596)⟩)⟩ .empty) ⟨7, 570993, (some ⟨(-144380), (-127203), 0, (-8828)⟩)⟩ (.node .empty ⟨8, 577400, (some ⟨(-138315), (-127203), 0, (-7780)⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨4, 550629, (some ⟨(-161727), (-145207), 386, (-1427)⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨4, 550629, (some ⟨(-161727), (-145207), 386, (-1427)⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨(-1), 515079, (some ⟨(-206939), (-148140), 8393, 0⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-1), 515079, (some ⟨(-206939), (-148140), 8393, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨10, 589311, (some ⟨(-126869), (-129407), 0, (-4432)⟩)⟩ .empty) ⟨11, 594891, (some ⟨(-121735), (-130700), 0, (-2716)⟩)⟩ .empty) ⟨12, 600225, (some ⟨(-116776), (-133590), 0, 0⟩)⟩ (.node .empty ⟨13, 605470, (some ⟨(-112774), (-132701), 0, 0⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨15, 615842, (some ⟨(-105346), (-131415), 0, 0⟩)⟩ .empty) ⟨16, 620762, (some ⟨(-101998), (-131274), (-11), 0⟩)⟩ .empty) ⟨17, 625754, (some ⟨(-96026), (-131491), (-1244), 0⟩)⟩ (.node .empty ⟨18, 630732, (some ⟨(-90025), (-131636), (-2486), 0⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨14, 610686, (some ⟨(-108952), (-131956), 0, 0⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨14, 610686, (some ⟨(-108952), (-131956), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨20, 640654, (some ⟨(-77842), (-131632), (-5035), 0⟩)⟩ .empty) ⟨21, 645744, (some ⟨(-70304), (-131175), (-6915), 0⟩)⟩ .empty) ⟨22, 652491, (some ⟨(-57316), (-111417), (-10632), (-10574)⟩)⟩ (.node .empty ⟨23, 656909, (some ⟨(-52223), (-111894), (-11373), (-9860)⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨25, 665529, (some ⟨(-43008), (-112510), (-12522), (-8800)⟩)⟩ .empty) ⟨26, 669749, (some ⟨(-38919), (-112651), (-12906), (-8478)⟩)⟩ .empty) ⟨27, 675501, (some ⟨(-31982), (-103024), (-12396), (-10737)⟩)⟩ (.node .empty ⟨28, 679667, (some ⟨(-27738), (-99879), (-12315), (-11430)⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨24, 661271, (some ⟨(-47148), (-112432), (-12143), (-9106)⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨24, 661271, (some ⟨(-47148), (-112432), (-12143), (-9106)⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨19, 635708, (some ⟨(-83939), (-131682), (-3762), 0⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨19, 635708, (some ⟨(-83939), (-131682), (-3762), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨9, 583482, (some ⟨(-132319), (-128604), 0, (-5896)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨9, 583482, (some ⟨(-132319), (-128604), 0, (-5896)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-12), 423549, (some ⟨(-290658), (-108060), 23449, (-5426)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-12), 423549, (some ⟨(-290658), (-108060), 23449, (-5426)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-58), 39888, (some ⟨(-124892), 71240, (-5150), (-35820)⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-58), 39888, (some ⟨(-124892), 71240, (-5150), (-35820)⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 8 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-192), (-136253), none⟩ .empty) ⟨(-191), (-135894), none⟩ .empty) ⟨(-190), (-135529), none⟩ (.node .empty ⟨(-189), (-135159), none⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-187), (-134403), none⟩ .empty) ⟨(-186), (-134016), none⟩ .empty) ⟨(-185), (-133623), none⟩ (.node .empty ⟨(-184), (-133225), none⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-188), (-134784), none⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-188), (-134784), none⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllr : Staircase := (.node (.node (.node (.node .empty ⟨(-182), (-132409), none⟩ .empty) ⟨(-181), (-131991), none⟩ .empty) ⟨(-180), (-131567), none⟩ (.node .empty ⟨(-179), (-131137), none⟩ .empty)) ⟨(-178), (-130699), none⟩ (.node (.node .empty ⟨(-177), (-130255), none⟩ .empty) ⟨(-176), (-129803), none⟩ (.node .empty ⟨(-175), (-129345), none⟩ .empty)))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-183), (-132820), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-183), (-132820), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-173), (-128405), none⟩ .empty) ⟨(-172), (-127924), none⟩ .empty) ⟨(-171), (-127435), none⟩ (.node .empty ⟨(-170), (-126938), none⟩ .empty)) ⟨(-169), (-126433), none⟩ (.node (.node .empty ⟨(-168), (-125920), none⟩ .empty) ⟨(-167), (-125398), none⟩ (.node .empty ⟨(-166), (-124867), none⟩ .empty)))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-164), (-123778), none⟩ .empty) ⟨(-163), (-123220), none⟩ .empty) ⟨(-162), (-122653), none⟩ (.node .empty ⟨(-161), (-122075), none⟩ .empty)) ⟨(-160), (-121488), none⟩ (.node (.node .empty ⟨(-159), (-120891), none⟩ .empty) ⟨(-158), (-120283), none⟩ (.node .empty ⟨(-157), (-119664), none⟩ .empty)))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-165), (-124327), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-165), (-124327), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-174), (-128879), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-174), (-128879), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-155), (-118394), none⟩ .empty) ⟨(-154), (-117742), none⟩ .empty) ⟨(-153), (-117079), none⟩ (.node .empty ⟨(-152), (-116403), none⟩ .empty)) ⟨(-151), (-115716), none⟩ (.node (.node .empty ⟨(-150), (-115016), none⟩ .empty) ⟨(-149), (-114303), none⟩ (.node .empty ⟨(-148), (-113577), none⟩ .empty)))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-146), (-112084), none⟩ .empty) ⟨(-145), (-111317), none⟩ .empty) ⟨(-144), (-110535), none⟩ (.node .empty ⟨(-143), (-109739), none⟩ .empty)) ⟨(-142), (-108927), none⟩ (.node (.node .empty ⟨(-96), (-108221), (some ⟨(-32055), 18687, (-4033), (-36937)⟩)⟩ .empty) ⟨(-88), (-89563), (some ⟨(-49900), 25628, (-4070), (-36900)⟩)⟩ (.node .empty ⟨(-83), (-74005), (some ⟨(-64112), 30153, (-3924), (-37046)⟩)⟩ .empty)))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-147), (-112837), none⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-147), (-112837), none⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-76), (-49766), (some ⟨(-91333), 43698, 0, (-40970)⟩)⟩ .empty) ⟨(-73), (-37373), (some ⟨(-102114), 43986, 0, (-40970)⟩)⟩ .empty) ⟨(-70), (-23921), (some ⟨(-113110), 43986, 0, (-40970)⟩)⟩ (.node .empty ⟨(-67), (-9095), (some ⟨(-124107), 43986, 0, (-40970)⟩)⟩ .empty)) ⟨(-65), 1553, (some ⟨(-131438), 43986, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-63), 12811, (some ⟨(-138769), 43986, 0, (-40970)⟩)⟩ .empty) ⟨(-61), 23022, (some ⟨(-148058), 36287, 2823, (-38147)⟩)⟩ (.node .empty ⟨(-59), 33493, (some ⟨(-157930), 16437, 8900, (-32070)⟩)⟩ .empty)))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-57), 43612, (some ⟨(-163862), 15221, 9222, (-31748)⟩)⟩ .empty) ⟨(-56), 49245, (some ⟨(-165839), 14942, 8761, (-32209)⟩)⟩ .empty) ⟨(-55), 55949, (some ⟨(-168679), 14293, 8882, (-32088)⟩)⟩ (.node .empty ⟨(-54), 62657, (some ⟨(-171431), 13636, 8969, (-32001)⟩)⟩ .empty)) ⟨(-53), 69371, (some ⟨(-174091), 12983, 9022, (-31948)⟩)⟩ (.node (.node .empty ⟨(-52), 75845, (some ⟨(-176300), 12482, 8829, (-32141)⟩)⟩ .empty) ⟨(-51), 82041, (some ⟨(-177951), 12200, 8349, (-32621)⟩)⟩ (.node .empty ⟨(-50), 88379, (some ⟨(-179583), 11904, 7920, (-33050)⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-58), 38262, (some ⟨(-160905), 15844, 9060, (-31910)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-58), 38262, (some ⟨(-160905), 15844, 9060, (-31910)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-79), (-60425), (some ⟨(-76742), 33963, (-3649), (-37321)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-79), (-60425), (some ⟨(-76742), 33963, (-3649), (-37321)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-156), (-119035), none⟩ g3lr
private theorem g3l_point : checker3 ⟨(-156), (-119035), none⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-48), 101446, (some ⟨(-182797), 11263, 7206, (-33764)⟩)⟩ .empty) ⟨(-47), 108155, (some ⟨(-184370), 10917, 6904, (-34066)⟩)⟩ .empty) ⟨(-46), 114969, (some ⟨(-185915), 10554, 6632, (-34338)⟩)⟩ (.node .empty ⟨(-45), 121884, (some ⟨(-187431), 10172, 6387, (-34583)⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-43), 136004, (some ⟨(-190375), 9350, 5968, (-35002)⟩)⟩ .empty) ⟨(-42), 143198, (some ⟨(-191798), 8908, 5790, (-35180)⟩)⟩ .empty) ⟨(-41), 150546, (some ⟨(-193809), 7986, 5988, (-34982)⟩)⟩ (.node .empty ⟨(-40), 157872, (some ⟨(-195285), 7359, 5914, (-35056)⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-44), 128896, (some ⟨(-188916), 9769, 6166, (-34804)⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-44), 128896, (some ⟨(-188916), 9769, 6166, (-34804)⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-38), 172495, (some ⟨(-199219), 4989, 6458, (-34512)⟩)⟩ .empty) ⟨(-37), 179165, (some ⟨(-203099), 1811, 7902, (-33068)⟩)⟩ .empty) ⟨(-36), 186021, (some ⟨(-206311), (-1344), 8949, (-31909)⟩)⟩ (.node .empty ⟨(-35), 193422, (some ⟨(-207525), (-2799), 8908, (-31828)⟩)⟩ .empty)) ⟨(-34), 200994, (some ⟨(-209146), (-4994), 9177, (-31376)⟩)⟩ (.node (.node .empty ⟨(-33), 208585, (some ⟨(-209747), (-6152), 8946, (-31511)⟩)⟩ .empty) ⟨(-32), 216297, (some ⟨(-210986), (-8406), 9160, (-31109)⟩)⟩ (.node .empty ⟨(-31), 223938, (some ⟨(-211248), (-9530), 8896, (-31279)⟩)⟩ .empty)))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-39), 165269, (some ⟨(-196500), 6860, 5733, (-35237)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-39), 165269, (some ⟨(-196500), 6860, 5733, (-35237)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-29), 239360, (some ⟨(-211655), (-12270), 8557, (-31390)⟩)⟩ .empty) ⟨(-28), 247112, (some ⟨(-211863), (-14090), 8528, (-31267)⟩)⟩ .empty) ⟨(-27), 254889, (some ⟨(-211929), (-15946), 8497, (-31144)⟩)⟩ (.node .empty ⟨(-26), 262652, (some ⟨(-211779), (-17672), 8421, (-31076)⟩)⟩ .empty)) ⟨(-25), 270363, (some ⟨(-211224), (-18838), 8190, (-31210)⟩)⟩ (.node (.node .empty ⟨(-24), 278097, (some ⟨(-210773), (-20619), 8122, (-31129)⟩)⟩ .empty) ⟨(-23), 285778, (some ⟨(-209974), (-21862), 7921, (-31227)⟩)⟩ (.node .empty ⟨(-22), 293452, (some ⟨(-209302), (-24199), 7965, (-30988)⟩)⟩ .empty)))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-20), 308654, (some ⟨(-207027), (-26898), 7619, (-31109)⟩)⟩ .empty) ⟨(-19), 316175, (some ⟨(-205612), (-27400), 7299, (-31387)⟩)⟩ .empty) ⟨(-18), 323628, (some ⟨(-204117), (-27556), 6940, (-31733)⟩)⟩ (.node .empty ⟨(-17), 331055, (some ⟨(-202610), (-27733), 6613, (-32045)⟩)⟩ .empty)) ⟨(-16), 338484, (some ⟨(-201097), (-27937), 6315, (-32326)⟩)⟩ (.node (.node .empty ⟨(-15), 346072, (some ⟨(-199570), (-28167), 6042, (-32580)⟩)⟩ .empty) ⟨(-14), 353562, (some ⟨(-198007), (-28780), 5842, (-32729)⟩)⟩ (.node .empty ⟨(-13), 360799, (some ⟨(-196233), (-30715), 5829, (-32581)⟩)⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-21), 301049, (some ⟨(-208026), (-24409), 7557, (-31378)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-21), 301049, (some ⟨(-208026), (-24409), 7557, (-31378)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-30), 231647, (some ⟨(-211555), (-10954), 8745, (-31312)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-30), 231647, (some ⟨(-211555), (-10954), 8745, (-31312)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node (.node .empty ⟨(-11), 374320, (some ⟨(-195256), (-37384), 8114, (-29740)⟩)⟩ .empty) ⟨(-10), 381228, (some ⟨(-193012), (-37373), 7563, (-30292)⟩)⟩ .empty) ⟨(-9), 388048, (some ⟨(-196670), (-40606), 10771, (-26815)⟩)⟩ (.node .empty ⟨(-8), 394628, (some ⟨(-199643), (-43695), 13386, (-23942)⟩)⟩ .empty)) ⟨(-7), 401109, (some ⟨(-196975), (-43813), 12347, (-24971)⟩)⟩ (.node (.node .empty ⟨(-6), 407666, (some ⟨(-195758), (-45034), 12238, (-24979)⟩)⟩ .empty) ⟨(-5), 414228, (some ⟨(-192467), (-44842), 11064, (-26169)⟩)⟩ (.node .empty ⟨(-4), 420855, (some ⟨(-189197), (-44705), 10026, (-27218)⟩)⟩ .empty)))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-2), 434086, (some ⟨(-183984), (-45796), 8922, (-28231)⟩)⟩ .empty) ⟨(-1), 440646, (some ⟨(-180959), (-46122), 8276, (-28776)⟩)⟩ .empty) ⟨0, 447058, (some ⟨(-179463), (-48556), 8421, (-28195)⟩)⟩ (.node .empty ⟨1, 453473, (some ⟨(-176418), (-49173), 7902, (-28547)⟩)⟩ .empty)) ⟨2, 459710, (some ⟨(-174540), (-51847), 8017, (-27948)⟩)⟩ (.node (.node .empty ⟨3, 465928, (some ⟨(-171358), (-52694), 7579, (-28178)⟩)⟩ .empty) ⟨4, 471897, (some ⟨(-169345), (-56343), 7836, (-27271)⟩)⟩ (.node .empty ⟨5, 477757, (some ⟨(-166652), (-59497), 7888, (-26637)⟩)⟩ .empty)))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨(-3), 427496, (some ⟨(-187036), (-45644), 9658, (-27508)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨(-3), 427496, (some ⟨(-187036), (-45644), 9658, (-27508)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node (.node .empty ⟨7, 489311, (some ⟨(-158789), (-60105), 6795, (-27465)⟩)⟩ .empty) ⟨8, 494912, (some ⟨(-154855), (-60935), 6320, (-27585)⟩)⟩ .empty) ⟨10, 505350, (some ⟨(-146985), (-66833), 5772, (-26180)⟩)⟩ (.node .empty ⟨12, 515399, (some ⟨(-137910), (-70096), 4768, (-25620)⟩)⟩ .empty)) ⟨14, 524656, (some ⟨(-127702), (-75511), 3591, (-24053)⟩)⟩ (.node (.node .empty ⟨16, 533519, (some ⟨(-117046), (-78522), 2132, (-23134)⟩)⟩ .empty) ⟨18, 542012, (some ⟨(-106352), (-80096), 564, (-22522)⟩)⟩ (.node .empty ⟨20, 550373, (some ⟨(-97986), (-79008), 0, (-22380)⟩)⟩ .empty)))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node (.node .empty ⟨24, 566435, (some ⟨(-83096), (-79956), 0, (-19404)⟩)⟩ .empty) ⟨26, 574178, (some ⟨(-76208), (-79159), (-81), (-18696)⟩)⟩ .empty) ⟨28, 581618, (some ⟨(-69014), (-78094), (-685), (-18511)⟩)⟩ (.node .empty ⟨30, 588686, (some ⟨(-60287), (-75175), (-2681), (-20214)⟩)⟩ .empty)) ⟨33, 598704, (some ⟨(-48063), (-71451), (-5088), (-21901)⟩)⟩ (.node (.node .empty ⟨36, 608080, (some ⟨(-38398), (-68690), (-6167), (-22554)⟩)⟩ .empty) ⟨39, 616846, (some ⟨(-29958), (-67420), (-6833), (-22276)⟩)⟩ (.node .empty ⟨42, 625044, (some ⟨(-21407), (-67001), (-7831), (-21526)⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨22, 558469, (some ⟨(-90280), (-80281), 0, (-20473)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨22, 558469, (some ⟨(-90280), (-80281), 0, (-20473)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨6, 483648, (some ⟨(-162510), (-59127), 7185, (-27316)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨6, 483648, (some ⟨(-162510), (-59127), 7185, (-27316)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-12), 365216, (some ⟨(-194757), (-34947), 6546, (-31511)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-12), 365216, (some ⟨(-194757), (-34947), 6546, (-31511)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-49), 94851, (some ⟨(-181200), 11592, 7543, (-33427)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-49), 94851, (some ⟨(-181200), 11592, 7543, (-33427)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 8 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-96), (-69432), none⟩ .empty) ⟨(-95), (-66734), none⟩ (.node .empty ⟨(-94), (-63974), none⟩ .empty)) ⟨(-93), (-61149), none⟩ (.node (.node .empty ⟨(-92), (-58258), none⟩ .empty) ⟨(-91), (-55298), none⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-89), (-49167), none⟩ .empty) ⟨(-88), (-45992), none⟩ (.node .empty ⟨(-87), (-42741), none⟩ .empty)) ⟨(-86), (-39411), none⟩ (.node (.node .empty ⟨(-85), (-36001), none⟩ .empty) ⟨(-84), (-32508), none⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-90), (-52269), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-90), (-52269), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-82), (-25267), none⟩ .empty) ⟨(-81), (-21513), none⟩ (.node .empty ⟨(-80), (-17667), none⟩ .empty)) ⟨(-79), (-13726), none⟩ (.node (.node .empty ⟨(-78), (-9689), none⟩ .empty) ⟨(-77), (-5552), none⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-75), 3032, none⟩ .empty) ⟨(-74), 7484, none⟩ .empty) ⟨(-73), 12046, none⟩ (.node (.node .empty ⟨(-72), 16722, none⟩ .empty) ⟨(-60), 19513, (some ⟨(-136739), 22106, 2064, (-38906)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-76), (-1313), none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-76), (-1313), none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-83), (-28931), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-83), (-28931), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-46), 96096, (some ⟨(-164507), 11152, 4113, (-36857)⟩)⟩ .empty) ⟨(-42), 121280, (some ⟨(-169888), 6260, 4623, (-36347)⟩)⟩ (.node .empty ⟨(-38), 147387, (some ⟨(-173385), 2902, 4515, (-36455)⟩)⟩ .empty)) ⟨(-35), 167316, (some ⟨(-175200), 126, 4495, (-36475)⟩)⟩ (.node (.node .empty ⟨(-32), 181169, (some ⟨(-179144), (-6598), 6833, (-33587)⟩)⟩ .empty) ⟨(-29), 199167, (some ⟨(-182196), (-14599), 9001, (-30752)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-25), 223131, (some ⟨(-181976), (-16927), 8288, (-31271)⟩)⟩ .empty) ⟨(-23), 235746, (some ⟨(-181090), (-17909), 7727, (-31750)⟩)⟩ (.node .empty ⟨(-21), 248805, (some ⟨(-179630), (-18709), 7019, (-32391)⟩)⟩ .empty)) ⟨(-19), 261913, (some ⟨(-177935), (-19538), 6390, (-32951)⟩)⟩ (.node (.node .empty ⟨(-17), 275210, (some ⟨(-175968), (-20398), 5822, (-33448)⟩)⟩ .empty) ⟨(-15), 288387, (some ⟨(-173780), (-22490), 5567, (-33528)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-27), 211146, (some ⟨(-182304), (-15799), 8693, (-30960)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-27), 211146, (some ⟨(-182304), (-15799), 8693, (-30960)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-11), 313938, (some ⟨(-168484), (-26618), 5185, (-33566)⟩)⟩ .empty) ⟨(-9), 325987, (some ⟨(-165785), (-30063), 5562, (-32902)⟩)⟩ (.node .empty ⟨(-7), 337574, (some ⟨(-162386), (-32584), 5564, (-32690)⟩)⟩ .empty)) ⟨(-5), 350801, (some ⟨(-158301), (-33683), 5096, (-33067)⟩)⟩ (.node (.node .empty ⟨(-3), 362175, (some ⟨(-154036), (-33427), 4385, (-33799)⟩)⟩ .empty) ⟨0, 379311, (some ⟨(-147374), (-33693), 3462, (-34389)⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨6, 413210, (some ⟨(-132577), (-36422), 1501, (-33638)⟩)⟩ .empty) ⟨10, 434266, (some ⟨(-123508), (-36606), 969, (-33264)⟩)⟩ .empty) ⟨15, 457398, (some ⟨(-115859), (-35478), 2414, (-35056)⟩)⟩ (.node (.node .empty ⟨22, 486913, (some ⟨(-99233), (-40800), 1931, (-34033)⟩)⟩ .empty) ⟨34, 527179, (some ⟨(-63882), (-49235), 0, (-29821)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨3, 396498, (some ⟨(-140150), (-35290), 2532, (-34041)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨3, 396498, (some ⟨(-140150), (-35290), 2532, (-34041)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-13), 301334, (some ⟨(-171240), (-23243), 5084, (-33949)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-13), 301334, (some ⟨(-171240), (-23243), 5084, (-33949)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-52), 64113, (some ⟨(-152942), 18536, 2343, (-38627)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-52), 64113, (some ⟨(-152942), 18536, 2343, (-38627)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box028
