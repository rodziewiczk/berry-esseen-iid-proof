module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box029
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨0,5000,14000,17000⟩
def d : ℤ := 24
def c : ℤ := 40970
def checker1 := pointPass box start 0 8 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-384), (-54245), none⟩ .empty) ⟨(-383), (-54228), none⟩ (.node .empty ⟨(-382), (-54212), none⟩ .empty)) ⟨(-381), (-54196), none⟩ (.node (.node .empty ⟨(-380), (-54179), none⟩ .empty) ⟨(-379), (-54162), none⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-377), (-54128), none⟩ .empty) ⟨(-376), (-54111), none⟩ .empty) ⟨(-375), (-54094), none⟩ (.node (.node .empty ⟨(-374), (-54077), none⟩ .empty) ⟨(-373), (-54059), none⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-378), (-54145), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-378), (-54145), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-371), (-54024), none⟩ .empty) ⟨(-370), (-54006), none⟩ .empty) ⟨(-369), (-53988), none⟩ (.node (.node .empty ⟨(-368), (-53969), none⟩ .empty) ⟨(-367), (-53951), none⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-365), (-53914), none⟩ .empty) ⟨(-364), (-53895), none⟩ .empty) ⟨(-363), (-53876), none⟩ (.node (.node .empty ⟨(-362), (-53857), none⟩ .empty) ⟨(-361), (-53837), none⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-366), (-53932), none⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-366), (-53932), none⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-372), (-54041), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-372), (-54041), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-359), (-53798), none⟩ .empty) ⟨(-358), (-53778), none⟩ .empty) ⟨(-357), (-53758), none⟩ (.node (.node .empty ⟨(-356), (-53738), none⟩ .empty) ⟨(-355), (-53718), none⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-353), (-53677), none⟩ .empty) ⟨(-352), (-53656), none⟩ .empty) ⟨(-351), (-53635), none⟩ (.node (.node .empty ⟨(-350), (-53613), none⟩ .empty) ⟨(-349), (-53592), none⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-354), (-53697), none⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-354), (-53697), none⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-347), (-53549), none⟩ .empty) ⟨(-346), (-53527), none⟩ .empty) ⟨(-345), (-53505), none⟩ (.node (.node .empty ⟨(-344), (-53482), none⟩ .empty) ⟨(-343), (-53460), none⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-341), (-53414), none⟩ .empty) ⟨(-340), (-53391), none⟩ .empty) ⟨(-339), (-53368), none⟩ (.node (.node .empty ⟨(-338), (-53344), none⟩ .empty) ⟨(-337), (-53321), none⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-342), (-53437), none⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-342), (-53437), none⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-348), (-53571), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-348), (-53571), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-360), (-53818), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-360), (-53818), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-335), (-53272), none⟩ .empty) ⟨(-334), (-53248), none⟩ (.node .empty ⟨(-333), (-53223), none⟩ .empty)) ⟨(-332), (-53199), none⟩ (.node (.node .empty ⟨(-331), (-53174), none⟩ .empty) ⟨(-330), (-53148), none⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-328), (-53097), none⟩ .empty) ⟨(-327), (-53071), none⟩ .empty) ⟨(-326), (-53045), none⟩ (.node (.node .empty ⟨(-325), (-53019), none⟩ .empty) ⟨(-324), (-52992), none⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-329), (-53123), none⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-329), (-53123), none⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-322), (-52938), none⟩ .empty) ⟨(-321), (-52910), none⟩ .empty) ⟨(-320), (-52883), none⟩ (.node (.node .empty ⟨(-319), (-52855), none⟩ .empty) ⟨(-318), (-52827), none⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-316), (-52769), none⟩ .empty) ⟨(-315), (-52740), none⟩ .empty) ⟨(-314), (-52711), none⟩ (.node (.node .empty ⟨(-313), (-52681), none⟩ .empty) ⟨(-312), (-52652), none⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-317), (-52798), none⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-317), (-52798), none⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-323), (-52965), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-323), (-52965), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-310), (-52591), none⟩ .empty) ⟨(-309), (-52560), none⟩ .empty) ⟨(-308), (-52529), none⟩ (.node (.node .empty ⟨(-307), (-52498), none⟩ .empty) ⟨(-306), (-52466), none⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-304), (-52402), none⟩ .empty) ⟨(-303), (-52370), none⟩ .empty) ⟨(-302), (-52337), none⟩ (.node (.node .empty ⟨(-301), (-52304), none⟩ .empty) ⟨(-300), (-52270), none⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-305), (-52434), none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-305), (-52434), none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-298), (-52202), none⟩ .empty) ⟨(-297), (-52167), none⟩ .empty) ⟨(-296), (-52133), none⟩ (.node (.node .empty ⟨(-295), (-52097), none⟩ .empty) ⟨(-294), (-52062), none⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-292), (-51989), none⟩ .empty) ⟨(-291), (-51953), none⟩ .empty) ⟨(-290), (-51916), none⟩ (.node (.node .empty ⟨(-289), (-51878), none⟩ .empty) ⟨(-288), (-51840), none⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-293), (-52026), none⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-293), (-52026), none⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-299), (-52236), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-299), (-52236), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-311), (-52621), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-311), (-52621), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-336), (-53297), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-336), (-53297), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-286), (-51763), none⟩ .empty) ⟨(-285), (-51724), none⟩ (.node .empty ⟨(-284), (-51685), none⟩ .empty)) ⟨(-283), (-51645), none⟩ (.node (.node .empty ⟨(-282), (-51605), none⟩ .empty) ⟨(-281), (-51564), none⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-279), (-51481), none⟩ .empty) ⟨(-278), (-51439), none⟩ .empty) ⟨(-277), (-51397), none⟩ (.node (.node .empty ⟨(-276), (-51354), none⟩ .empty) ⟨(-110), (-51330), (some ⟨3817, (-14665), (-4612), (-29244)⟩)⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-280), (-51523), none⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-280), (-51523), none⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-87), (-49016), (some ⟨5221, (-19277), (-6545), (-25119)⟩)⟩ .empty) ⟨(-83), (-47560), (some ⟨6114, (-22575), (-7664), (-22408)⟩)⟩ .empty) ⟨(-80), (-46301), (some ⟨6801, (-24190), (-8834), (-20513)⟩)⟩ (.node (.node .empty ⟨(-78), (-45309), (some ⟨7407, (-26348), (-9622), (-18689)⟩)⟩ .empty) ⟨(-76), (-44191), (some ⟨8325, (-28544), (-10670), (-16853)⟩)⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-73), (-42275), (some ⟨9306, (-30793), (-12413), (-14119)⟩)⟩ .empty) ⟨(-72), (-41552), (some ⟨9752, (-32271), (-13009), (-12830)⟩)⟩ .empty) ⟨(-71), (-40767), (some ⟨10228, (-33847), (-13644), (-11457)⟩)⟩ (.node (.node .empty ⟨(-70), (-39954), (some ⟨10736, (-35527), (-14321), (-9991)⟩)⟩ .empty) ⟨(-69), (-39076), (some ⟨10974, (-35117), (-15217), (-9365)⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-74), (-42939), (some ⟨9116, (-31254), (-11683), (-14563)⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-74), (-42939), (some ⟨9116, (-31254), (-11683), (-14563)⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-94), (-50898), (some ⟨4094, (-15727), (-4946), (-28395)⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-94), (-50898), (some ⟨4094, (-15727), (-4946), (-28395)⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨(-65), (-34925), (some ⟨13465, (-43088), (-18671), (-2191)⟩)⟩ .empty) ⟨(-63), (-32375), (some ⟨14159, (-42942), (-21088), 0⟩)⟩ .empty) ⟨(-62), (-30892), (some ⟨14690, (-40688), (-22817), 0⟩)⟩ (.node (.node .empty ⟨(-61), (-29231), (some ⟨14875, (-38083), (-24500), 0⟩)⟩ .empty) ⟨(-60), (-27396), (some ⟨15069, (-35367), (-26278), 0⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨(-58), (-23063), (some ⟨13941, (-28785), (-29604), 0⟩)⟩ .empty) ⟨(-57), (-20548), (some ⟨13232, (-25273), (-31382), 0⟩)⟩ .empty) ⟨(-56), (-17763), (some ⟨12118, (-21468), (-33139), 0⟩)⟩ (.node (.node .empty ⟨(-54), (-11401), (some ⟨11487, (-19343), (-36969), 2895⟩)⟩ .empty) ⟨(-53), (-7847), (some ⟨10973, (-18163), (-39033), 4510⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-59), (-25342), (some ⟨14291, (-31999), (-27811), 0⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-59), (-25342), (some ⟨14291, (-31999), (-27811), 0⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨(-51), 146, (some ⟨10996, (-17594), (-43852), 9011⟩)⟩ .empty) ⟨(-50), 4613, (some ⟨10396, (-16096), (-46432), 10964⟩)⟩ .empty) ⟨(-49), 9464, (some ⟨9491, (-14460), (-49120), 13072⟩)⟩ (.node (.node .empty ⟨(-48), 14706, (some ⟨8696, (-13043), (-52050), 15501⟩)⟩ .empty) ⟨(-47), 20401, (some ⟨7690, (-11185), (-55184), 17937⟩)⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨(-45), 33280, (some ⟨5650, (-7859), (-62256), 23844⟩)⟩ .empty) ⟨(-44), 40582, (some ⟨4717, (-6379), (-66300), 27370⟩)⟩ .empty) ⟨(-43), 48533, (some ⟨2425, (-3146), (-70300), 30314⟩)⟩ (.node (.node .empty ⟨(-42), 57224, (some ⟨709, (-872), (-74867), 34160⟩)⟩ .empty) ⟨(-41), 66744, (some ⟨0, 0, (-80231), 39261⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨(-46), 26567, (some ⟨6822, (-9630), (-58616), 20794⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨(-46), 26567, (some ⟨6822, (-9630), (-58616), 20794⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-52), (-4008), (some ⟨11743, (-19111), (-41505), 7222⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-52), (-4008), (some ⟨11743, (-19111), (-41505), 7222⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-67), (-37150), (some ⟨12134, (-38829), (-16826), (-6024)⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-67), (-37150), (some ⟨12134, (-38829), (-16826), (-6024)⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨(-39), 88822, (some ⟨0, 0, (-93218), 52248⟩)⟩ .empty) ⟨(-38), 101666, (some ⟨0, 0, (-100773), 59803⟩)⟩ .empty) ⟨(-37), 115936, (some ⟨0, 0, (-109166), 68196⟩)⟩ (.node (.node .empty ⟨(-36), 131834, (some ⟨0, 0, (-118519), 77549⟩)⟩ .empty) ⟨(-35), 149602, (some ⟨0, 0, (-128970), 88000⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨(-33), 191930, (some ⟨0, 0, (-153869), 112899⟩)⟩ .empty) ⟨(-32), 217226, (some ⟨0, 0, (-168750), 127780⟩)⟩ .empty) ⟨(-31), 233645, (some ⟨(-225926), 146547, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-30), 249748, (some ⟨(-243084), 153527, (-40970), 0⟩)⟩ .empty) ⟨(-29), 266434, (some ⟨(-262066), 157239, (-40970), 0⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨(-34), 169521, (some ⟨0, 0, (-140688), 99718⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨(-34), 169521, (some ⟨0, 0, (-140688), 99718⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨(-27), 295746, none⟩ .empty) ⟨(-26), 310694, none⟩ .empty) ⟨(-25), 326323, none⟩ (.node (.node .empty ⟨(-24), 342642, none⟩ .empty) ⟨(-23), 359656, none⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨(-21), 395740, none⟩ .empty) ⟨(-20), 414774, none⟩ .empty) ⟨(-19), 434425, none⟩ (.node (.node .empty ⟨(-18), 454642, none⟩ .empty) ⟨(-17), 475359, none⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨(-22), 377359, none⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨(-22), 377359, none⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨(-28), 281466, none⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-28), 281466, none⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨(-15), 502978, (some ⟨(-476557), (-29284), 38530, 1⟩)⟩ .empty) ⟨(-14), 513992, (some ⟨(-452779), (-113195), 49216, 17679⟩)⟩ .empty) ⟨(-13), 522461, (some ⟨(-425685), (-178823), 53082, 33048⟩)⟩ (.node (.node .empty ⟨(-12), 530186, (some ⟨(-423326), (-200583), 54565, 40193⟩)⟩ .empty) ⟨(-11), 537238, (some ⟨(-403858), (-227264), 51624, 46775⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨(-9), 549865, (some ⟨(-376875), (-272188), 46716, 61579⟩)⟩ .empty) ⟨(-7), 561540, (some ⟨(-358059), (-308242), 42028, 75783⟩)⟩ .empty) ⟨(-4), 578921, (some ⟨(-322376), (-346119), 30480, 90814⟩)⟩ (.node (.node .empty ⟨(-1), 597714, (some ⟨(-282545), (-371782), 16653, 101356⟩)⟩ .empty) ⟨2, 619202, (some ⟨(-234297), (-382274), 654, 105326⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨(-10), 543731, (some ⟨(-395642), (-255426), 51424, 57254⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨(-10), 543731, (some ⟨(-395642), (-255426), 51424, 57254⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨7, 666675, (some ⟨(-196127), (-376200), (-4909), 92265⟩)⟩ .empty) ⟨8, 677282, (some ⟨(-171778), (-351990), (-9400), 80621⟩)⟩ .empty) ⟨9, 687412, (some ⟨(-142544), (-321227), (-14484), 67632⟩)⟩ (.node (.node .empty ⟨10, 696836, (some ⟨(-115778), (-289872), (-18236), 55161⟩)⟩ .empty) ⟨11, 705384, (some ⟨(-91507), (-250668), (-19684), 39595⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨13, 719034, (some ⟨(-43968), (-161392), (-19456), 8220⟩)⟩ .empty) ⟨14, 724130, (some ⟨(-32965), (-145477), (-19461), 3424⟩)⟩ .empty) ⟨15, 729261, (some ⟨(-27241), (-149345), (-21074), 5563⟩)⟩ (.node (.node .empty ⟨16, 733891, (some ⟨(-16186), (-126956), (-19473), 0⟩)⟩ .empty) ⟨17, 738037, (some ⟨(-8900), (-122339), (-20395), 1⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨12, 712848, (some ⟨(-65815), (-206239), (-20480), 23598⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨12, 712848, (some ⟨(-65815), (-206239), (-20480), 23598⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨5, 645460, (some ⟨(-222613), (-392151), 0, 103245⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨5, 645460, (some ⟨(-222613), (-392151), 0, 103245⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-16), 489721, (some ⟨(-486267), (-10593), 40087, 0⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-16), 489721, (some ⟨(-486267), (-10593), 40087, 0⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-40), 77231, (some ⟨0, 0, (-86400), 45430⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-40), 77231, (some ⟨0, 0, (-86400), 45430⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-287), (-51802), none⟩ g1r
private theorem g1_point : checker1 ⟨(-287), (-51802), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 8 c d
def g2llll : Staircase := (.node (.node (.node (.node .empty ⟨(-288), (-103757), none⟩ .empty) ⟨(-287), (-103681), none⟩ .empty) ⟨(-286), (-103605), none⟩ (.node .empty ⟨(-285), (-103528), none⟩ .empty)) ⟨(-284), (-103450), none⟩ (.node (.node .empty ⟨(-283), (-103371), none⟩ .empty) ⟨(-282), (-103292), none⟩ (.node .empty ⟨(-281), (-103212), none⟩ .empty)))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node (.node .empty ⟨(-279), (-103049), none⟩ .empty) ⟨(-278), (-102966), none⟩ .empty) ⟨(-277), (-102882), none⟩ (.node .empty ⟨(-276), (-102797), none⟩ .empty)) ⟨(-147), (-102725), (some ⟨3789, (-14554), (-4578), (-29332)⟩)⟩ (.node (.node .empty ⟨(-112), (-100833), (some ⟨3234, (-9989), (-5181), (-31083)⟩)⟩ .empty) ⟨(-103), (-99817), (some ⟨1476, (-9080), (-5058), (-31312)⟩)⟩ (.node .empty ⟨(-99), (-98200), (some ⟨754, (-7509), (-6050), (-31076)⟩)⟩ .empty)))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-280), (-103131), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-280), (-103131), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-92), (-93515), (some ⟨(-581), (-8376), (-8357), (-28022)⟩)⟩ .empty) ⟨(-90), (-91582), (some ⟨(-983), (-9302), (-9184), (-26615)⟩)⟩ .empty) ⟨(-88), (-89585), (some ⟨(-1700), (-8830), (-10189), (-25709)⟩)⟩ (.node .empty ⟨(-86), (-87274), (some ⟨(-2777), (-7230), (-11350), (-25171)⟩)⟩ .empty)) ⟨(-85), (-85976), (some ⟨(-3190), (-7247), (-11973), (-24451)⟩)⟩ (.node (.node .empty ⟨(-84), (-84206), (some ⟨(-3384), (-8299), (-12638), (-23183)⟩)⟩ .empty) ⟨(-83), (-82511), (some ⟨(-3691), (-8335), (-13437), (-22397)⟩)⟩ (.node .empty ⟨(-82), (-80852), (some ⟨(-4687), (-6424), (-14183), (-22448)⟩)⟩ .empty)))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-80), (-76990), (some ⟨(-5505), (-7437), (-15964), (-19967)⟩)⟩ .empty) ⟨(-79), (-74939), (some ⟨(-6738), (-5298), (-16842), (-19957)⟩)⟩ .empty) ⟨(-78), (-72653), (some ⟨(-7359), (-4940), (-17942), (-19008)⟩)⟩ (.node .empty ⟨(-77), (-70272), (some ⟨(-8825), (-2677), (-18899), (-18926)⟩)⟩ .empty)) ⟨(-76), (-67630), (some ⟨(-9376), (-3269), (-20159), (-17251)⟩)⟩ (.node (.node .empty ⟨(-75), (-64870), (some ⟨(-11050), (-880), (-21238), (-17071)⟩)⟩ .empty) ⟨(-74), (-61816), (some ⟨(-11968), (-743), (-22638), (-15558)⟩)⟩ (.node .empty ⟨(-73), (-58619), (some ⟨(-13890), 1776, (-23857), (-15255)⟩)⟩ .empty)))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-81), (-78978), (some ⟨(-5071), (-6963), (-15039), (-21231)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-81), (-78978), (some ⟨(-5071), (-6963), (-15039), (-21231)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-95), (-95781), (some ⟨(-33), (-7271), (-7299), (-29786)⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-95), (-95781), (some ⟨(-33), (-7271), (-7299), (-29786)⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-71), (-51320), (some ⟨(-18027), 6795, (-26574), (-14359)⟩)⟩ .empty) ⟨(-70), (-46653), (some ⟨(-19315), 7298, (-28472), (-12498)⟩)⟩ .empty) ⟨(-69), (-41450), (some ⟨(-20662), 7659, (-30577), (-10393)⟩)⟩ (.node .empty ⟨(-68), (-36107), (some ⟨(-22381), 8259, (-32737), (-8233)⟩)⟩ .empty)) ⟨(-67), (-30544), (some ⟨(-24330), 8900, (-35062), (-5908)⟩)⟩ (.node (.node .empty ⟨(-66), (-24643), (some ⟨(-26433), 9581, (-37609), (-3361)⟩)⟩ .empty) ⟨(-65), (-18292), (some ⟨(-29324), 11387, (-39920), (-1050)⟩)⟩ (.node .empty ⟨(-64), (-12092), (some ⟨(-34383), 15530, (-40970), 0⟩)⟩ .empty)))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-62), 2608, (some ⟨(-49439), 24103, (-40970), 0⟩)⟩ .empty) ⟨(-61), 9986, (some ⟨(-76535), 38788, (-26637), (-14333)⟩)⟩ .empty) ⟨(-60), 16757, (some ⟨(-89009), 45374, (-22418), (-18552)⟩)⟩ (.node .empty ⟨(-59), 23852, (some ⟨(-95861), 48907, (-22270), (-18700)⟩)⟩ .empty)) ⟨(-58), 30711, (some ⟨(-116588), 60618, (-11843), (-29127)⟩)⟩ (.node (.node .empty ⟨(-57), 37281, (some ⟨(-125560), 65420, (-9737), (-31233)⟩)⟩ .empty) ⟨(-56), 44096, (some ⟨(-132250), 68915, (-9376), (-31594)⟩)⟩ (.node .empty ⟨(-55), 51080, (some ⟨(-139245), 72420, (-8974), (-31996)⟩)⟩ .empty)))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-63), (-5369), (some ⟨(-41997), 19420, (-40970), 0⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-63), (-5369), (some ⟨(-41997), 19420, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-53), 65114, (some ⟨(-154306), 80168, (-7814), (-33156)⟩)⟩ .empty) ⟨(-52), 72822, (some ⟨(-162330), 83994, (-7147), (-33823)⟩)⟩ .empty) ⟨(-51), 81021, (some ⟨(-170867), 88598, (-6155), (-34815)⟩)⟩ (.node .empty ⟨(-50), 89653, (some ⟨(-179731), 92874, (-5148), (-35822)⟩)⟩ .empty)) ⟨(-49), 98304, (some ⟨(-189178), 97645, (-3805), (-37165)⟩)⟩ (.node (.node .empty ⟨(-48), 106855, (some ⟨(-199105), 102585, (-2216), (-38754)⟩)⟩ .empty) ⟨(-47), 115699, (some ⟨(-209430), 107392, (-459), (-40511)⟩)⟩ (.node .empty ⟨(-46), 124639, (some ⟨(-218833), 108555, 0, (-40970)⟩)⟩ .empty)))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-44), 143629, (some ⟨(-236926), 108555, 0, (-40970)⟩)⟩ .empty) ⟨(-43), 153689, (some ⟨(-245972), 108555, 0, (-40970)⟩)⟩ .empty) ⟨(-42), 164127, (some ⟨(-255018), 108555, 0, (-40970)⟩)⟩ (.node .empty ⟨(-41), 174940, (some ⟨(-264064), 108555, 0, (-40970)⟩)⟩ .empty)) ⟨(-40), 186131, (some ⟨(-273110), 108555, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-39), 197700, (some ⟨(-282157), 108555, 0, (-40970)⟩)⟩ .empty) ⟨(-38), 209645, (some ⟨(-291203), 108555, 0, (-40970)⟩)⟩ (.node .empty ⟨(-37), 221959, (some ⟨(-299891), 107773, 0, (-40970)⟩)⟩ .empty)))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-45), 133945, (some ⟨(-227879), 108555, 0, (-40970)⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-45), 133945, (some ⟨(-227879), 108555, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-54), 58052, (some ⟨(-146636), 76508, (-8366), (-32604)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-54), 58052, (some ⟨(-146636), 76508, (-8366), (-32604)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-72), (-55167), (some ⟨(-15869), 4395, (-25192), (-14939)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-72), (-55167), (some ⟨(-15869), 4395, (-25192), (-14939)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node (.node .empty ⟨(-35), 247465, (some ⟨(-315698), 104540, 0, (-40970)⟩)⟩ .empty) ⟨(-34), 257735, (some ⟨(-312252), 23590, 17789, (-23181)⟩)⟩ .empty) ⟨(-33), 267182, (some ⟨(-316471), 1234, 23143, (-17827)⟩)⟩ (.node .empty ⟨(-32), 275837, (some ⟨(-316469), (-41480), 31200, (-6313)⟩)⟩ .empty)) ⟨(-31), 283412, (some ⟨(-317166), (-65672), 35497, 0⟩)⟩ (.node (.node .empty ⟨(-30), 290674, (some ⟨(-318744), (-68376), 35272, 0⟩)⟩ .empty) ⟨(-29), 297904, (some ⟨(-320185), (-71203), 35036, 0⟩)⟩ (.node .empty ⟨(-28), 304854, (some ⟨(-321371), (-74090), 34796, 1⟩)⟩ .empty)))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-26), 319136, (some ⟨(-323286), (-80060), 34298, 0⟩)⟩ .empty) ⟨(-25), 327123, (some ⟨(-323382), (-83283), 33827, 1⟩)⟩ .empty) ⟨(-24), 335177, (some ⟨(-322770), (-86642), 33174, 0⟩)⟩ (.node .empty ⟨(-23), 343304, (some ⟨(-321068), (-90202), 32184, 0⟩)⟩ .empty)) ⟨(-22), 351362, (some ⟨(-317866), (-93799), 30717, 0⟩)⟩ (.node (.node .empty ⟨(-21), 359464, (some ⟨(-313804), (-97260), 29028, 0⟩)⟩ .empty) ⟨(-20), 367710, (some ⟨(-309616), (-100544), 27398, 0⟩)⟩ (.node .empty ⟨(-19), 376228, (some ⟨(-306244), (-103757), 26201, 0⟩)⟩ .empty)))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-27), 311787, (some ⟨(-322448), (-77034), 34550, 0⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-27), 311787, (some ⟨(-322448), (-77034), 34550, 0⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-17), 393435, (some ⟨(-299164), (-110082), 24003, 0⟩)⟩ .empty) ⟨(-16), 402052, (some ⟨(-298185), (-113771), 24065, 0⟩)⟩ .empty) ⟨(-15), 410707, (some ⟨(-293281), (-116878), 22755, 0⟩)⟩ (.node .empty ⟨(-14), 419392, (some ⟨(-294441), (-121788), 24089, 0⟩)⟩ .empty)) ⟨(-13), 428047, (some ⟨(-285985), (-124129), 21639, 0⟩)⟩ (.node (.node .empty ⟨(-12), 436732, (some ⟨(-277555), (-126205), 19294, 0⟩)⟩ .empty) ⟨(-11), 445296, (some ⟨(-277385), (-132317), 20856, 0⟩)⟩ (.node .empty ⟨(-10), 453735, (some ⟨(-270340), (-135437), 19536, 0⟩)⟩ .empty)))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-8), 470244, (some ⟨(-254098), (-140481), 16343, 0⟩)⟩ .empty) ⟨(-7), 478281, (some ⟨(-245392), (-142558), 14667, 0⟩)⟩ .empty) ⟨(-6), 486162, (some ⟨(-236369), (-144305), 12951, 0⟩)⟩ (.node .empty ⟨(-5), 493869, (some ⟨(-227090), (-145717), 11198, 0⟩)⟩ .empty)) ⟨(-4), 501402, (some ⟨(-217619), (-146775), 9422, 0⟩)⟩ (.node (.node .empty ⟨(-3), 508747, (some ⟨(-208018), (-147481), 7626, 0⟩)⟩ .empty) ⟨(-2), 515902, (some ⟨(-198352), (-147838), 5821, 0⟩)⟩ (.node .empty ⟨(-1), 523152, (some ⟨(-188686), (-147845), 4020, 0⟩)⟩ .empty)))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-9), 462059, (some ⟨(-262430), (-138097), 17969, 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-9), 462059, (some ⟨(-262430), (-138097), 17969, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-18), 384904, (some ⟨(-304458), (-107111), 25724, 0⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-18), 384904, (some ⟨(-304458), (-107111), 25724, 0⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node (.node .empty ⟨1, 536710, (some ⟨(-169563), (-146881), 447, 0⟩)⟩ .empty) ⟨2, 543633, (some ⟨(-160667), (-142182), (-680), (-1835)⟩)⟩ .empty) ⟨3, 550413, (some ⟨(-152544), (-136387), (-1427), (-4160)⟩)⟩ (.node .empty ⟨4, 556923, (some ⟨(-145006), (-130992), (-2036), (-6270)⟩)⟩ .empty)) ⟨5, 563285, (some ⟨(-137672), (-127032), (-2764), (-7671)⟩)⟩ (.node (.node .empty ⟨6, 569374, (some ⟨(-131062), (-122424), (-3202), (-9388)⟩)⟩ .empty) ⟨7, 575209, (some ⟨(-124519), (-119013), (-3778), (-10517)⟩)⟩ (.node .empty ⟨8, 580808, (some ⟨(-118305), (-115823), (-4299), (-11540)⟩)⟩ .empty)))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node (.node .empty ⟨10, 591359, (some ⟨(-106318), (-110787), (-5433), (-12915)⟩)⟩ .empty) ⟨11, 596380, (some ⟨(-99921), (-109552), (-6335), (-12885)⟩)⟩ .empty) ⟨12, 601234, (some ⟨(-94642), (-106950), (-6713), (-13625)⟩)⟩ (.node .empty ⟨13, 605919, (some ⟨(-89066), (-105222), (-7341), (-13872)⟩)⟩ .empty)) ⟨14, 610450, (some ⟨(-83711), (-103644), (-7926), (-14026)⟩)⟩ (.node (.node .empty ⟨15, 614868, (some ⟨(-79295), (-101882), (-8071), (-14266)⟩)⟩ .empty) ⟨16, 619134, (some ⟨(-74430), (-100908), (-8550), (-14051)⟩)⟩ (.node .empty ⟨17, 623269, (some ⟨(-69684), (-100069), (-9051), (-13789)⟩)⟩ .empty)))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨9, 586186, (some ⟨(-111978), (-113610), (-4997), (-12063)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨9, 586186, (some ⟨(-111978), (-113610), (-4997), (-12063)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node (.node .empty ⟨19, 631215, (some ⟨(-61063), (-98305), (-9825), (-13488)⟩)⟩ .empty) ⟨20, 635040, (some ⟨(-57228), (-97352), (-10058), (-13494)⟩)⟩ .empty) ⟨21, 638775, (some ⟨(-52781), (-97061), (-10679), (-13014)⟩)⟩ (.node .empty ⟨22, 642431, (some ⟨(-49102), (-96341), (-10942), (-12948)⟩)⟩ .empty)) ⟨23, 645990, (some ⟨(-43941), (-96857), (-12077), (-11834)⟩)⟩ (.node (.node .empty ⟨24, 649382, (some ⟨(-40250), (-96531), (-12427), (-11615)⟩)⟩ .empty) ⟨25, 652754, (some ⟨(-35809), (-96788), (-13259), (-10833)⟩)⟩ (.node .empty ⟨26, 656040, (some ⟨(-31352), (-97164), (-14143), (-9979)⟩)⟩ .empty)))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨28, 663097, (some ⟨(-23120), (-97853), (-15598), (-8581)⟩)⟩ .empty) ⟨29, 666607, (some ⟨(-19460), (-98067), (-16080), (-8140)⟩)⟩ (.node .empty ⟨30, 670077, (some ⟨(-14912), (-98806), (-17166), (-7025)⟩)⟩ .empty)) ⟨31, 673331, (some ⟨(-11568), (-91561), (-16187), (-9281)⟩)⟩ (.node (.node .empty ⟨32, 676422, (some ⟨(-8330), (-90354), (-16358), (-9379)⟩)⟩ .empty) ⟨33, 679354, (some ⟨(-5355), (-85146), (-15726), (-10941)⟩)⟩ (.node .empty ⟨34, 682532, (some ⟨(-2700), (-77866), (-14655), (-13281)⟩)⟩ .empty)))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨27, 659545, (some ⟨(-26822), (-97687), (-15119), (-9011)⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨27, 659545, (some ⟨(-26822), (-97687), (-15119), (-9011)⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨18, 627291, (some ⟨(-65657), (-98824), (-9250), (-13881)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨18, 627291, (some ⟨(-65657), (-98824), (-9250), (-13881)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨0, 530151, (some ⟨(-179077), (-147521), 2227, 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨0, 530151, (some ⟨(-179077), (-147521), 2227, 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-36), 234641, (some ⟨(-308872), 107773, 0, (-40970)⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-36), 234641, (some ⟨(-308872), 107773, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 8 c d
def g3llll : Staircase := (.node (.node (.node (.node .empty ⟨(-119), (-149980), (some ⟨1506, (-6068), (-5468), (-32542)⟩)⟩ .empty) ⟨(-100), (-134318), (some ⟨(-9712), 4482, (-10092), (-30878)⟩)⟩ .empty) ⟨(-95), (-123722), (some ⟨(-16183), 8443, (-12702), (-28268)⟩)⟩ (.node .empty ⟨(-93), (-118382), (some ⟨(-18737), 9304, (-14633), (-26337)⟩)⟩ .empty)) ⟨(-92), (-115380), (some ⟨(-20007), 9574, (-15855), (-25115)⟩)⟩ (.node (.node .empty ⟨(-91), (-112232), (some ⟨(-24499), 12262, (-14737), (-26233)⟩)⟩ .empty) ⟨(-90), (-109281), (some ⟨(-32151), 17044, (-11214), (-29756)⟩)⟩ (.node .empty ⟨(-89), (-106272), (some ⟨(-35871), 18359, (-10734), (-30236)⟩)⟩ .empty)))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-87), (-100849), (some ⟨(-48094), 25385, (-5826), (-35144)⟩)⟩ .empty) ⟨(-86), (-98005), (some ⟨(-51219), 27383, (-5449), (-35521)⟩)⟩ (.node .empty ⟨(-85), (-94799), (some ⟨(-54111), 28879, (-5386), (-35584)⟩)⟩ .empty)) ⟨(-84), (-91503), (some ⟨(-57129), 30302, (-5332), (-35638)⟩)⟩ (.node (.node .empty ⟨(-83), (-88296), (some ⟨(-60166), 30602, (-5522), (-35448)⟩)⟩ .empty) ⟨(-82), (-84941), (some ⟨(-63227), 30887, (-5730), (-35240)⟩)⟩ (.node .empty ⟨(-81), (-81349), (some ⟨(-66379), 31523, (-5867), (-35103)⟩)⟩ .empty)))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-88), (-103611), (some ⟨(-42417), 22680, (-7891), (-33079)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-88), (-103611), (some ⟨(-42417), 22680, (-7891), (-33079)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-79), (-73662), (some ⟨(-73022), 33687, (-5951), (-35019)⟩)⟩ .empty) ⟨(-78), (-69659), (some ⟨(-76486), 34655, (-6023), (-34947)⟩)⟩ .empty) ⟨(-77), (-65546), (some ⟨(-80033), 35619, (-6100), (-34870)⟩)⟩ (.node .empty ⟨(-76), (-61297), (some ⟨(-83684), 36558, (-6187), (-34783)⟩)⟩ .empty)) ⟨(-75), (-56923), (some ⟨(-87421), 37487, (-6282), (-34688)⟩)⟩ (.node (.node .empty ⟨(-74), (-52428), (some ⟨(-91381), 38672, (-6294), (-34676)⟩)⟩ .empty) ⟨(-73), (-47851), (some ⟨(-95519), 40001, (-6252), (-34718)⟩)⟩ (.node .empty ⟨(-72), (-43149), (some ⟨(-100222), 42133, (-5885), (-35085)⟩)⟩ .empty)))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-70), (-32976), (some ⟨(-109751), 45589, (-5322), (-35648)⟩)⟩ .empty) ⟨(-69), (-27876), (some ⟨(-115142), 47901, (-4697), (-36273)⟩)⟩ (.node .empty ⟨(-68), (-22604), (some ⟨(-120472), 49765, (-4188), (-36782)⟩)⟩ .empty)) ⟨(-67), (-16998), (some ⟨(-127865), 54473, (-2116), (-38854)⟩)⟩ (.node (.node .empty ⟨(-66), (-11250), (some ⟨(-135305), 58550, 0, (-40970)⟩)⟩ .empty) ⟨(-65), (-5511), (some ⟨(-140184), 58550, 0, (-40970)⟩)⟩ (.node .empty ⟨(-64), 431, (some ⟨(-145063), 58550, 0, (-40970)⟩)⟩ .empty)))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-71), (-38090), (some ⟨(-104782), 43640, (-5715), (-35255)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-71), (-38090), (some ⟨(-104782), 43640, (-5715), (-35255)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-80), (-77553), (some ⟨(-69646), 32711, (-5885), (-35085)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-80), (-77553), (some ⟨(-69646), 32711, (-5885), (-35085)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-62), 12926, (some ⟨(-154821), 58550, 0, (-40970)⟩)⟩ .empty) ⟨(-61), 19479, (some ⟨(-159700), 58550, 0, (-40970)⟩)⟩ .empty) ⟨(-60), 26234, (some ⟨(-164579), 58550, 0, (-40970)⟩)⟩ (.node .empty ⟨(-59), 33194, (some ⟨(-169459), 58550, 0, (-40970)⟩)⟩ .empty)) ⟨(-58), 40357, (some ⟨(-174338), 58550, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-57), 47722, (some ⟨(-179217), 58550, 0, (-40970)⟩)⟩ .empty) ⟨(-56), 55291, (some ⟨(-184096), 58550, 0, (-40970)⟩)⟩ (.node .empty ⟨(-55), 63063, (some ⟨(-188975), 58550, 0, (-40970)⟩)⟩ .empty)))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-53), 79216, (some ⟨(-198767), 58473, 32, (-40938)⟩)⟩ .empty) ⟨(-52), 86410, (some ⟨(-200783), 33234, 5895, (-35075)⟩)⟩ (.node .empty ⟨(-51), 92825, (some ⟨(-202817), 14806, 10150, (-30820)⟩)⟩ .empty)) ⟨(-50), 99166, (some ⟨(-204978), 1977, 13102, (-27868)⟩)⟩ (.node (.node .empty ⟨(-49), 105400, (some ⟨(-207144), (-6239), 14689, (-25761)⟩)⟩ .empty) ⟨(-48), 111629, (some ⟨(-210061), (-7927), 15002, (-25307)⟩)⟩ (.node .empty ⟨(-47), 117959, (some ⟨(-212878), (-9649), 15293, (-24872)⟩)⟩ .empty)))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-54), 71038, (some ⟨(-193854), 58550, 0, (-40970)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-54), 71038, (some ⟨(-193854), 58550, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-45), 130888, (some ⟨(-216340), (-12242), 14978, (-24971)⟩)⟩ .empty) ⟨(-44), 137504, (some ⟨(-218827), (-14090), 15220, (-24575)⟩)⟩ .empty) ⟨(-43), 144219, (some ⟨(-219124), (-15387), 14542, (-24827)⟩)⟩ (.node .empty ⟨(-42), 150985, (some ⟨(-219408), (-21250), 13862, (-22131)⟩)⟩ .empty)) ⟨(-41), 157880, (some ⟨(-220899), (-24141), 13734, (-21136)⟩)⟩ (.node (.node .empty ⟨(-40), 164767, (some ⟨(-220939), (-29191), 12854, (-18718)⟩)⟩ .empty) ⟨(-39), 171828, (some ⟨(-221060), (-33384), 11980, (-16729)⟩)⟩ (.node .empty ⟨(-38), 178899, (some ⟨(-219785), (-35563), 10511, (-16031)⟩)⟩ .empty)))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-36), 193416, (some ⟨(-219660), (-36556), 9353, (-17146)⟩)⟩ .empty) ⟨(-35), 200855, (some ⟨(-218420), (-37719), 8161, (-17017)⟩)⟩ (.node .empty ⟨(-34), 208354, (some ⟨(-218425), (-37006), 8076, (-18552)⟩)⟩ .empty)) ⟨(-33), 215983, (some ⟨(-217008), (-38393), 6915, (-18188)⟩)⟩ (.node (.node .empty ⟨(-32), 223698, (some ⟨(-216919), (-38091), 6992, (-19528)⟩)⟩ .empty) ⟨(-31), 231480, (some ⟨(-216590), (-38262), 6992, (-20542)⟩)⟩ (.node .empty ⟨(-30), 239298, (some ⟨(-216196), (-38569), 7061, (-21504)⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-37), 186098, (some ⟨(-219547), (-37764), 9592, (-15292)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-37), 186098, (some ⟨(-219547), (-37764), 9592, (-15292)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-46), 124377, (some ⟨(-213648), (-10381), 14676, (-25428)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-46), 124377, (some ⟨(-213648), (-10381), 14676, (-25428)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-63), 6577, (some ⟨(-149942), 58550, 0, (-40970)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-63), 6577, (some ⟨(-149942), 58550, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node (.node .empty ⟨(-28), 254951, (some ⟨(-213639), (-40948), 6027, (-21604)⟩)⟩ .empty) ⟨(-27), 262776, (some ⟨(-212732), (-41700), 6038, (-22240)⟩)⟩ .empty) ⟨(-26), 270613, (some ⟨(-211211), (-42963), 5600, (-22261)⟩)⟩ (.node .empty ⟨(-25), 278466, (some ⟨(-208920), (-44807), 4531, (-21481)⟩)⟩ .empty)) ⟨(-24), 286355, (some ⟨(-206468), (-46667), 3356, (-20575)⟩)⟩ (.node (.node .empty ⟨(-23), 294291, (some ⟨(-203854), (-48541), 2056, (-19525)⟩)⟩ .empty) ⟨(-22), 302214, (some ⟨(-202901), (-49053), 2371, (-20379)⟩)⟩ (.node .empty ⟨(-21), 310125, (some ⟨(-200121), (-50889), 1071, (-19301)⟩)⟩ .empty)))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-19), 325670, (some ⟨(-197739), (-52109), 2069, (-21207)⟩)⟩ .empty) ⟨(-18), 333209, (some ⟨(-196535), (-46767), 3586, (-25344)⟩)⟩ (.node .empty ⟨(-17), 340615, (some ⟨(-195205), (-38631), 5297, (-30437)⟩)⟩ .empty)) ⟨(-16), 347950, (some ⟨(-193699), (-37744), 5952, (-31872)⟩)⟩ (.node (.node .empty ⟨(-15), 355311, (some ⟨(-191282), (-37729), 5684, (-32141)⟩)⟩ .empty) ⟨(-14), 362562, (some ⟨(-188940), (-38186), 5489, (-32298)⟩)⟩ (.node .empty ⟨(-13), 369638, (some ⟨(-186598), (-39252), 5372, (-32327)⟩)⟩ .empty)))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-20), 317931, (some ⟨(-199180), (-51335), 1732, (-20462)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-20), 317931, (some ⟨(-199180), (-51335), 1732, (-20462)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-11), 383562, (some ⟨(-181599), (-40259), 5027, (-32588)⟩)⟩ .empty) ⟨(-10), 390317, (some ⟨(-179037), (-40809), 4871, (-32698)⟩)⟩ .empty) ⟨(-9), 396929, (some ⟨(-176485), (-40698), 4658, (-32920)⟩)⟩ (.node .empty ⟨(-8), 403268, (some ⟨(-173960), (-40612), 4461, (-33124)⟩)⟩ .empty)) ⟨(-7), 409819, (some ⟨(-171463), (-40560), 4277, (-33313)⟩)⟩ (.node (.node .empty ⟨(-6), 416184, (some ⟨(-168982), (-40533), 4105, (-33487)⟩)⟩ .empty) ⟨(-5), 422388, (some ⟨(-166515), (-40530), 3944, (-33648)⟩)⟩ (.node .empty ⟨(-4), 428635, (some ⟨(-164013), (-40635), 3771, (-33757)⟩)⟩ .empty)))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-2), 440855, (some ⟨(-158503), (-41682), 3183, (-33513)⟩)⟩ .empty) ⟨(-1), 446821, (some ⟨(-155675), (-42233), 2855, (-33340)⟩)⟩ (.node .empty ⟨0, 452638, (some ⟨(-152793), (-42805), 2497, (-33125)⟩)⟩ .empty)) ⟨1, 458005, (some ⟨(-149942), (-43595), 2140, (-32720)⟩)⟩ (.node (.node .empty ⟨2, 463709, (some ⟨(-147881), (-43598), 2219, (-32841)⟩)⟩ .empty) ⟨3, 469324, (some ⟨(-144824), (-44631), 1714, (-32228)⟩)⟩ (.node .empty ⟨4, 474871, (some ⟨(-141895), (-45496), 1264, (-31695)⟩)⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-3), 434856, (some ⟨(-161281), (-41150), 3486, (-33651)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-3), 434856, (some ⟨(-161281), (-41150), 3486, (-33651)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-12), 376562, (some ⟨(-184151), (-40216), 5247, (-32371)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-12), 376562, (some ⟨(-184151), (-40216), 5247, (-32371)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node (.node .empty ⟨6, 485691, (some ⟨(-140517), (-49973), 2639, (-29517)⟩)⟩ .empty) ⟨7, 490952, (some ⟨(-137560), (-51469), 2130, (-28740)⟩)⟩ .empty) ⟨8, 496139, (some ⟨(-134899), (-50099), 2341, (-30260)⟩)⟩ (.node .empty ⟨9, 501240, (some ⟨(-131767), (-49833), 2120, (-30789)⟩)⟩ .empty)) ⟨10, 506184, (some ⟨(-129526), (-48339), 2903, (-32708)⟩)⟩ (.node (.node .empty ⟨11, 511030, (some ⟨(-126167), (-48701), 2608, (-32785)⟩)⟩ .empty) ⟨12, 515794, (some ⟨(-122947), (-49856), 2434, (-32533)⟩)⟩ (.node .empty ⟨13, 520434, (some ⟨(-119610), (-51221), 2253, (-32194)⟩)⟩ .empty)))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨15, 529254, (some ⟨(-112447), (-54187), 1791, (-31387)⟩)⟩ .empty) ⟨16, 533421, (some ⟨(-108601), (-55790), 1496, (-30905)⟩)⟩ (.node .empty ⟨17, 537424, (some ⟨(-104543), (-57497), 1143, (-30352)⟩)⟩ .empty)) ⟨18, 541244, (some ⟨(-100003), (-60838), 700, (-29103)⟩)⟩ (.node (.node .empty ⟨19, 544895, (some ⟨(-94815), (-65013), 2, (-27382)⟩)⟩ .empty) ⟨20, 548612, (some ⟨(-91027), (-63194), (-415), (-28126)⟩)⟩ (.node .empty ⟨21, 552193, (some ⟨(-86388), (-64596), (-1024), (-27380)⟩)⟩ .empty)))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨14, 524922, (some ⟨(-116113), (-52665), 2041, (-31814)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨14, 524922, (some ⟨(-116113), (-52665), 2041, (-31814)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node (.node .empty ⟨23, 559255, (some ⟨(-78604), (-64339), (-1709), (-26900)⟩)⟩ .empty) ⟨24, 562605, (some ⟨(-74528), (-64573), (-2186), (-26469)⟩)⟩ .empty) ⟨25, 565847, (some ⟨(-70915), (-64125), (-2496), (-26309)⟩)⟩ (.node .empty ⟨26, 569038, (some ⟨(-66346), (-65063), (-3296), (-25447)⟩)⟩ .empty)) ⟨27, 572212, (some ⟨(-61501), (-66131), (-4301), (-24365)⟩)⟩ (.node (.node .empty ⟨28, 575356, (some ⟨(-58325), (-64581), (-4363), (-24628)⟩)⟩ .empty) ⟨29, 578392, (some ⟨(-54669), (-63936), (-4783), (-24392)⟩)⟩ (.node .empty ⟨30, 581310, (some ⟨(-51706), (-62528), (-4851), (-24620)⟩)⟩ .empty)))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨34, 591995, (some ⟨(-40193), (-58581), (-5577), (-24792)⟩)⟩ .empty) ⟨36, 596854, (some ⟨(-34880), (-57144), (-6016), (-24703)⟩)⟩ (.node .empty ⟨38, 601448, (some ⟨(-29805), (-55974), (-6492), (-24528)⟩)⟩ .empty)) ⟨40, 605807, (some ⟨(-25341), (-54683), (-6759), (-24569)⟩)⟩ (.node (.node .empty ⟨43, 611938, (some ⟨(-18165), (-53770), (-7731), (-23898)⟩)⟩ .empty) ⟨46, 617574, (some ⟨(-11712), (-52993), (-8545), (-23348)⟩)⟩ (.node .empty ⟨49, 622948, (some ⟨(-5512), (-52600), (-9440), (-22648)⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨32, 586828, (some ⟨(-45780), (-60396), (-5198), (-24752)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨32, 586828, (some ⟨(-45780), (-60396), (-5198), (-24752)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨22, 555782, (some ⟨(-82656), (-64166), (-1284), (-27269)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨22, 555782, (some ⟨(-82656), (-64166), (-1284), (-27269)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨5, 480326, (some ⟨(-140189), (-45284), 1627, (-32129)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨5, 480326, (some ⟨(-140189), (-45284), 1627, (-32129)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-29), 247125, (some ⟨(-214342), (-40374), 5964, (-20824)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-29), 247125, (some ⟨(-214342), (-40374), 5964, (-20824)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 8 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-96), (-69432), none⟩ .empty) ⟨(-95), (-66734), none⟩ (.node .empty ⟨(-94), (-63974), none⟩ .empty)) ⟨(-93), (-61149), none⟩ (.node (.node .empty ⟨(-92), (-58258), none⟩ .empty) ⟨(-91), (-55298), none⟩ (.node .empty ⟨(-90), (-52269), none⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-88), (-45992), none⟩ .empty) ⟨(-87), (-42741), none⟩ (.node .empty ⟨(-86), (-39411), none⟩ .empty)) ⟨(-85), (-36001), none⟩ (.node (.node .empty ⟨(-84), (-32508), none⟩ .empty) ⟨(-83), (-28931), none⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-89), (-49167), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-89), (-49167), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-67), 41907, none⟩ .empty) ⟨(-55), 43641, (some ⟨(-152976), 10138, 1879, (-36124)⟩)⟩ (.node .empty ⟨(-48), 80809, (some ⟨(-164968), 4746, 2130, (-34425)⟩)⟩ .empty)) ⟨(-43), 111697, (some ⟨(-173488), 1798, 4234, (-36119)⟩)⟩ (.node (.node .empty ⟨(-39), 138336, (some ⟨(-176728), (-2765), 4730, (-36009)⟩)⟩ .empty) ⟨(-36), 158551, (some ⟨(-177446), (-5983), 4648, (-35823)⟩)⟩ (.node .empty ⟨(-34), 171948, (some ⟨(-177306), (-7530), 4470, (-35872)⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-31), 192077, (some ⟨(-176556), (-10398), 4305, (-35798)⟩)⟩ .empty) ⟨(-30), 198816, (some ⟨(-176128), (-11880), 4327, (-35653)⟩)⟩ (.node .empty ⟨(-29), 205465, (some ⟨(-175583), (-12953), 4285, (-35605)⟩)⟩ .empty)) ⟨(-28), 212002, (some ⟨(-174994), (-13152), 4123, (-35751)⟩)⟩ (.node (.node .empty ⟨(-27), 218593, (some ⟨(-174331), (-13865), 4036, (-35778)⟩)⟩ .empty) ⟨(-26), 225153, (some ⟨(-173582), (-14774), 3978, (-35760)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-32), 185480, (some ⟨(-176973), (-10222), 4487, (-35631)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-32), 185480, (some ⟨(-176973), (-10222), 4487, (-35631)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-68), (-27357), (some ⟨(-133371), 15682, 4192, (-36778)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-68), (-27357), (some ⟨(-133371), 15682, 4192, (-36778)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-24), 238165, (some ⟨(-171992), (-15887), 3781, (-35865)⟩)⟩ .empty) ⟨(-23), 244618, (some ⟨(-171064), (-16671), 3714, (-35866)⟩)⟩ (.node .empty ⟨(-22), 251013, (some ⟨(-170227), (-16903), 3590, (-35971)⟩)⟩ .empty)) ⟨(-21), 257586, (some ⟨(-168911), (-18636), 3625, (-35792)⟩)⟩ (.node (.node .empty ⟨(-20), 263824, (some ⟨(-167945), (-18872), 3507, (-35890)⟩)⟩ .empty) ⟨(-19), 270204, (some ⟨(-166952), (-19125), 3395, (-35981)⟩)⟩ (.node .empty ⟨(-18), 276017, (some ⟨(-168165), (-21970), 4657, (-34482)⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-16), 287977, (some ⟨(-170380), (-26604), 6731, (-32022)⟩)⟩ .empty) ⟨(-15), 293894, (some ⟨(-169393), (-27503), 6688, (-31990)⟩)⟩ (.node .empty ⟨(-14), 299717, (some ⟨(-167481), (-27795), 6218, (-32435)⟩)⟩ .empty)) ⟨(-13), 305451, (some ⟨(-165931), (-28716), 6040, (-32537)⟩)⟩ (.node (.node .empty ⟨(-12), 311116, (some ⟨(-164515), (-29991), 5999, (-32471)⟩)⟩ .empty) ⟨(-11), 316951, (some ⟨(-162645), (-30575), 5717, (-32705)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-17), 282060, (some ⟨(-170244), (-24911), 6200, (-32694)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-17), 282060, (some ⟨(-170244), (-24911), 6200, (-32694)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-9), 328562, (some ⟨(-159095), (-32427), 5425, (-32842)⟩)⟩ .empty) ⟨(-8), 334284, (some ⟨(-157259), (-33525), 5335, (-32841)⟩)⟩ (.node .empty ⟨(-7), 341342, (some ⟨(-155395), (-34828), 5296, (-32771)⟩)⟩ .empty)) ⟨(-6), 348663, (some ⟨(-153141), (-35392), 5063, (-32957)⟩)⟩ (.node (.node .empty ⟨(-5), 354567, (some ⟨(-150739), (-36158), 4719, (-32918)⟩)⟩ .empty) ⟨(-3), 365569, (some ⟨(-145570), (-35922), 3953, (-33547)⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨2, 392057, (some ⟨(-132976), (-35512), 2444, (-34581)⟩)⟩ .empty) ⟨6, 411464, (some ⟨(-122434), (-39321), 714, (-32579)⟩)⟩ (.node .empty ⟨10, 431753, (some ⟨(-112925), (-39847), 296, (-32272)⟩)⟩ .empty)) ⟨16, 458815, (some ⟨(-99067), (-38118), (-108), (-32445)⟩)⟩ (.node (.node .empty ⟨26, 496074, (some ⟨(-78829), (-38757), 0, (-32868)⟩)⟩ .empty) ⟨42, 535975, (some ⟨(-41479), (-37455), (-1481), (-32382)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-1), 376346, (some ⟨(-140497), (-35738), 3298, (-34034)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-1), 376346, (some ⟨(-140497), (-35738), 3298, (-34034)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-10), 322775, (some ⟨(-160911), (-31494), 5567, (-32778)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-10), 322775, (some ⟨(-160911), (-31494), 5567, (-32778)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-25), 231715, (some ⟨(-172760), (-15666), 3918, (-35746)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-25), 231715, (some ⟨(-172760), (-15666), 3918, (-35746)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box029
