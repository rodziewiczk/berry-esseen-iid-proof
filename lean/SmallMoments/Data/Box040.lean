module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box040
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-50000),50000,20000,50000⟩
def d : ℤ := 24
def c : ℤ := 40970
def checker1 := pointPass box start 0 8 c d
def g1llllll : Staircase := (.node (.node (.node .empty ⟨(-384), (-78827), none⟩ .empty) ⟨(-383), (-78810), none⟩ .empty) ⟨(-382), (-78794), none⟩ (.node .empty ⟨(-381), (-78778), none⟩ .empty))
private theorem g1llllll_ok : g1llllll.pass checker1 = true := by decide +kernel
def g1lllllr : Staircase := (.node (.node (.node .empty ⟨(-379), (-78744), none⟩ .empty) ⟨(-378), (-78727), none⟩ .empty) ⟨(-377), (-78710), none⟩ (.node .empty ⟨(-376), (-78693), none⟩ .empty))
private theorem g1lllllr_ok : g1lllllr.pass checker1 = true := by decide +kernel
def g1lllll : Staircase := .node g1llllll ⟨(-380), (-78761), none⟩ g1lllllr
private theorem g1lllll_point : checker1 ⟨(-380), (-78761), none⟩ = true := by decide +kernel
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllll_point,g1llllll_ok⟩,g1lllllr_ok⟩
def g1llllrl : Staircase := (.node (.node (.node .empty ⟨(-374), (-78659), none⟩ .empty) ⟨(-373), (-78641), none⟩ .empty) ⟨(-372), (-78623), none⟩ (.node .empty ⟨(-371), (-78606), none⟩ .empty))
private theorem g1llllrl_ok : g1llllrl.pass checker1 = true := by decide +kernel
def g1llllrr : Staircase := (.node (.node (.node .empty ⟨(-369), (-78570), none⟩ .empty) ⟨(-368), (-78551), none⟩ .empty) ⟨(-367), (-78533), none⟩ (.node .empty ⟨(-366), (-78514), none⟩ .empty))
private theorem g1llllrr_ok : g1llllrr.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := .node g1llllrl ⟨(-370), (-78588), none⟩ g1llllrr
private theorem g1llllr_point : checker1 ⟨(-370), (-78588), none⟩ = true := by decide +kernel
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llllr_point,g1llllrl_ok⟩,g1llllrr_ok⟩
def g1llll : Staircase := .node g1lllll ⟨(-375), (-78676), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-375), (-78676), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrll : Staircase := (.node (.node (.node .empty ⟨(-364), (-78477), none⟩ .empty) ⟨(-363), (-78458), none⟩ .empty) ⟨(-362), (-78439), none⟩ (.node .empty ⟨(-361), (-78419), none⟩ .empty))
private theorem g1lllrll_ok : g1lllrll.pass checker1 = true := by decide +kernel
def g1lllrlr : Staircase := (.node (.node (.node .empty ⟨(-359), (-78380), none⟩ .empty) ⟨(-358), (-78360), none⟩ .empty) ⟨(-357), (-78340), none⟩ (.node .empty ⟨(-356), (-78320), none⟩ .empty))
private theorem g1lllrlr_ok : g1lllrlr.pass checker1 = true := by decide +kernel
def g1lllrl : Staircase := .node g1lllrll ⟨(-360), (-78400), none⟩ g1lllrlr
private theorem g1lllrl_point : checker1 ⟨(-360), (-78400), none⟩ = true := by decide +kernel
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllrl_point,g1lllrll_ok⟩,g1lllrlr_ok⟩
def g1lllrrl : Staircase := (.node (.node (.node .empty ⟨(-354), (-78279), none⟩ .empty) ⟨(-353), (-78259), none⟩ .empty) ⟨(-352), (-78238), none⟩ (.node .empty ⟨(-351), (-78217), none⟩ .empty))
private theorem g1lllrrl_ok : g1lllrrl.pass checker1 = true := by decide +kernel
def g1lllrrr : Staircase := (.node (.node (.node .empty ⟨(-349), (-78174), none⟩ .empty) ⟨(-348), (-78153), none⟩ .empty) ⟨(-347), (-78131), none⟩ (.node .empty ⟨(-346), (-78109), none⟩ .empty))
private theorem g1lllrrr_ok : g1lllrrr.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := .node g1lllrrl ⟨(-350), (-78195), none⟩ g1lllrrr
private theorem g1lllrr_point : checker1 ⟨(-350), (-78195), none⟩ = true := by decide +kernel
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllrr_point,g1lllrrl_ok⟩,g1lllrrr_ok⟩
def g1lllr : Staircase := .node g1lllrl ⟨(-355), (-78300), none⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-355), (-78300), none⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-365), (-78496), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-365), (-78496), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrlll : Staircase := (.node (.node (.node .empty ⟨(-344), (-78064), none⟩ .empty) ⟨(-343), (-78042), none⟩ .empty) ⟨(-342), (-78019), none⟩ (.node .empty ⟨(-341), (-77996), none⟩ .empty))
private theorem g1llrlll_ok : g1llrlll.pass checker1 = true := by decide +kernel
def g1llrllr : Staircase := (.node (.node (.node .empty ⟨(-339), (-77950), none⟩ .empty) ⟨(-338), (-77926), none⟩ .empty) ⟨(-337), (-77903), none⟩ (.node .empty ⟨(-336), (-77879), none⟩ .empty))
private theorem g1llrllr_ok : g1llrllr.pass checker1 = true := by decide +kernel
def g1llrll : Staircase := .node g1llrlll ⟨(-340), (-77973), none⟩ g1llrllr
private theorem g1llrll_point : checker1 ⟨(-340), (-77973), none⟩ = true := by decide +kernel
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrll_point,g1llrlll_ok⟩,g1llrllr_ok⟩
def g1llrlrl : Staircase := (.node (.node (.node .empty ⟨(-334), (-77830), none⟩ .empty) ⟨(-333), (-77805), none⟩ .empty) ⟨(-332), (-77781), none⟩ (.node .empty ⟨(-331), (-77756), none⟩ .empty))
private theorem g1llrlrl_ok : g1llrlrl.pass checker1 = true := by decide +kernel
def g1llrlrr : Staircase := (.node (.node (.node .empty ⟨(-329), (-77705), none⟩ .empty) ⟨(-328), (-77679), none⟩ .empty) ⟨(-327), (-77653), none⟩ (.node .empty ⟨(-326), (-77627), none⟩ .empty))
private theorem g1llrlrr_ok : g1llrlrr.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := .node g1llrlrl ⟨(-330), (-77730), none⟩ g1llrlrr
private theorem g1llrlr_point : checker1 ⟨(-330), (-77730), none⟩ = true := by decide +kernel
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrlr_point,g1llrlrl_ok⟩,g1llrlrr_ok⟩
def g1llrl : Staircase := .node g1llrll ⟨(-335), (-77854), none⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-335), (-77854), none⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrll : Staircase := (.node (.node (.node .empty ⟨(-324), (-77574), none⟩ .empty) ⟨(-323), (-77547), none⟩ .empty) ⟨(-322), (-77520), none⟩ (.node .empty ⟨(-321), (-77492), none⟩ .empty))
private theorem g1llrrll_ok : g1llrrll.pass checker1 = true := by decide +kernel
def g1llrrlr : Staircase := (.node (.node (.node .empty ⟨(-319), (-77437), none⟩ .empty) ⟨(-318), (-77409), none⟩ .empty) ⟨(-317), (-77380), none⟩ (.node .empty ⟨(-316), (-77351), none⟩ .empty))
private theorem g1llrrlr_ok : g1llrrlr.pass checker1 = true := by decide +kernel
def g1llrrl : Staircase := .node g1llrrll ⟨(-320), (-77465), none⟩ g1llrrlr
private theorem g1llrrl_point : checker1 ⟨(-320), (-77465), none⟩ = true := by decide +kernel
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrrl_point,g1llrrll_ok⟩,g1llrrlr_ok⟩
def g1llrrrl : Staircase := (.node (.node (.node .empty ⟨(-314), (-77293), none⟩ .empty) ⟨(-313), (-77263), none⟩ .empty) ⟨(-312), (-77234), none⟩ (.node .empty ⟨(-311), (-77203), none⟩ .empty))
private theorem g1llrrrl_ok : g1llrrrl.pass checker1 = true := by decide +kernel
def g1llrrrr : Staircase := (.node (.node (.node .empty ⟨(-309), (-77142), none⟩ .empty) ⟨(-308), (-77111), none⟩ .empty) ⟨(-307), (-77080), none⟩ (.node .empty ⟨(-306), (-77048), none⟩ .empty))
private theorem g1llrrrr_ok : g1llrrrr.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := .node g1llrrrl ⟨(-310), (-77173), none⟩ g1llrrrr
private theorem g1llrrr_point : checker1 ⟨(-310), (-77173), none⟩ = true := by decide +kernel
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrrr_point,g1llrrrl_ok⟩,g1llrrrr_ok⟩
def g1llrr : Staircase := .node g1llrrl ⟨(-315), (-77322), none⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-315), (-77322), none⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-325), (-77601), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-325), (-77601), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-345), (-78087), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-345), (-78087), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrllll : Staircase := (.node (.node (.node .empty ⟨(-304), (-76984), none⟩ .empty) ⟨(-303), (-76952), none⟩ .empty) ⟨(-302), (-76919), none⟩ (.node .empty ⟨(-301), (-76886), none⟩ .empty))
private theorem g1lrllll_ok : g1lrllll.pass checker1 = true := by decide +kernel
def g1lrlllr : Staircase := (.node (.node (.node .empty ⟨(-299), (-76818), none⟩ .empty) ⟨(-298), (-76784), none⟩ .empty) ⟨(-297), (-76749), none⟩ (.node .empty ⟨(-296), (-76715), none⟩ .empty))
private theorem g1lrlllr_ok : g1lrlllr.pass checker1 = true := by decide +kernel
def g1lrlll : Staircase := .node g1lrllll ⟨(-300), (-76852), none⟩ g1lrlllr
private theorem g1lrlll_point : checker1 ⟨(-300), (-76852), none⟩ = true := by decide +kernel
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlll_point,g1lrllll_ok⟩,g1lrlllr_ok⟩
def g1lrllrl : Staircase := (.node (.node (.node .empty ⟨(-294), (-76644), none⟩ .empty) ⟨(-293), (-76608), none⟩ .empty) ⟨(-292), (-76571), none⟩ (.node .empty ⟨(-291), (-76535), none⟩ .empty))
private theorem g1lrllrl_ok : g1lrllrl.pass checker1 = true := by decide +kernel
def g1lrllrr : Staircase := (.node (.node (.node .empty ⟨(-289), (-76460), none⟩ .empty) ⟨(-288), (-76422), none⟩ .empty) ⟨(-287), (-76384), none⟩ (.node .empty ⟨(-286), (-76345), none⟩ .empty))
private theorem g1lrllrr_ok : g1lrllrr.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := .node g1lrllrl ⟨(-290), (-76498), none⟩ g1lrllrr
private theorem g1lrllr_point : checker1 ⟨(-290), (-76498), none⟩ = true := by decide +kernel
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrllr_point,g1lrllrl_ok⟩,g1lrllrr_ok⟩
def g1lrll : Staircase := .node g1lrlll ⟨(-295), (-76679), none⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-295), (-76679), none⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrll : Staircase := (.node (.node (.node .empty ⟨(-284), (-76267), none⟩ .empty) ⟨(-283), (-76227), none⟩ .empty) ⟨(-282), (-76187), none⟩ (.node .empty ⟨(-281), (-76146), none⟩ .empty))
private theorem g1lrlrll_ok : g1lrlrll.pass checker1 = true := by decide +kernel
def g1lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-279), (-76063), none⟩ .empty) ⟨(-278), (-76021), none⟩ .empty) ⟨(-277), (-75979), none⟩ (.node .empty ⟨(-276), (-75936), none⟩ .empty))
private theorem g1lrlrlr_ok : g1lrlrlr.pass checker1 = true := by decide +kernel
def g1lrlrl : Staircase := .node g1lrlrll ⟨(-280), (-76105), none⟩ g1lrlrlr
private theorem g1lrlrl_point : checker1 ⟨(-280), (-76105), none⟩ = true := by decide +kernel
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlrl_point,g1lrlrll_ok⟩,g1lrlrlr_ok⟩
def g1lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-274), (-75848), none⟩ .empty) ⟨(-273), (-75804), none⟩ .empty) ⟨(-272), (-75759), none⟩ (.node .empty ⟨(-271), (-75714), none⟩ .empty))
private theorem g1lrlrrl_ok : g1lrlrrl.pass checker1 = true := by decide +kernel
def g1lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-269), (-75622), none⟩ .empty) ⟨(-268), (-75575), none⟩ .empty) ⟨(-267), (-75527), none⟩ (.node .empty ⟨(-266), (-75480), none⟩ .empty))
private theorem g1lrlrrr_ok : g1lrlrrr.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := .node g1lrlrrl ⟨(-270), (-75668), none⟩ g1lrlrrr
private theorem g1lrlrr_point : checker1 ⟨(-270), (-75668), none⟩ = true := by decide +kernel
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlrr_point,g1lrlrrl_ok⟩,g1lrlrrr_ok⟩
def g1lrlr : Staircase := .node g1lrlrl ⟨(-275), (-75892), none⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-275), (-75892), none⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-285), (-76306), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-285), (-76306), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrlll : Staircase := (.node (.node (.node .empty ⟨(-264), (-75382), none⟩ .empty) ⟨(-263), (-75333), none⟩ .empty) ⟨(-262), (-75282), none⟩ (.node .empty ⟨(-261), (-75232), none⟩ .empty))
private theorem g1lrrlll_ok : g1lrrlll.pass checker1 = true := by decide +kernel
def g1lrrllr : Staircase := (.node (.node (.node .empty ⟨(-259), (-75129), none⟩ .empty) ⟨(-258), (-75076), none⟩ .empty) ⟨(-257), (-75023), none⟩ (.node .empty ⟨(-256), (-74970), none⟩ .empty))
private theorem g1lrrllr_ok : g1lrrllr.pass checker1 = true := by decide +kernel
def g1lrrll : Staircase := .node g1lrrlll ⟨(-260), (-75181), none⟩ g1lrrllr
private theorem g1lrrll_point : checker1 ⟨(-260), (-75181), none⟩ = true := by decide +kernel
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrll_point,g1lrrlll_ok⟩,g1lrrllr_ok⟩
def g1lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-254), (-74860), none⟩ .empty) ⟨(-253), (-74805), none⟩ .empty) ⟨(-252), (-74748), none⟩ (.node .empty ⟨(-251), (-74692), none⟩ .empty))
private theorem g1lrrlrl_ok : g1lrrlrl.pass checker1 = true := by decide +kernel
def g1lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-249), (-74576), none⟩ .empty) ⟨(-248), (-74517), none⟩ .empty) ⟨(-247), (-74457), none⟩ (.node .empty ⟨(-246), (-74397), none⟩ .empty))
private theorem g1lrrlrr_ok : g1lrrlrr.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := .node g1lrrlrl ⟨(-250), (-74634), none⟩ g1lrrlrr
private theorem g1lrrlr_point : checker1 ⟨(-250), (-74634), none⟩ = true := by decide +kernel
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrlr_point,g1lrrlrl_ok⟩,g1lrrlrr_ok⟩
def g1lrrl : Staircase := .node g1lrrll ⟨(-255), (-74915), none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-255), (-74915), none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrll : Staircase := (.node (.node (.node .empty ⟨(-244), (-74274), none⟩ .empty) ⟨(-243), (-74211), none⟩ .empty) ⟨(-242), (-74148), none⟩ (.node .empty ⟨(-241), (-74084), none⟩ .empty))
private theorem g1lrrrll_ok : g1lrrrll.pass checker1 = true := by decide +kernel
def g1lrrrlr : Staircase := (.node (.node (.node .empty ⟨(-239), (-73953), none⟩ .empty) ⟨(-238), (-73886), none⟩ .empty) ⟨(-237), (-73819), none⟩ (.node .empty ⟨(-236), (-73751), none⟩ .empty))
private theorem g1lrrrlr_ok : g1lrrrlr.pass checker1 = true := by decide +kernel
def g1lrrrl : Staircase := .node g1lrrrll ⟨(-240), (-74019), none⟩ g1lrrrlr
private theorem g1lrrrl_point : checker1 ⟨(-240), (-74019), none⟩ = true := by decide +kernel
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrrl_point,g1lrrrll_ok⟩,g1lrrrlr_ok⟩
def g1lrrrrl : Staircase := (.node (.node (.node .empty ⟨(-234), (-73612), none⟩ .empty) ⟨(-233), (-73541), none⟩ .empty) ⟨(-232), (-73469), none⟩ (.node .empty ⟨(-231), (-73396), none⟩ .empty))
private theorem g1lrrrrl_ok : g1lrrrrl.pass checker1 = true := by decide +kernel
def g1lrrrrr : Staircase := (.node (.node (.node .empty ⟨(-229), (-73248), none⟩ .empty) ⟨(-228), (-73172), none⟩ .empty) ⟨(-227), (-73096), none⟩ (.node .empty ⟨(-226), (-73018), none⟩ .empty))
private theorem g1lrrrrr_ok : g1lrrrrr.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := .node g1lrrrrl ⟨(-230), (-73323), none⟩ g1lrrrrr
private theorem g1lrrrr_point : checker1 ⟨(-230), (-73323), none⟩ = true := by decide +kernel
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrrr_point,g1lrrrrl_ok⟩,g1lrrrrr_ok⟩
def g1lrrr : Staircase := .node g1lrrrl ⟨(-235), (-73682), none⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-235), (-73682), none⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-245), (-74336), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-245), (-74336), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-265), (-75431), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-265), (-75431), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-305), (-77016), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-305), (-77016), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlllll : Staircase := (.node (.node (.node .empty ⟨(-224), (-72860), none⟩ .empty) ⟨(-223), (-72779), none⟩ .empty) ⟨(-222), (-72698), none⟩ (.node .empty ⟨(-221), (-72615), none⟩ .empty))
private theorem g1rlllll_ok : g1rlllll.pass checker1 = true := by decide +kernel
def g1rllllr : Staircase := (.node (.node (.node .empty ⟨(-219), (-72446), none⟩ .empty) ⟨(-218), (-72359), none⟩ .empty) ⟨(-217), (-72272), none⟩ (.node .empty ⟨(-216), (-72183), none⟩ .empty))
private theorem g1rllllr_ok : g1rllllr.pass checker1 = true := by decide +kernel
def g1rllll : Staircase := .node g1rlllll ⟨(-220), (-72531), none⟩ g1rllllr
private theorem g1rllll_point : checker1 ⟨(-220), (-72531), none⟩ = true := by decide +kernel
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllll_point,g1rlllll_ok⟩,g1rllllr_ok⟩
def g1rlllrl : Staircase := (.node (.node (.node .empty ⟨(-214), (-72002), none⟩ .empty) ⟨(-213), (-71910), none⟩ .empty) ⟨(-212), (-71816), none⟩ (.node .empty ⟨(-211), (-71722), none⟩ .empty))
private theorem g1rlllrl_ok : g1rlllrl.pass checker1 = true := by decide +kernel
def g1rlllrr : Staircase := (.node (.node (.node .empty ⟨(-209), (-71528), none⟩ .empty) ⟨(-208), (-71429), none⟩ .empty) ⟨(-207), (-71328), none⟩ (.node .empty ⟨(-206), (-71226), none⟩ .empty))
private theorem g1rlllrr_ok : g1rlllrr.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := .node g1rlllrl ⟨(-210), (-71625), none⟩ g1rlllrr
private theorem g1rlllr_point : checker1 ⟨(-210), (-71625), none⟩ = true := by decide +kernel
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlllr_point,g1rlllrl_ok⟩,g1rlllrr_ok⟩
def g1rlll : Staircase := .node g1rllll ⟨(-215), (-72094), none⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-215), (-72094), none⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrll : Staircase := (.node (.node (.node .empty ⟨(-204), (-71018), none⟩ .empty) ⟨(-203), (-70912), none⟩ .empty) ⟨(-202), (-70804), none⟩ (.node .empty ⟨(-201), (-70694), none⟩ .empty))
private theorem g1rllrll_ok : g1rllrll.pass checker1 = true := by decide +kernel
def g1rllrlr : Staircase := (.node (.node (.node .empty ⟨(-199), (-70470), none⟩ .empty) ⟨(-198), (-70356), none⟩ .empty) ⟨(-197), (-70240), none⟩ (.node .empty ⟨(-196), (-70122), none⟩ .empty))
private theorem g1rllrlr_ok : g1rllrlr.pass checker1 = true := by decide +kernel
def g1rllrl : Staircase := .node g1rllrll ⟨(-200), (-70583), none⟩ g1rllrlr
private theorem g1rllrl_point : checker1 ⟨(-200), (-70583), none⟩ = true := by decide +kernel
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllrl_point,g1rllrll_ok⟩,g1rllrlr_ok⟩
def g1rllrrl : Staircase := (.node (.node (.node .empty ⟨(-194), (-69880), none⟩ .empty) ⟨(-193), (-69757), none⟩ .empty) ⟨(-192), (-69632), none⟩ (.node .empty ⟨(-191), (-69505), none⟩ .empty))
private theorem g1rllrrl_ok : g1rllrrl.pass checker1 = true := by decide +kernel
def g1rllrrr : Staircase := (.node (.node (.node .empty ⟨(-189), (-69244), none⟩ .empty) ⟨(-188), (-69111), none⟩ .empty) ⟨(-187), (-68976), none⟩ (.node .empty ⟨(-186), (-68838), none⟩ .empty))
private theorem g1rllrrr_ok : g1rllrrr.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := .node g1rllrrl ⟨(-190), (-69375), none⟩ g1rllrrr
private theorem g1rllrr_point : checker1 ⟨(-190), (-69375), none⟩ = true := by decide +kernel
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllrr_point,g1rllrrl_ok⟩,g1rllrrr_ok⟩
def g1rllr : Staircase := .node g1rllrl ⟨(-195), (-70002), none⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-195), (-70002), none⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-205), (-71123), none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-205), (-71123), none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrlll : Staircase := (.node (.node (.node .empty ⟨(-184), (-68557), none⟩ .empty) ⟨(-183), (-68412), none⟩ .empty) ⟨(-182), (-68266), none⟩ (.node .empty ⟨(-181), (-68117), none⟩ .empty))
private theorem g1rlrlll_ok : g1rlrlll.pass checker1 = true := by decide +kernel
def g1rlrllr : Staircase := (.node (.node (.node .empty ⟨(-179), (-67812), none⟩ .empty) ⟨(-178), (-67656), none⟩ .empty) ⟨(-177), (-67497), none⟩ (.node .empty ⟨(-176), (-67335), none⟩ .empty))
private theorem g1rlrllr_ok : g1rlrllr.pass checker1 = true := by decide +kernel
def g1rlrll : Staircase := .node g1rlrlll ⟨(-180), (-67966), none⟩ g1rlrllr
private theorem g1rlrll_point : checker1 ⟨(-180), (-67966), none⟩ = true := by decide +kernel
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrll_point,g1rlrlll_ok⟩,g1rlrllr_ok⟩
def g1rlrlrl : Staircase := (.node (.node (.node .empty ⟨(-174), (-67004), none⟩ .empty) ⟨(-173), (-66834), none⟩ .empty) ⟨(-172), (-66661), none⟩ (.node .empty ⟨(-171), (-66485), none⟩ .empty))
private theorem g1rlrlrl_ok : g1rlrlrl.pass checker1 = true := by decide +kernel
def g1rlrlrr : Staircase := (.node (.node (.node .empty ⟨(-169), (-66125), none⟩ .empty) ⟨(-168), (-65940), none⟩ .empty) ⟨(-167), (-65751), none⟩ (.node .empty ⟨(-166), (-65560), none⟩ .empty))
private theorem g1rlrlrr_ok : g1rlrlrr.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := .node g1rlrlrl ⟨(-170), (-66306), none⟩ g1rlrlrr
private theorem g1rlrlr_point : checker1 ⟨(-170), (-66306), none⟩ = true := by decide +kernel
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrlr_point,g1rlrlrl_ok⟩,g1rlrlrr_ok⟩
def g1rlrl : Staircase := .node g1rlrll ⟨(-175), (-67171), none⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-175), (-67171), none⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrll : Staircase := (.node (.node (.node .empty ⟨(-164), (-65166), none⟩ .empty) ⟨(-163), (-64964), none⟩ .empty) ⟨(-162), (-64758), none⟩ (.node .empty ⟨(-161), (-64549), none⟩ .empty))
private theorem g1rlrrll_ok : g1rlrrll.pass checker1 = true := by decide +kernel
def g1rlrrlr : Staircase := (.node (.node (.node .empty ⟨(-159), (-64118), none⟩ .empty) ⟨(-158), (-63897), none⟩ .empty) ⟨(-157), (-63672), none⟩ (.node .empty ⟨(-156), (-63442), none⟩ .empty))
private theorem g1rlrrlr_ok : g1rlrrlr.pass checker1 = true := by decide +kernel
def g1rlrrl : Staircase := .node g1rlrrll ⟨(-160), (-64336), none⟩ g1rlrrlr
private theorem g1rlrrl_point : checker1 ⟨(-160), (-64336), none⟩ = true := by decide +kernel
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrrl_point,g1rlrrll_ok⟩,g1rlrrlr_ok⟩
def g1rlrrrl : Staircase := (.node (.node (.node .empty ⟨(-97), (-63175), (some ⟨0, (-20995), 0, (-23290)⟩)⟩ .empty) ⟨(-94), (-61792), (some ⟨0, (-22558), 0, (-21974)⟩)⟩ .empty) ⟨(-92), (-60243), (some ⟨0, (-24280), 0, (-20524)⟩)⟩ (.node .empty ⟨(-90), (-58555), (some ⟨0, (-26183), 0, (-18921)⟩)⟩ .empty))
private theorem g1rlrrrl_ok : g1rlrrrl.pass checker1 = true := by decide +kernel
def g1rlrrrr : Staircase := (.node (.node (.node .empty ⟨(-86), (-54600), (some ⟨0, (-28323), 0, (-15794)⟩)⟩ .empty) ⟨(-84), (-52276), (some ⟨0, (-30712), 0, (-13671)⟩)⟩ .empty) ⟨(-82), (-49708), (some ⟨0, (-33379), 0, (-11300)⟩)⟩ (.node .empty ⟨(-80), (-46838), (some ⟨0, (-34849), 0, (-9082)⟩)⟩ .empty))
private theorem g1rlrrrr_ok : g1rlrrrr.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := .node g1rlrrrl ⟨(-88), (-56679), (some ⟨0, (-27193), 0, (-17434)⟩)⟩ g1rlrrrr
private theorem g1rlrrr_point : checker1 ⟨(-88), (-56679), (some ⟨0, (-27193), 0, (-17434)⟩)⟩ = true := by decide +kernel
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrrr_point,g1rlrrrl_ok⟩,g1rlrrrr_ok⟩
def g1rlrr : Staircase := .node g1rlrrl ⟨(-155), (-63209), none⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨(-155), (-63209), none⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-165), (-65365), none⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-165), (-65365), none⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-185), (-68699), none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-185), (-68699), none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrllll : Staircase := (.node (.node (.node .empty ⟨(-76), (-40010), (some ⟨0, (-39948), 0, (-3372)⟩)⟩ .empty) ⟨(-74), (-35928), (some ⟨0, (-41882), 0, (-320)⟩)⟩ .empty) ⟨(-73), (-33580), (some ⟨0, (-38700), 0, 0⟩)⟩ (.node .empty ⟨(-72), (-30814), (some ⟨0, (-34422), 0, 0⟩)⟩ .empty))
private theorem g1rrllll_ok : g1rrllll.pass checker1 = true := by decide +kernel
def g1rrlllr : Staircase := (.node (.node (.node .empty ⟨(-70), (-24141), (some ⟨0, (-25630), 0, 0⟩)⟩ .empty) ⟨(-69), (-20268), (some ⟨(-325), (-21232), 0, 0⟩)⟩ .empty) ⟨(-68), (-16206), (some ⟨(-2882), (-17621), 0, 0⟩)⟩ (.node .empty ⟨(-67), (-12054), (some ⟨(-5495), (-13933), 0, 0⟩)⟩ .empty))
private theorem g1rrlllr_ok : g1rrlllr.pass checker1 = true := by decide +kernel
def g1rrlll : Staircase := .node g1rrllll ⟨(-71), (-27662), (some ⟨0, (-30067), 0, 0⟩)⟩ g1rrlllr
private theorem g1rrlll_point : checker1 ⟨(-71), (-27662), (some ⟨0, (-30067), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlll_point,g1rrllll_ok⟩,g1rrlllr_ok⟩
def g1rrllrl : Staircase := (.node (.node (.node .empty ⟨(-65), (-3481), (some ⟨(-12154), (-6841), 0, 0⟩)⟩ .empty) ⟨(-64), 953, (some ⟨(-15069), (-2953), 0, 0⟩)⟩ .empty) ⟨(-63), 5496, (some ⟨(-18055), 1027, 0, 0⟩)⟩ (.node .empty ⟨(-62), 10149, (some ⟨(-21115), 5107, 0, 0⟩)⟩ .empty))
private theorem g1rrllrl_ok : g1rrllrl.pass checker1 = true := by decide +kernel
def g1rrllrr : Staircase := (.node (.node (.node .empty ⟨(-60), 19796, (some ⟨(-29284), 12731, 0, 0⟩)⟩ .empty) ⟨(-59), 24804, (some ⟨(-34741), 16083, 0, 0⟩)⟩ .empty) ⟨(-58), 29941, (some ⟨(-38389), 20461, 0, 0⟩)⟩ (.node .empty ⟨(-57), 35225, (some ⟨(-42140), 24962, 0, 0⟩)⟩ .empty))
private theorem g1rrllrr_ok : g1rrllrr.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := .node g1rrllrl ⟨(-61), 14912, (some ⟨(-25941), 8508, 0, 0⟩)⟩ g1rrllrr
private theorem g1rrllr_point : checker1 ⟨(-61), 14912, (some ⟨(-25941), 8508, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrllr_point,g1rrllrl_ok⟩,g1rrllrr_ok⟩
def g1rrll : Staircase := .node g1rrlll ⟨(-66), (-7814), (some ⟨(-9305), (-10639), 0, 0⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨(-66), (-7814), (some ⟨(-9305), (-10639), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrll : Staircase := (.node (.node (.node .empty ⟨(-55), 46025, none⟩ .empty) ⟨(-54), 50019, none⟩ .empty) ⟨(-53), 54190, none⟩ (.node .empty ⟨(-52), 58548, none⟩ .empty))
private theorem g1rrlrll_ok : g1rrlrll.pass checker1 = true := by decide +kernel
def g1rrlrlr : Staircase := (.node (.node (.node .empty ⟨(-50), 67865, none⟩ .empty) ⟨(-49), 72847, none⟩ .empty) ⟨(-48), 78060, none⟩ (.node .empty ⟨(-47), 83518, none⟩ .empty))
private theorem g1rrlrlr_ok : g1rrlrlr.pass checker1 = true := by decide +kernel
def g1rrlrl : Staircase := .node g1rrlrll ⟨(-51), 63103, none⟩ g1rrlrlr
private theorem g1rrlrl_point : checker1 ⟨(-51), 63103, none⟩ = true := by decide +kernel
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlrl_point,g1rrlrll_ok⟩,g1rrlrlr_ok⟩
def g1rrlrrl : Staircase := (.node (.node (.node .empty ⟨(-45), 95223, none⟩ .empty) ⟨(-44), 101500, none⟩ .empty) ⟨(-43), 108081, none⟩ (.node .empty ⟨(-42), 114984, none⟩ .empty))
private theorem g1rrlrrl_ok : g1rrlrrl.pass checker1 = true := by decide +kernel
def g1rrlrrr : Staircase := (.node (.node (.node .empty ⟨(-40), 129825, none⟩ .empty) ⟨(-39), 137803, none⟩ .empty) ⟨(-38), 146179, none⟩ (.node .empty ⟨(-37), 154976, none⟩ .empty))
private theorem g1rrlrrr_ok : g1rrlrrr.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := .node g1rrlrrl ⟨(-41), 122225, none⟩ g1rrlrrr
private theorem g1rrlrr_point : checker1 ⟨(-41), 122225, none⟩ = true := by decide +kernel
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlrr_point,g1rrlrrl_ok⟩,g1rrlrrr_ok⟩
def g1rrlr : Staircase := .node g1rrlrl ⟨(-46), 89234, none⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨(-46), 89234, none⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨(-56), 42198, none⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-56), 42198, none⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrlll : Staircase := (.node (.node (.node .empty ⟨(-35), 173918, none⟩ .empty) ⟨(-34), 184111, none⟩ .empty) ⟨(-33), 194817, none⟩ (.node .empty ⟨(-32), 206060, none⟩ .empty))
private theorem g1rrrlll_ok : g1rrrlll.pass checker1 = true := by decide +kernel
def g1rrrllr : Staircase := (.node (.node (.node .empty ⟨(-30), 230256, none⟩ .empty) ⟨(-29), 243255, none⟩ .empty) ⟨(-28), 256884, none⟩ (.node .empty ⟨(-27), 271164, none⟩ .empty))
private theorem g1rrrllr_ok : g1rrrllr.pass checker1 = true := by decide +kernel
def g1rrrll : Staircase := .node g1rrrlll ⟨(-31), 217865, none⟩ g1rrrllr
private theorem g1rrrll_point : checker1 ⟨(-31), 217865, none⟩ = true := by decide +kernel
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrll_point,g1rrrlll_ok⟩,g1rrrllr_ok⟩
def g1rrrlrl : Staircase := (.node (.node (.node .empty ⟨(-25), 301741, none⟩ .empty) ⟨(-24), 318060, none⟩ .empty) ⟨(-23), 335074, none⟩ (.node .empty ⟨(-22), 352777, none⟩ .empty))
private theorem g1rrrlrl_ok : g1rrrlrl.pass checker1 = true := by decide +kernel
def g1rrrlrr : Staircase := (.node (.node (.node .empty ⟨(-20), 390192, none⟩ .empty) ⟨(-19), 409843, none⟩ .empty) ⟨(-18), 430060, none⟩ (.node .empty ⟨(-17), 450777, none⟩ .empty))
private theorem g1rrrlrr_ok : g1rrrlrr.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := .node g1rrrlrl ⟨(-21), 371158, none⟩ g1rrrlrr
private theorem g1rrrlr_point : checker1 ⟨(-21), 371158, none⟩ = true := by decide +kernel
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrlr_point,g1rrrlrl_ok⟩,g1rrrlrr_ok⟩
def g1rrrl : Staircase := .node g1rrrll ⟨(-26), 286112, none⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨(-26), 286112, none⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrll : Staircase := (.node (.node (.node .empty ⟨(-15), 493341, none⟩ .empty) ⟨(-14), 514952, none⟩ .empty) ⟨(-13), 536584, none⟩ (.node .empty ⟨(-12), 558060, none⟩ .empty))
private theorem g1rrrrll_ok : g1rrrrll.pass checker1 = true := by decide +kernel
def g1rrrrlr : Staircase := (.node (.node (.node .empty ⟨(-10), 599717, none⟩ .empty) ⟨(-9), 603695, (some ⟨(-249282), (-117140), 0, 0⟩)⟩ .empty) ⟨(-7), 611062, (some ⟨(-163259), (-153353), 0, 0⟩)⟩ (.node .empty ⟨(-5), 617786, (some ⟨(-161336), (-154959), 0, 0⟩)⟩ .empty))
private theorem g1rrrrlr_ok : g1rrrrlr.pass checker1 = true := by decide +kernel
def g1rrrrl : Staircase := .node g1rrrrll ⟨(-11), 579180, none⟩ g1rrrrlr
private theorem g1rrrrl_point : checker1 ⟨(-11), 579180, none⟩ = true := by decide +kernel
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrrl_point,g1rrrrll_ok⟩,g1rrrrlr_ok⟩
def g1rrrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-1), 634979, (some ⟨(-157037), (-158751), 0, 0⟩)⟩ .empty) ⟨1, 645769, (some ⟨(-154684), (-160954), 0, 0⟩)⟩ .empty) ⟨3, 658148, (some ⟨(-152219), (-163353), 0, 0⟩)⟩ (.node .empty ⟨5, 672100, (some ⟨(-149686), (-165919), 0, 0⟩)⟩ .empty)) ⟨6, 679661, (some ⟨(-148407), (-167256), 0, 0⟩)⟩ (.node (.node .empty ⟨7, 687617, (some ⟨(-147130), (-168628), 0, 0⟩)⟩ .empty) ⟨8, 695964, (some ⟨(-145841), (-170028), 0, 0⟩)⟩ (.node .empty ⟨9, 704701, (some ⟨(-144556), (-171459), 0, 0⟩)⟩ .empty)))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨(-3), 625709, (some ⟨(-159261), (-156753), 0, 0⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨(-3), 625709, (some ⟨(-159261), (-156753), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨(-16), 471907, none⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨(-16), 471907, none⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-36), 164214, none⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-36), 164214, none⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-78), (-43621), (some ⟨0, (-36507), 0, (-6610)⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-78), (-43621), (some ⟨0, (-36507), 0, (-6610)⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-225), (-72940), none⟩ g1r
private theorem g1_point : checker1 ⟨(-225), (-72940), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 8 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-288), (-152921), none⟩ .empty) ⟨(-287), (-152845), none⟩ (.node .empty ⟨(-286), (-152769), none⟩ .empty)) ⟨(-285), (-152692), none⟩ (.node (.node .empty ⟨(-284), (-152614), none⟩ .empty) ⟨(-283), (-152535), none⟩ (.node .empty ⟨(-282), (-152456), none⟩ .empty)))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-280), (-152295), none⟩ .empty) ⟨(-279), (-152213), none⟩ (.node .empty ⟨(-278), (-152130), none⟩ .empty)) ⟨(-277), (-152046), none⟩ (.node (.node .empty ⟨(-276), (-151961), none⟩ .empty) ⟨(-275), (-151876), none⟩ (.node .empty ⟨(-274), (-151789), none⟩ .empty)))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-281), (-152376), none⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-281), (-152376), none⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-272), (-151614), none⟩ .empty) ⟨(-271), (-151524), none⟩ (.node .empty ⟨(-270), (-151434), none⟩ .empty)) ⟨(-269), (-151343), none⟩ (.node (.node .empty ⟨(-268), (-151251), none⟩ .empty) ⟨(-267), (-151157), none⟩ (.node .empty ⟨(-266), (-151063), none⟩ .empty)))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-264), (-150871), none⟩ .empty) ⟨(-263), (-150774), none⟩ (.node .empty ⟨(-262), (-150675), none⟩ .empty)) ⟨(-261), (-150576), none⟩ (.node (.node .empty ⟨(-260), (-150475), none⟩ .empty) ⟨(-259), (-150373), none⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-265), (-150968), none⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-265), (-150968), none⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-273), (-151702), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-273), (-151702), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-257), (-150165), none⟩ .empty) ⟨(-256), (-150060), none⟩ (.node .empty ⟨(-255), (-149953), none⟩ .empty)) ⟨(-254), (-149845), none⟩ (.node (.node .empty ⟨(-253), (-149736), none⟩ .empty) ⟨(-252), (-149626), none⟩ (.node .empty ⟨(-251), (-149514), none⟩ .empty)))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-249), (-149286), none⟩ .empty) ⟨(-248), (-149171), none⟩ (.node .empty ⟨(-247), (-149053), none⟩ .empty)) ⟨(-246), (-148935), none⟩ (.node (.node .empty ⟨(-245), (-148815), none⟩ .empty) ⟨(-244), (-148694), none⟩ (.node .empty ⟨(-243), (-148571), none⟩ .empty)))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-250), (-149401), none⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-250), (-149401), none⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-241), (-148321), none⟩ .empty) ⟨(-240), (-148193), none⟩ (.node .empty ⟨(-239), (-148064), none⟩ .empty)) ⟨(-238), (-147934), none⟩ (.node (.node .empty ⟨(-237), (-147802), none⟩ .empty) ⟨(-236), (-147668), none⟩ (.node .empty ⟨(-235), (-147532), none⟩ .empty)))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-233), (-147256), none⟩ .empty) ⟨(-232), (-147116), none⟩ (.node .empty ⟨(-231), (-146973), none⟩ .empty)) ⟨(-230), (-146829), none⟩ (.node (.node .empty ⟨(-229), (-146683), none⟩ .empty) ⟨(-228), (-146535), none⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-234), (-147395), none⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-234), (-147395), none⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-242), (-148446), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-242), (-148446), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-258), (-150270), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-258), (-150270), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-226), (-146234), none⟩ .empty) ⟨(-225), (-146080), none⟩ (.node .empty ⟨(-224), (-145924), none⟩ .empty)) ⟨(-223), (-145767), none⟩ (.node (.node .empty ⟨(-222), (-145607), none⟩ .empty) ⟨(-221), (-145445), none⟩ (.node .empty ⟨(-220), (-145281), none⟩ .empty)))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-218), (-144946), none⟩ .empty) ⟨(-217), (-144775), none⟩ (.node .empty ⟨(-216), (-144602), none⟩ .empty)) ⟨(-215), (-144427), none⟩ (.node (.node .empty ⟨(-214), (-144249), none⟩ .empty) ⟨(-213), (-144069), none⟩ (.node .empty ⟨(-212), (-143886), none⟩ .empty)))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-219), (-145115), none⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-219), (-145115), none⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-210), (-143514), none⟩ .empty) ⟨(-209), (-143323), none⟩ (.node .empty ⟨(-208), (-143130), none⟩ .empty)) ⟨(-207), (-142935), none⟩ (.node (.node .empty ⟨(-206), (-142736), none⟩ .empty) ⟨(-205), (-142535), none⟩ (.node .empty ⟨(-204), (-142331), none⟩ .empty)))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-202), (-141914), none⟩ .empty) ⟨(-201), (-141701), none⟩ (.node .empty ⟨(-200), (-141484), none⟩ .empty)) ⟨(-199), (-141265), none⟩ (.node (.node .empty ⟨(-198), (-141043), none⟩ .empty) ⟨(-197), (-140817), none⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-203), (-142124), none⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-203), (-142124), none⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-211), (-143701), none⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-211), (-143701), none⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-195), (-140355), none⟩ .empty) ⟨(-194), (-140120), none⟩ (.node .empty ⟨(-193), (-139880), none⟩ .empty)) ⟨(-192), (-139637), none⟩ (.node (.node .empty ⟨(-191), (-139390), none⟩ .empty) ⟨(-190), (-139140), none⟩ (.node .empty ⟨(-189), (-138886), none⟩ .empty)))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-187), (-138365), none⟩ .empty) ⟨(-186), (-138099), none⟩ (.node .empty ⟨(-185), (-137829), none⟩ .empty)) ⟨(-184), (-137554), none⟩ (.node (.node .empty ⟨(-183), (-137275), none⟩ .empty) ⟨(-182), (-136992), none⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-188), (-138627), none⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-188), (-138627), none⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-180), (-136412), none⟩ .empty) ⟨(-179), (-136115), none⟩ (.node .empty ⟨(-178), (-135813), none⟩ .empty)) ⟨(-177), (-135506), none⟩ (.node (.node .empty ⟨(-176), (-135194), none⟩ .empty) ⟨(-175), (-134877), none⟩ (.node .empty ⟨(-174), (-134555), none⟩ .empty)))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-172), (-133895), none⟩ .empty) ⟨(-171), (-133557), none⟩ (.node .empty ⟨(-170), (-133213), none⟩ .empty)) ⟨(-169), (-132863), none⟩ (.node (.node .empty ⟨(-168), (-132507), none⟩ .empty) ⟨(-167), (-132145), none⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-173), (-134228), none⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-173), (-134228), none⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-181), (-136704), none⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-181), (-136704), none⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-196), (-140588), none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-196), (-140588), none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-227), (-146386), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-227), (-146386), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-165), (-131402), none⟩ .empty) ⟨(-164), (-131022), none⟩ (.node .empty ⟨(-163), (-130634), none⟩ .empty)) ⟨(-162), (-130240), none⟩ (.node (.node .empty ⟨(-161), (-129838), none⟩ .empty) ⟨(-160), (-129430), none⟩ (.node .empty ⟨(-159), (-129014), none⟩ .empty)))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-157), (-128160), none⟩ .empty) ⟨(-156), (-127721), none⟩ (.node .empty ⟨(-155), (-127275), none⟩ .empty)) ⟨(-154), (-126820), none⟩ (.node (.node .empty ⟨(-153), (-126357), none⟩ .empty) ⟨(-152), (-125885), none⟩ (.node .empty ⟨(-118), (-125685), (some ⟨0, (-16711), 0, (-24626)⟩)⟩ .empty)))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-158), (-128591), none⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-158), (-128591), none⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-105), (-120325), (some ⟨(-6871), (-2379), 0, (-28637)⟩)⟩ .empty) ⟨(-102), (-116040), (some ⟨(-10696), 2562, 0, (-30125)⟩)⟩ (.node .empty ⟨(-100), (-113526), (some ⟨(-12420), 5379, 0, (-30402)⟩)⟩ .empty)) ⟨(-98), (-110717), (some ⟨(-14975), 6893, 0, (-30195)⟩)⟩ (.node (.node .empty ⟨(-96), (-107734), (some ⟨(-17304), 9182, 0, (-30141)⟩)⟩ .empty) ⟨(-94), (-104549), (some ⟨(-19864), 11746, 0, (-30146)⟩)⟩ (.node .empty ⟨(-92), (-101127), (some ⟨(-23208), 13739, 0, (-30021)⟩)⟩ .empty)))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-88), (-93614), (some ⟨(-30424), 19297, 0, (-30156)⟩)⟩ .empty) ⟨(-86), (-89397), (some ⟨(-35134), 21262, 0, (-30026)⟩)⟩ (.node .empty ⟨(-84), (-84568), (some ⟨(-41148), 20299, 0, (-29070)⟩)⟩ .empty)) ⟨(-82), (-79142), (some ⟨(-47293), 18618, 0, (-27809)⟩)⟩ (.node (.node .empty ⟨(-80), (-73045), (some ⟨(-52835), 18325, 0, (-26830)⟩)⟩ .empty) ⟨(-78), (-66489), (some ⟨(-57898), 20951, 0, (-26683)⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-90), (-97509), (some ⟨(-26365), 16888, 0, (-30172)⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-90), (-97509), (some ⟨(-26365), 16888, 0, (-30172)⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-109), (-122028), (some ⟨(-4075), (-10887), 0, (-26347)⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-109), (-122028), (some ⟨(-4075), (-10887), 0, (-26347)⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨(-74), (-51965), (some ⟨(-69106), 30183, 0, (-27783)⟩)⟩ .empty) ⟨(-73), (-48031), (some ⟨(-72463), 31552, 0, (-27769)⟩)⟩ (.node .empty ⟨(-72), (-44009), (some ⟨(-75895), 34596, 0, (-28392)⟩)⟩ .empty)) ⟨(-71), (-39862), (some ⟨(-79649), 35895, 0, (-28391)⟩)⟩ (.node (.node .empty ⟨(-70), (-35513), (some ⟨(-83713), 39182, 0, (-29225)⟩)⟩ .empty) ⟨(-69), (-31018), (some ⟨(-88110), 41775, 0, (-29855)⟩)⟩ (.node .empty ⟨(-68), (-26226), (some ⟨(-95135), 53157, 0, (-34707)⟩)⟩ .empty)))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨(-66), (-15720), (some ⟨(-110128), 66119, 0, (-40970)⟩)⟩ .empty) ⟨(-65), (-11016), (some ⟨(-115638), 66119, 0, (-40970)⟩)⟩ (.node .empty ⟨(-64), (-6084), (some ⟨(-121148), 66119, 0, (-40970)⟩)⟩ .empty)) ⟨(-63), (-921), (some ⟨(-126658), 66119, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-62), 4471, (some ⟨(-132168), 66119, 0, (-40970)⟩)⟩ .empty) ⟨(-61), 10093, (some ⟨(-137678), 66119, 0, (-40970)⟩)⟩ (.node .empty ⟨(-60), 15946, (some ⟨(-143187), 66119, 0, (-40970)⟩)⟩ .empty)))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨(-67), (-20193), (some ⟨(-104618), 66119, 0, (-40970)⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-67), (-20193), (some ⟨(-104618), 66119, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨(-58), 28337, (some ⟨(-154207), 66119, 0, (-40970)⟩)⟩ .empty) ⟨(-57), 34877, (some ⟨(-159717), 66119, 0, (-40970)⟩)⟩ (.node .empty ⟨(-56), 41646, (some ⟨(-165227), 66119, 0, (-40970)⟩)⟩ .empty)) ⟨(-55), 48645, (some ⟨(-170737), 66119, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-54), 55868, (some ⟨(-176195), 66164, 0, (-40970)⟩)⟩ .empty) ⟨(-53), 63325, (some ⟨(-181708), 66164, 0, (-40970)⟩)⟩ (.node .empty ⟨(-52), 70807, (some ⟨(-185703), 67623, 0, (-40970)⟩)⟩ .empty)))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨(-50), 88475, none⟩ .empty) ⟨(-49), 95507, none⟩ (.node .empty ⟨(-48), 102787, none⟩ .empty)) ⟨(-47), 110325, none⟩ (.node (.node .empty ⟨(-46), 118128, none⟩ .empty) ⟨(-45), 126205, none⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨(-51), 78501, (some ⟨(-189884), 69077, 0, (-40970)⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨(-51), 78501, (some ⟨(-189884), 69077, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨(-59), 22026, (some ⟨(-148697), 66119, 0, (-40970)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-59), 22026, (some ⟨(-148697), 66119, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-76), (-59464), (some ⟨(-63436), 23715, 0, (-26576)⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-76), (-59464), (some ⟨(-63436), 23715, 0, (-26576)⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨(-43), 143218, none⟩ .empty) ⟨(-42), 152170, none⟩ (.node .empty ⟨(-41), 161429, none⟩ .empty)) ⟨(-40), 171004, none⟩ (.node (.node .empty ⟨(-39), 180902, none⟩ .empty) ⟨(-38), 191128, none⟩ (.node .empty ⟨(-37), 201690, none⟩ .empty)))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨(-35), 223836, none⟩ .empty) ⟨(-34), 235427, none⟩ (.node .empty ⟨(-33), 247365, none⟩ .empty)) ⟨(-32), 259650, none⟩ (.node (.node .empty ⟨(-31), 272278, none⟩ .empty) ⟨(-30), 285243, none⟩ (.node .empty ⟨(-29), 298539, none⟩ .empty)))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨(-36), 212591, none⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨(-36), 212591, none⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨(-27), 326073, none⟩ .empty) ⟨(-26), 340278, none⟩ (.node .empty ⟨(-25), 354747, none⟩ .empty)) ⟨(-24), 369454, none⟩ (.node (.node .empty ⟨(-23), 384366, none⟩ .empty) ⟨(-22), 399446, none⟩ (.node .empty ⟨(-21), 414652, none⟩ .empty)))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨(-19), 432329, (some ⟨(-220819), (-103369), 0, (-919)⟩)⟩ .empty) ⟨(-18), 438412, (some ⟨(-219905), (-102314), 0, (-1906)⟩)⟩ (.node .empty ⟨(-17), 444646, (some ⟨(-218766), (-101715), 0, (-2727)⟩)⟩ .empty)) ⟨(-16), 450995, (some ⟨(-217342), (-101464), 0, (-3440)⟩)⟩ (.node (.node .empty ⟨(-15), 457419, (some ⟨(-215625), (-101559), 0, (-4046)⟩)⟩ .empty) ⟨(-14), 463888, (some ⟨(-212899), (-100699), 0, (-5240)⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨(-20), 426433, (some ⟨(-220853), (-103534), 0, (-488)⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨(-20), 426433, (some ⟨(-220853), (-103534), 0, (-488)⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨(-28), 312154, none⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-28), 312154, none⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨(-12), 476770, (some ⟨(-209258), (-105305), 0, (-4558)⟩)⟩ .empty) ⟨(-11), 483280, (some ⟨(-205435), (-105487), 0, (-5475)⟩)⟩ (.node .empty ⟨(-10), 489691, (some ⟨(-201260), (-106082), 0, (-6256)⟩)⟩ .empty)) ⟨(-9), 495971, (some ⟨(-198094), (-110080), 0, (-5459)⟩)⟩ (.node (.node .empty ⟨(-8), 502048, (some ⟨(-193048), (-111279), 0, (-6096)⟩)⟩ .empty) ⟨(-7), 507856, (some ⟨(-188730), (-116022), 0, (-5176)⟩)⟩ (.node .empty ⟨(-6), 513345, (some ⟨(-183708), (-121197), 0, (-4188)⟩)⟩ .empty)))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨(-3), 527133, (some ⟨(-163996), (-141449), 0, 0⟩)⟩ .empty) ⟨(-1), 536296, (some ⟨(-144482), (-122133), 0, (-10235)⟩)⟩ (.node .empty ⟨0, 542587, (some ⟨(-136376), (-109409), 0, (-15373)⟩)⟩ .empty)) ⟨1, 548981, (some ⟨(-129565), (-99935), 0, (-18905)⟩)⟩ (.node (.node .empty ⟨2, 555232, (some ⟨(-123707), (-92279), 0, (-21606)⟩)⟩ .empty) ⟨3, 561278, (some ⟨(-118543), (-85855), 0, (-23767)⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨(-5), 518441, (some ⟨(-177913), (-126830), 0, (-3130)⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨(-5), 518441, (some ⟨(-177913), (-126830), 0, (-3130)⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨5, 572674, (some ⟨(-108706), (-78916), 0, (-25552)⟩)⟩ .empty) ⟨6, 577995, (some ⟨(-104019), (-77047), 0, (-25813)⟩)⟩ (.node .empty ⟨7, 583083, (some ⟨(-99591), (-75414), 0, (-26012)⟩)⟩ .empty)) ⟨8, 587964, (some ⟨(-95229), (-74392), 0, (-25965)⟩)⟩ (.node (.node .empty ⟨9, 592775, (some ⟨(-91089), (-73499), 0, (-25893)⟩)⟩ .empty) ⟨10, 597498, (some ⟨(-87371), (-72307), 0, (-26010)⟩)⟩ (.node .empty ⟨11, 602057, (some ⟨(-83413), (-72157), 0, (-25645)⟩)⟩ .empty)))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨13, 610818, (some ⟨(-76698), (-70938), 0, (-25493)⟩)⟩ .empty) ⟨14, 615034, (some ⟨(-73463), (-70758), 0, (-25251)⟩)⟩ (.node .empty ⟨15, 619166, (some ⟨(-70365), (-70726), 0, (-24965)⟩)⟩ .empty)) ⟨16, 623213, (some ⟨(-67412), (-70864), 0, (-24634)⟩)⟩ (.node (.node .empty ⟨17, 627194, (some ⟨(-64859), (-70680), 0, (-24525)⟩)⟩ .empty) ⟨18, 631133, (some ⟨(-62422), (-70609), 0, (-24391)⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨12, 606498, (some ⟨(-80088), (-71251), 0, (-25703)⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨12, 606498, (some ⟨(-80088), (-71251), 0, (-25703)⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨4, 567098, (some ⟨(-113569), (-81507), 0, (-25019)⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨4, 567098, (some ⟨(-113569), (-81507), 0, (-25019)⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨(-13), 470344, (some ⟨(-211090), (-102490), 0, (-5115)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨(-13), 470344, (some ⟨(-211090), (-102490), 0, (-5115)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-44), 134566, none⟩ g2rr
private theorem g2r_point : checker2 ⟨(-44), 134566, none⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-166), (-131777), none⟩ g2r
private theorem g2_point : checker2 ⟨(-166), (-131777), none⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 8 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-192), (-209999), none⟩ .empty) ⟨(-191), (-209640), none⟩ .empty) ⟨(-190), (-209275), none⟩ (.node .empty ⟨(-189), (-208905), none⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-187), (-208149), none⟩ .empty) ⟨(-186), (-207762), none⟩ .empty) ⟨(-185), (-207369), none⟩ (.node .empty ⟨(-184), (-206971), none⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-188), (-208530), none⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-188), (-208530), none⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-182), (-206155), none⟩ .empty) ⟨(-181), (-205737), none⟩ .empty) ⟨(-180), (-205313), none⟩ (.node .empty ⟨(-179), (-204883), none⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-177), (-204001), none⟩ .empty) ⟨(-176), (-203549), none⟩ .empty) ⟨(-175), (-203091), none⟩ (.node .empty ⟨(-174), (-202625), none⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-178), (-204445), none⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-178), (-204445), none⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-183), (-206566), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-183), (-206566), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-172), (-201670), none⟩ .empty) ⟨(-171), (-201181), none⟩ .empty) ⟨(-170), (-200684), none⟩ (.node .empty ⟨(-169), (-200179), none⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-167), (-199144), none⟩ .empty) ⟨(-166), (-198613), none⟩ .empty) ⟨(-165), (-198073), none⟩ (.node .empty ⟨(-164), (-197524), none⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-168), (-199666), none⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-168), (-199666), none⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-162), (-196399), none⟩ .empty) ⟨(-161), (-195821), none⟩ .empty) ⟨(-160), (-195234), none⟩ (.node .empty ⟨(-159), (-194637), none⟩ .empty)) ⟨(-158), (-194029), none⟩ (.node (.node .empty ⟨(-157), (-193410), none⟩ .empty) ⟨(-156), (-192781), none⟩ (.node .empty ⟨(-155), (-192140), none⟩ .empty)))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-163), (-196966), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-163), (-196966), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-173), (-202151), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-173), (-202151), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-153), (-190825), none⟩ .empty) ⟨(-152), (-190149), none⟩ .empty) ⟨(-151), (-189462), none⟩ (.node .empty ⟨(-150), (-188762), none⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-148), (-187323), none⟩ .empty) ⟨(-147), (-186583), none⟩ .empty) ⟨(-146), (-185830), none⟩ (.node .empty ⟨(-145), (-185063), none⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-149), (-188049), none⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-149), (-188049), none⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-143), (-183485), none⟩ .empty) ⟨(-142), (-182673), none⟩ .empty) ⟨(-141), (-181846), none⟩ (.node .empty ⟨(-140), (-181003), none⟩ .empty)) ⟨(-139), (-180144), none⟩ (.node (.node .empty ⟨(-138), (-179268), none⟩ .empty) ⟨(-137), (-178375), none⟩ (.node .empty ⟨(-136), (-177465), none⟩ .empty)))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-144), (-184281), none⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-144), (-184281), none⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-134), (-175590), none⟩ .empty) ⟨(-133), (-174624), none⟩ .empty) ⟨(-132), (-173639), none⟩ (.node .empty ⟨(-131), (-172634), none⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-129), (-170562), none⟩ .empty) ⟨(-128), (-169494), none⟩ .empty) ⟨(-127), (-168404), none⟩ (.node .empty ⟨(-105), (-167591), (some ⟨(-23907), 13944, 0, (-34115)⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-130), (-171609), none⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-130), (-171609), none⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-97), (-153700), (some ⟨(-39362), 17639, 0, (-33505)⟩)⟩ .empty) ⟨(-95), (-148979), (some ⟨(-43096), 19127, 0, (-33439)⟩)⟩ .empty) ⟨(-93), (-143998), (some ⟨(-47320), 20364, 0, (-33313)⟩)⟩ (.node .empty ⟨(-91), (-138704), (some ⟨(-52625), 20417, 0, (-32895)⟩)⟩ .empty)) ⟨(-89), (-132806), (some ⟨(-57356), 21326, 0, (-32647)⟩)⟩ (.node (.node .empty ⟨(-87), (-126433), (some ⟨(-61742), 23065, 0, (-32589)⟩)⟩ .empty) ⟨(-85), (-119651), (some ⟨(-66148), 25295, 0, (-32661)⟩)⟩ (.node .empty ⟨(-83), (-112432), (some ⟨(-70606), 28075, 0, (-32896)⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-100), (-159046), (some ⟨(-32121), 17434, 0, (-33990)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-100), (-159046), (some ⟨(-32121), 17434, 0, (-33990)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-135), (-176537), none⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-135), (-176537), none⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-154), (-191488), none⟩ g3lr
private theorem g3l_point : checker3 ⟨(-154), (-191488), none⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-79), (-96213), (some ⟨(-81231), 32896, 0, (-33231)⟩)⟩ .empty) ⟨(-77), (-88277), (some ⟨(-94604), 49093, 0, (-40970)⟩)⟩ .empty) ⟨(-74), (-75545), (some ⟨(-106439), 49359, 0, (-40970)⟩)⟩ (.node .empty ⟨(-71), (-61449), (some ⟨(-118688), 49421, 0, (-40970)⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-67), (-23461), none⟩ .empty) ⟨(-66), (-18601), none⟩ .empty) ⟨(-65), (-13600), none⟩ (.node .empty ⟨(-64), (-8457), none⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-68), (-45723), (some ⟨(-129791), 50341, 0, (-40970)⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-68), (-45723), (some ⟨(-129791), 50341, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-62), 2278, none⟩ .empty) ⟨(-61), 7878, none⟩ .empty) ⟨(-60), 13640, none⟩ (.node .empty ⟨(-59), 19567, none⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-57), 31938, none⟩ .empty) ⟨(-56), 38391, none⟩ .empty) ⟨(-55), 45028, none⟩ (.node .empty ⟨(-54), 51855, none⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-58), 25665, none⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-58), 25665, none⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-63), (-3165), none⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-63), (-3165), none⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-52), 66094, none⟩ .empty) ⟨(-51), 73515, none⟩ .empty) ⟨(-50), 81144, none⟩ (.node .empty ⟨(-49), 88983, none⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-47), 105311, none⟩ .empty) ⟨(-46), 113806, none⟩ .empty) ⟨(-45), 122526, none⟩ (.node .empty ⟨(-44), 131473, none⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-48), 97038, none⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-48), 97038, none⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-42), 150057, none⟩ .empty) ⟨(-41), 159695, none⟩ .empty) ⟨(-40), 169565, none⟩ (.node .empty ⟨(-39), 179665, none⟩ .empty)) ⟨(-38), 189994, none⟩ (.node (.node .empty ⟨(-37), 200548, none⟩ .empty) ⟨(-36), 211323, none⟩ (.node .empty ⟨(-35), 222315, none⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-43), 140650, none⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-43), 140650, none⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-53), 58875, none⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-53), 58875, none⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨(-33), 244915, none⟩ .empty) ⟨(-32), 256506, none⟩ .empty) ⟨(-31), 268275, none⟩ (.node .empty ⟨(-30), 271595, (some ⟨(-192248), (-57378), 0, (-16132)⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨(-26), 297483, (some ⟨(-190299), (-61840), 0, (-15938)⟩)⟩ .empty) ⟨(-24), 310247, (some ⟨(-187265), (-63962), 0, (-16247)⟩)⟩ .empty) ⟨(-22), 321684, (some ⟨(-184708), (-65531), 0, (-16662)⟩)⟩ (.node .empty ⟨(-20), 333904, (some ⟨(-181390), (-65374), 0, (-17898)⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨(-28), 284467, (some ⟨(-191687), (-59208), 0, (-16141)⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨(-28), 284467, (some ⟨(-191687), (-59208), 0, (-16141)⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-16), 360289, (some ⟨(-171729), (-63228), 0, (-21184)⟩)⟩ .empty) ⟨(-14), 373711, (some ⟨(-165269), (-59527), 0, (-23664)⟩)⟩ .empty) ⟨(-12), 387332, (some ⟨(-156815), (-50739), 0, (-27529)⟩)⟩ (.node .empty ⟨(-10), 399973, (some ⟨(-149128), (-42867), 0, (-30545)⟩)⟩ .empty)) ⟨(-9), 406061, (some ⟨(-147103), (-43149), 0, (-30713)⟩)⟩ (.node (.node .empty ⟨(-8), 411995, (some ⟨(-145561), (-45063), 0, (-30426)⟩)⟩ .empty) ⟨(-7), 417851, (some ⟨(-143776), (-47087), 0, (-30126)⟩)⟩ (.node .empty ⟨(-6), 423609, (some ⟨(-141730), (-49235), 0, (-29811)⟩)⟩ .empty)))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨(-18), 347220, (some ⟨(-176724), (-64071), 0, (-19684)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨(-18), 347220, (some ⟨(-176724), (-64071), 0, (-19684)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨(-4), 434750, (some ⟨(-136772), (-53914), 0, (-29134)⟩)⟩ .empty) ⟨(-3), 440083, (some ⟨(-133816), (-56470), 0, (-28770)⟩)⟩ .empty) ⟨(-2), 445225, (some ⟨(-130508), (-59172), 0, (-28389)⟩)⟩ (.node .empty ⟨(-1), 450146, (some ⟨(-126822), (-62042), 0, (-27987)⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨1, 459514, (some ⟨(-118209), (-68292), 0, (-27125)⟩)⟩ .empty) ⟨2, 464205, (some ⟨(-113369), (-71635), 0, (-26668)⟩)⟩ .empty) ⟨4, 472098, (some ⟨(-105420), (-69046), 0, (-27266)⟩)⟩ (.node .empty ⟨6, 480330, (some ⟨(-98611), (-65573), 0, (-27986)⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨0, 454814, (some ⟨(-122730), (-65079), 0, (-27566)⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨0, 454814, (some ⟨(-122730), (-65079), 0, (-27566)⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrr : Staircase := (.node (.node (.node (.node .empty ⟨10, 495421, (some ⟨(-87161), (-60113), 0, (-29135)⟩)⟩ .empty) ⟨12, 502310, (some ⟨(-82228), (-57899), 0, (-29607)⟩)⟩ .empty) ⟨14, 508876, (some ⟨(-77737), (-55982), 0, (-30020)⟩)⟩ (.node .empty ⟨16, 515270, (some ⟨(-73475), (-54847), 0, (-30149)⟩)⟩ .empty)) ⟨19, 524673, (some ⟨(-66323), (-58017), 0, (-28147)⟩)⟩ (.node (.node .empty ⟨22, 535455, (some ⟨(-60583), (-56241), 0, (-28532)⟩)⟩ .empty) ⟨24, 542373, (some ⟨(-56445), (-56408), 0, (-28143)⟩)⟩ (.node .empty ⟨26, 547938, (some ⟨(-52375), (-55454), 0, (-28247)⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨8, 488082, (some ⟨(-92571), (-62635), 0, (-28602)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨8, 488082, (some ⟨(-92571), (-62635), 0, (-28602)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨(-5), 429250, (some ⟨(-139402), (-51506), 0, (-29481)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨(-5), 429250, (some ⟨(-139402), (-51506), 0, (-29481)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-34), 233515, none⟩ g3rr
private theorem g3r_point : checker3 ⟨(-34), 233515, none⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-81), (-104643), (some ⟨(-75588), 30705, 0, (-33116)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-81), (-104643), (some ⟨(-75588), 30705, 0, (-33116)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 8 c d
def g4llll : Staircase := (.node (.node (.node .empty ⟨(-96), (-167760), none⟩ .empty) ⟨(-95), (-165062), none⟩ .empty) ⟨(-94), (-162302), none⟩ (.node .empty ⟨(-93), (-159477), none⟩ .empty))
private theorem g4llll_ok : g4llll.pass checker4 = true := by decide +kernel
def g4lllr : Staircase := (.node (.node (.node .empty ⟨(-91), (-153626), none⟩ .empty) ⟨(-90), (-150597), none⟩ .empty) ⟨(-89), (-147495), none⟩ (.node .empty ⟨(-88), (-144320), none⟩ .empty))
private theorem g4lllr_ok : g4lllr.pass checker4 = true := by decide +kernel
def g4lll : Staircase := .node g4llll ⟨(-92), (-156586), none⟩ g4lllr
private theorem g4lll_point : checker4 ⟨(-92), (-156586), none⟩ = true := by decide +kernel
private theorem g4lll_ok : g4lll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lll_point,g4llll_ok⟩,g4lllr_ok⟩
def g4llrl : Staircase := (.node (.node (.node .empty ⟨(-86), (-137739), none⟩ .empty) ⟨(-85), (-134329), none⟩ .empty) ⟨(-84), (-130836), none⟩ (.node .empty ⟨(-83), (-127259), none⟩ .empty))
private theorem g4llrl_ok : g4llrl.pass checker4 = true := by decide +kernel
def g4llrr : Staircase := (.node (.node (.node .empty ⟨(-81), (-119841), none⟩ .empty) ⟨(-80), (-115995), none⟩ .empty) ⟨(-79), (-112054), none⟩ (.node .empty ⟨(-78), (-108017), none⟩ .empty))
private theorem g4llrr_ok : g4llrr.pass checker4 = true := by decide +kernel
def g4llr : Staircase := .node g4llrl ⟨(-82), (-123595), none⟩ g4llrr
private theorem g4llr_point : checker4 ⟨(-82), (-123595), none⟩ = true := by decide +kernel
private theorem g4llr_ok : g4llr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4llr_point,g4llrl_ok⟩,g4llrr_ok⟩
def g4ll : Staircase := .node g4lll ⟨(-87), (-141069), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-87), (-141069), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrll : Staircase := (.node (.node (.node .empty ⟨(-76), (-99641), none⟩ .empty) ⟨(-75), (-95296), none⟩ .empty) ⟨(-74), (-90844), none⟩ (.node .empty ⟨(-73), (-86282), none⟩ .empty))
private theorem g4lrll_ok : g4lrll.pass checker4 = true := by decide +kernel
def g4lrlr : Staircase := (.node (.node (.node .empty ⟨(-71), (-76813), none⟩ .empty) ⟨(-70), (-71902), none⟩ .empty) ⟨(-69), (-66868), none⟩ (.node .empty ⟨(-68), (-61709), none⟩ .empty))
private theorem g4lrlr_ok : g4lrlr.pass checker4 = true := by decide +kernel
def g4lrl : Staircase := .node g4lrll ⟨(-72), (-81606), none⟩ g4lrlr
private theorem g4lrl_point : checker4 ⟨(-72), (-81606), none⟩ = true := by decide +kernel
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lrl_point,g4lrll_ok⟩,g4lrlr_ok⟩
def g4lrr : Staircase := (.node (.node (.node (.node .empty ⟨(-66), (-51003), none⟩ .empty) ⟨(-65), (-45450), none⟩ .empty) ⟨(-64), (-39760), none⟩ (.node .empty ⟨(-63), (-33929), none⟩ .empty)) ⟨(-62), (-27955), none⟩ (.node (.node .empty ⟨(-61), (-21834), none⟩ .empty) ⟨(-60), (-15564), none⟩ (.node .empty ⟨(-59), (-9142), none⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-67), (-56421), none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-67), (-56421), none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-77), (-103880), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-77), (-103880), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rlll : Staircase := (.node (.node (.node .empty ⟨(-57), 4169, none⟩ .empty) ⟨(-56), 11064, none⟩ .empty) ⟨(-55), 18122, none⟩ (.node .empty ⟨(-54), 25344, none⟩ .empty))
private theorem g4rlll_ok : g4rlll.pass checker4 = true := by decide +kernel
def g4rllr : Staircase := (.node (.node (.node .empty ⟨(-52), 40292, none⟩ .empty) ⟨(-51), 48020, none⟩ .empty) ⟨(-50), 55921, none⟩ (.node .empty ⟨(-49), 63994, none⟩ .empty))
private theorem g4rllr_ok : g4rllr.pass checker4 = true := by decide +kernel
def g4rll : Staircase := .node g4rlll ⟨(-53), 32733, none⟩ g4rllr
private theorem g4rll_point : checker4 ⟨(-53), 32733, none⟩ = true := by decide +kernel
private theorem g4rll_ok : g4rll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rll_point,g4rlll_ok⟩,g4rllr_ok⟩
def g4rlr : Staircase := (.node (.node (.node (.node .empty ⟨(-47), 80661, none⟩ .empty) ⟨(-46), 89254, none⟩ .empty) ⟨(-45), 98020, none⟩ (.node .empty ⟨(-44), 106957, none⟩ .empty)) ⟨(-43), 116064, none⟩ (.node (.node .empty ⟨(-42), 125338, none⟩ .empty) ⟨(-41), 134775, none⟩ (.node .empty ⟨(-40), 144372, none⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-48), 72240, none⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-48), 72240, none⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrll : Staircase := (.node (.node (.node .empty ⟨(-35), 168761, (some ⟨(-170720), (-32065), 0, (-25834)⟩)⟩ .empty) ⟨(-33), 181115, (some ⟨(-170096), (-32811), 0, (-26230)⟩)⟩ .empty) ⟨(-31), 193257, (some ⟨(-168725), (-33110), 0, (-26902)⟩)⟩ (.node .empty ⟨(-29), 205163, (some ⟨(-167021), (-33698), 0, (-27455)⟩)⟩ .empty))
private theorem g4rrll_ok : g4rrll.pass checker4 = true := by decide +kernel
def g4rrlr : Staircase := (.node (.node (.node .empty ⟨(-25), 228349, (some ⟨(-162171), (-34920), 0, (-28568)⟩)⟩ .empty) ⟨(-23), 239756, (some ⟨(-159220), (-36200), 0, (-28865)⟩)⟩ .empty) ⟨(-21), 251796, (some ⟨(-155787), (-37654), 0, (-29112)⟩)⟩ (.node .empty ⟨(-19), 263593, (some ⟨(-151843), (-39268), 0, (-29316)⟩)⟩ .empty))
private theorem g4rrlr_ok : g4rrlr.pass checker4 = true := by decide +kernel
def g4rrl : Staircase := .node g4rrll ⟨(-27), 216828, (some ⟨(-164935), (-34539), 0, (-27913)⟩)⟩ g4rrlr
private theorem g4rrl_point : checker4 ⟨(-27), 216828, (some ⟨(-164935), (-34539), 0, (-27913)⟩)⟩ = true := by decide +kernel
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rrl_point,g4rrll_ok⟩,g4rrlr_ok⟩
def g4rrr : Staircase := (.node (.node (.node (.node .empty ⟨(-15), 286483, (some ⟨(-142613), (-40586), 0, (-30290)⟩)⟩ .empty) ⟨(-13), 297429, (some ⟨(-137782), (-40271), 0, (-30983)⟩)⟩ .empty) ⟨(-11), 310874, (some ⟨(-132786), (-40699), 0, (-31420)⟩)⟩ (.node .empty ⟨(-8), 326840, (some ⟨(-126364), (-38619), 0, (-31900)⟩)⟩ .empty)) ⟨(-5), 341271, (some ⟨(-120896), (-36795), 0, (-32318)⟩)⟩ (.node (.node .empty ⟨(-1), 359282, (some ⟨(-114174), (-35974), 0, (-32595)⟩)⟩ .empty) ⟨4, 382100, (some ⟨(-105338), (-37158), 0, (-32582)⟩)⟩ (.node .empty ⟨12, 414010, (some ⟨(-86969), (-43176), 0, (-31962)⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-17), 275372, (some ⟨(-147335), (-39872), 0, (-29841)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-17), 275372, (some ⟨(-147335), (-39872), 0, (-29841)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-38), 150619, (some ⟨(-170387), (-31136), 0, (-25356)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-38), 150619, (some ⟨(-170387), (-31136), 0, (-25356)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-58), (-2565), none⟩ g4r
private theorem g4_point : checker4 ⟨(-58), (-2565), none⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box040
