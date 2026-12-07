module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box039
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨15000,20000,17000,20000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1lll : Staircase := (.node (.node (.node .empty ⟨(-36), (-69649), (some ⟨11520, (-15360), (-15840), (-20970)⟩)⟩ .empty) ⟨(-31), (-69646), (some ⟨18780, (-25040), (-25822), (-8366)⟩)⟩ .empty) ⟨(-28), (-69156), (some ⟨20195, (-23356), (-35175), 0⟩)⟩ (.node .empty ⟨(-26), (-65736), (some ⟨21587, (-23017), (-43920), 8349⟩)⟩ .empty))
private theorem g1lll_ok : g1lll.pass checker1 = true := by decide +kernel
def g1llr : Staircase := (.node (.node (.node .empty ⟨(-22), (-54066), (some ⟨30457, (-31782), (-73762), 40203⟩)⟩ .empty) ⟨(-20), (-43904), (some ⟨41566, (-43373), (-100666), 69810⟩)⟩ .empty) ⟨(-18), (-28043), (some ⟨58904, (-61465), (-142653), 116017⟩)⟩ (.node .empty ⟨(-17), (-16901), (some ⟨53681, (-54804), (-164949), 136683⟩)⟩ .empty))
private theorem g1llr_ok : g1llr.pass checker1 = true := by decide +kernel
def g1ll : Staircase := .node g1lll ⟨(-24), (-60932), (some ⟨27983, (-29838), (-56935), 22963⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-24), (-60932), (some ⟨27983, (-29838), (-56935), 22963⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrl : Staircase := (.node (.node (.node .empty ⟨(-15), 15952, (some ⟨61889, (-60646), (-239039), 211788⟩)⟩ .empty) ⟨(-14), 40668, (some ⟨51733, (-49663), (-284120), 254318⟩)⟩ .empty) ⟨(-13), 73288, (some ⟨44682, (-41245), (-346056), 314135⟩)⟩ (.node .empty ⟨(-12), 117520, (some ⟨15015, (-13347), (-412301), 374225⟩)⟩ .empty))
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := (.node (.node (.node .empty ⟨(-10), 263660, (some ⟨0, 0, (-691200), 650230⟩)⟩ .empty) ⟨(-9), 392135, (some ⟨0, 0, (-948148), 907178⟩)⟩ .empty) ⟨(-8), 475584, (some ⟨(-495727), 165242, (-40970), 0⟩)⟩ (.node .empty ⟨(-7), 527243, none⟩ .empty))
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by decide +kernel
def g1lr : Staircase := .node g1lrl ⟨(-11), 177715, (some ⟨0, 0, (-519309), 478339⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-11), 177715, (some ⟨0, 0, (-519309), 478339⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-16), (-2595), (some ⟨50164, (-49157), (-193753), 163903⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-16), (-2595), (some ⟨50164, (-49157), (-193753), 163903⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rll : Staircase := (.node (.node (.node .empty ⟨(-5), 591437, (some ⟨(-212943), (-240990), 0, 42679⟩)⟩ .empty) ⟨(-4), 595798, (some ⟨(-211708), (-245801), 0, 44001⟩)⟩ .empty) ⟨(-3), 601306, (some ⟨(-204795), (-257456), (-2848), 49802⟩)⟩ (.node .empty ⟨(-1), 612387, (some ⟨(-159641), (-285073), (-23677), 72189⟩)⟩ .empty))
private theorem g1rll_ok : g1rll.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := (.node (.node (.node .empty ⟨1, 624837, (some ⟨(-115038), (-309425), (-47903), 97216⟩)⟩ .empty) ⟨2, 631970, (some ⟨(-88699), (-312511), (-60432), 106032⟩)⟩ .empty) ⟨3, 639649, (some ⟨(-69273), (-322224), (-68957), 114602⟩)⟩ (.node .empty ⟨4, 647796, (some ⟨(-45653), (-312797), (-74617), 112737⟩)⟩ .empty))
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by decide +kernel
def g1rl : Staircase := .node g1rll ⟨0, 618225, (some ⟨(-136552), (-297931), (-36263), 85275⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨0, 618225, (some ⟨(-136552), (-297931), (-36263), 85275⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrl : Staircase := (.node (.node (.node .empty ⟨6, 664751, (some ⟨3946, (-308206), (-96037), 125360⟩)⟩ .empty) ⟨7, 673370, (some ⟨23436, (-290660), (-97961), 119014⟩)⟩ .empty) ⟨8, 681735, (some ⟨45898, (-269794), (-106889), 119157⟩)⟩ (.node .empty ⟨9, 689722, (some ⟨57661, (-241663), (-102509), 105503⟩)⟩ .empty))
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := (.node (.node (.node .empty ⟨11, 704004, (some ⟨75634, (-202009), (-96146), 87269⟩)⟩ .empty) ⟨12, 711358, (some ⟨92819, (-212585), (-105235), 97763⟩)⟩ .empty) ⟨14, 720448, (some ⟨31948, (-55176), (-32440), 1⟩)⟩ (.node .empty ⟨18, 726021, (some ⟨33151, (-38301), (-35277), 0⟩)⟩ .empty))
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by decide +kernel
def g1rr : Staircase := .node g1rrl ⟨10, 697119, (some ⟨63840, (-206937), (-93793), 87012⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨10, 697119, (some ⟨63840, (-206937), (-93793), 87012⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨5, 656185, (some ⟨(-16908), (-307643), (-88840), 120959⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨5, 656185, (some ⟨(-16908), (-307643), (-88840), 120959⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-6), 570351, none⟩ g1r
private theorem g1_point : checker1 ⟨(-6), 570351, none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2lll : Staircase := (.node (.node (.node .empty ⟨(-56), (-139297), (some ⟨4592, (-6122), (-6314), (-32998)⟩)⟩ .empty) ⟨(-43), (-139296), (some ⟨9454, (-12606), (-13000), (-24556)⟩)⟩ (.node .empty ⟨(-38), (-139203), (some ⟨15964, (-21288), (-21952), (-13252)⟩)⟩ .empty)) ⟨(-35), (-137057), (some ⟨16744, (-21135), (-30351), (-4970)⟩)⟩ (.node (.node .empty ⟨(-33), (-134230), (some ⟨12738, (-14840), (-37253), 0⟩)⟩ .empty) ⟨(-31), (-126522), (some ⟨7291, (-8734), (-46346), 7483⟩)⟩ .empty))
private theorem g2lll_ok : g2lll.pass checker2 = true := by decide +kernel
def g2llr : Staircase := (.node (.node (.node .empty ⟨(-27), (-99473), (some ⟨(-4743), (-666), (-78559), 38099⟩)⟩ .empty) ⟨(-25), (-73756), (some ⟨(-12022), 2671, (-109839), 68869⟩)⟩ .empty) ⟨(-23), (-34793), (some ⟨(-21540), 5275, (-161342), 120372⟩)⟩ (.node (.node .empty ⟨(-22), (-9899), (some ⟨(-28901), 7539, (-198824), 157854⟩)⟩ .empty) ⟨(-21), 21535, (some ⟨(-39378), 11251, (-247826), 206856⟩)⟩ .empty))
private theorem g2llr_ok : g2llr.pass checker2 = true := by decide +kernel
def g2ll : Staircase := .node g2lll ⟨(-29), (-114944), (some ⟨7277, (-11048), (-61278), 23102⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-29), (-114944), (some ⟨7277, (-11048), (-61278), 23102⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrl : Staircase := (.node (.node (.node .empty ⟨(-19), 127987, (some ⟨(-74590), 26326, (-400824), 359854⟩)⟩ .empty) ⟨(-18), 188511, (some ⟨(-217463), 79077, (-222934), 181964⟩)⟩ (.node .empty ⟨(-17), 230083, (some ⟨(-332916), 110972, (-40970), 0⟩)⟩ .empty)) ⟨(-16), 267534, (some ⟨(-347269), 103566, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-15), 309825, none⟩ .empty) ⟨(-14), 336736, none⟩ .empty))
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := (.node (.node (.node .empty ⟨(-12), 394036, none⟩ .empty) ⟨(-11), 405831, (some ⟨(-208918), (-158940), 0, 18547⟩)⟩ .empty) ⟨(-10), 413881, (some ⟨(-211028), (-162362), 0, 19677⟩)⟩ (.node (.node .empty ⟨(-9), 422908, (some ⟨(-209443), (-170495), (-1636), 23579⟩)⟩ .empty) ⟨(-8), 431939, (some ⟨(-184908), (-191479), (-15620), 40679⟩)⟩ .empty))
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by decide +kernel
def g2lr : Staircase := .node g2lrl ⟨(-13), 364860, none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-13), 364860, none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-20), 64669, (some ⟨(-53959), 17040, (-312998), 272028⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-20), 64669, (some ⟨(-53959), 17040, (-312998), 272028⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rll : Staircase := (.node (.node (.node .empty ⟨(-6), 451016, (some ⟨(-157990), (-208831), (-34175), 59830⟩)⟩ .empty) ⟨(-5), 461556, (some ⟨(-150232), (-212936), (-37851), 62931⟩)⟩ (.node .empty ⟨(-4), 472894, (some ⟨(-139719), (-210510), (-40356), 61828⟩)⟩ .empty)) ⟨(-3), 484681, (some ⟨(-119729), (-223780), (-57131), 79890⟩)⟩ (.node (.node .empty ⟨(-2), 496710, (some ⟨(-106728), (-215063), (-58676), 75509⟩)⟩ .empty) ⟨(-1), 508948, (some ⟨(-94665), (-206972), (-59183), 70843⟩)⟩ .empty))
private theorem g2rll_ok : g2rll.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := (.node (.node (.node .empty ⟨1, 533511, (some ⟨(-68822), (-186858), (-62736), 63826⟩)⟩ .empty) ⟨2, 547873, (some ⟨(-58898), (-176827), (-62379), 59040⟩)⟩ .empty) ⟨3, 559447, (some ⟨(-63128), (-151096), (-38250), 27403⟩)⟩ (.node (.node .empty ⟨4, 570136, (some ⟨(-55737), (-127633), (-32661), 14890⟩)⟩ .empty) ⟨5, 578301, (some ⟨(-44149), (-126177), (-35217), 16197⟩)⟩ .empty))
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by decide +kernel
def g2rl : Staircase := .node g2rll ⟨0, 521241, (some ⟨(-82575), (-195359), (-58845), 64570⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨0, 521241, (some ⟨(-82575), (-195359), (-58845), 64570⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrl : Staircase := (.node (.node (.node .empty ⟨7, 593979, (some ⟨(-39025), (-87455), (-25581), 0⟩)⟩ .empty) ⟨8, 599421, (some ⟨(-32321), (-85022), (-26126), 0⟩)⟩ (.node .empty ⟨9, 606033, (some ⟨(-26262), (-82352), (-26698), 1⟩)⟩ .empty)) ⟨10, 610947, (some ⟨(-23288), (-74236), (-28112), 0⟩)⟩ (.node (.node .empty ⟨11, 615405, (some ⟨(-18664), (-71688), (-28633), 0⟩)⟩ .empty) ⟨12, 618694, (some ⟨(-14108), (-69884), (-29029), 1⟩)⟩ .empty))
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := (.node (.node (.node .empty ⟨16, 629132, (some ⟨(-4478), (-57336), (-31321), 1⟩)⟩ .empty) ⟨18, 634966, (some ⟨(-5798), (-48911), (-24606), (-8091)⟩)⟩ .empty) ⟨21, 639819, (some ⟨7760, (-56000), (-30632), 0⟩)⟩ (.node (.node .empty ⟨24, 644913, (some ⟨18300, (-52921), (-32531), 0⟩)⟩ .empty) ⟨30, 655103, (some ⟨29130, (-41245), (-34703), 1⟩)⟩ .empty))
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by decide +kernel
def g2rr : Staircase := .node g2rrl ⟨14, 624809, (some ⟨(-10535), (-60599), (-30651), 1⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨14, 624809, (some ⟨(-10535), (-60599), (-30651), 1⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨6, 586624, (some ⟨(-24240), (-137818), (-51048), 33553⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨6, 586624, (some ⟨(-24240), (-137818), (-51048), 33553⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-7), 441171, (some ⟨(-172433), (-199515), (-23615), 48860⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-7), 441171, (some ⟨(-172433), (-199515), (-23615), 48860⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 7 c d
def g3lll : Staircase := (.node (.node (.node .empty ⟨(-65), (-208945), (some ⟨4592, (-6122), (-6314), (-32998)⟩)⟩ .empty) ⟨(-50), (-208418), (some ⟨7782, (-10372), (-10722), (-27439)⟩)⟩ .empty) ⟨(-44), (-206707), (some ⟨15831, (-21110), (-21769), (-13484)⟩)⟩ (.node (.node .empty ⟨(-40), (-199249), (some ⟨13843, (-17496), (-36292), 0⟩)⟩ .empty) ⟨(-36), (-177766), (some ⟨(-5031), 1372, (-55100), 14130⟩)⟩ .empty))
private theorem g3lll_ok : g3lll.pass checker3 = true := by decide +kernel
def g3llr : Staircase := (.node (.node (.node .empty ⟨(-31), (-91614), (some ⟨(-31291), 9881, (-133414), 92444⟩)⟩ .empty) ⟨(-29), (-29074), (some ⟨(-55219), 19489, (-208348), 167378⟩)⟩ .empty) ⟨(-27), 12689, (some ⟨(-189608), 68948, (-68111), 27141⟩)⟩ (.node (.node .empty ⟨(-25), 71150, (some ⟨(-229362), 67130, (-40970), 0⟩)⟩ .empty) ⟨(-24), 97310, (some ⟨(-251519), 73615, (-40970), 0⟩)⟩ .empty))
private theorem g3llr_ok : g3llr.pass checker3 = true := by decide +kernel
def g3ll : Staircase := .node g3lll ⟨(-33), (-133623), (some ⟨(-16779), 4794, (-90376), 49406⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-33), (-133623), (some ⟨(-16779), 4794, (-90376), 49406⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrl : Staircase := (.node (.node (.node .empty ⟨(-22), 152575, (some ⟨(-280973), 73245, (-40970), 0⟩)⟩ .empty) ⟨(-21), 176375, (some ⟨(-303713), 75928, 0, (-40970)⟩)⟩ .empty) ⟨(-20), 197713, (some ⟨(-303950), 50023, 0, (-32318)⟩)⟩ (.node (.node .empty ⟨(-19), 218355, (some ⟨(-291797), 6988, 0, (-18986)⟩)⟩ .empty) ⟨(-18), 231141, (some ⟨(-226420), (-79369), 0, 0⟩)⟩ .empty))
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := (.node (.node (.node .empty ⟨(-15), 261789, (some ⟨(-203402), (-108340), (-176), 3648⟩)⟩ .empty) ⟨(-13), 284415, (some ⟨(-181485), (-129549), (-15320), 21454⟩)⟩ .empty) ⟨(-12), 297016, (some ⟨(-170726), (-131824), (-22543), 26751⟩)⟩ (.node .empty ⟨(-11), 310000, (some ⟨(-164569), (-131078), (-24685), 26599⟩)⟩ .empty))
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by decide +kernel
def g3lr : Staircase := .node g3lrl ⟨(-17), 239147, (some ⟨(-197208), (-100637), 0, 837⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-17), 239147, (some ⟨(-197208), (-100637), 0, 837⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-23), 124942, (some ⟨(-271083), 77256, (-40970), 0⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-23), 124942, (some ⟨(-271083), 77256, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rll : Staircase := (.node (.node (.node .empty ⟨(-9), 337133, (some ⟨(-144391), (-135475), (-37937), 36886⟩)⟩ .empty) ⟨(-8), 351033, (some ⟨(-138758), (-129186), (-36357), 31545⟩)⟩ .empty) ⟨(-7), 365181, (some ⟨(-138157), (-126204), (-27405), 20695⟩)⟩ (.node (.node .empty ⟨(-6), 377830, (some ⟨(-129587), (-117858), (-26172), 15227⟩)⟩ .empty) ⟨(-5), 390180, (some ⟨(-120187), (-107060), (-26945), 11359⟩)⟩ .empty))
private theorem g3rll_ok : g3rll.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := (.node (.node (.node .empty ⟨(-3), 413448, (some ⟨(-108414), (-82165), (-24008), 0⟩)⟩ .empty) ⟨(-2), 424011, (some ⟨(-100986), (-87773), (-23322), 0⟩)⟩ .empty) ⟨(-1), 434320, (some ⟨(-93091), (-87644), (-24074), 0⟩)⟩ (.node .empty ⟨0, 444123, (some ⟨(-85177), (-88147), (-24504), 0⟩)⟩ .empty))
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by decide +kernel
def g3rl : Staircase := .node g3rll ⟨(-4), 402359, (some ⟨(-113877), (-93420), (-24953), 4597⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-4), 402359, (some ⟨(-113877), (-93420), (-24953), 4597⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrl : Staircase := (.node (.node (.node .empty ⟨2, 463278, (some ⟨(-71107), (-86034), (-25150), 1⟩)⟩ .empty) ⟨3, 471650, (some ⟨(-67554), (-78310), (-26511), 1⟩)⟩ .empty) ⟨4, 480557, (some ⟨(-61349), (-77749), (-26734), 1⟩)⟩ (.node (.node .empty ⟨5, 487697, (some ⟨(-55409), (-77086), (-26968), 1⟩)⟩ .empty) ⟨6, 494202, (some ⟨(-53825), (-70581), (-28085), 0⟩)⟩ .empty))
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := (.node (.node (.node .empty ⟨10, 515217, (some ⟨(-34236), (-67639), (-28984), 1⟩)⟩ .empty) ⟨13, 527381, (some ⟨(-29697), (-64890), (-27651), 0⟩)⟩ .empty) ⟨17, 548302, (some ⟨(-9409), (-63526), (-30186), 0⟩)⟩ (.node .empty ⟨22, 564049, (some ⟨4559, (-53825), (-32094), 0⟩)⟩ .empty))
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by decide +kernel
def g3rr : Staircase := .node g3rrl ⟨8, 504142, (some ⟨(-44363), (-68062), (-28702), 0⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨8, 504142, (some ⟨(-44363), (-68062), (-28702), 0⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨1, 453812, (some ⟨(-77959), (-87236), (-24807), 1⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨1, 453812, (some ⟨(-77959), (-87236), (-24807), 1⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-10), 323388, (some ⟨(-152730), (-140896), (-35817), 38836⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-10), 323388, (some ⟨(-152730), (-140896), (-35817), 38836⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 7 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-48), (-118596), none⟩ .empty) ⟨(-47), (-113138), none⟩ .empty) ⟨(-46), (-107422), none⟩ (.node (.node .empty ⟨(-45), (-101433), none⟩ .empty) ⟨(-44), (-95156), none⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-42), (-81672), none⟩ .empty) ⟨(-41), (-74431), none⟩ .empty) ⟨(-40), (-66831), none⟩ (.node (.node .empty ⟨(-39), (-58853), none⟩ .empty) ⟨(-38), (-50477), none⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-43), (-88575), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-43), (-88575), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-36), (-32442), none⟩ .empty) ⟨(-35), (-22738), none⟩ .empty) ⟨(-34), (-12545), none⟩ (.node (.node .empty ⟨(-33), (-1839), none⟩ .empty) ⟨(-32), 9404, none⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-30), 33600, none⟩ .empty) ⟨(-29), 46599, none⟩ .empty) ⟨(-28), 60228, none⟩ (.node (.node .empty ⟨(-27), 74508, none⟩ .empty) ⟨(-25), 79522, (some ⟨(-193519), (-71213), 0, (-1106)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-31), 21209, none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-31), 21209, none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-37), (-41680), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-37), (-41680), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-21), 121860, (some ⟨(-170617), (-74963), (-9787), 0⟩)⟩ .empty) ⟨(-19), 142168, (some ⟨(-168544), (-80686), (-13502), 3718⟩)⟩ .empty) ⟨(-18), 153047, (some ⟨(-168131), (-78648), (-11735), 77⟩)⟩ (.node (.node .empty ⟨(-17), 166049, (some ⟨(-161184), (-86195), (-18625), 7949⟩)⟩ .empty) ⟨(-16), 179204, (some ⟨(-156521), (-82577), (-18854), 5330⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-14), 205875, (some ⟨(-147282), (-80585), (-20368), 3588⟩)⟩ .empty) ⟨(-13), 218386, (some ⟨(-144784), (-80968), (-17578), 0⟩)⟩ .empty) ⟨(-12), 231181, (some ⟨(-137488), (-75723), (-20458), 0⟩)⟩ (.node (.node .empty ⟨(-11), 243857, (some ⟨(-131533), (-74207), (-21887), 0⟩)⟩ .empty) ⟨(-10), 256160, (some ⟨(-125919), (-73763), (-22878), 0⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-15), 192516, (some ⟨(-151650), (-79549), (-19431), 3475⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-15), 192516, (some ⟨(-151650), (-79549), (-19431), 3475⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-8), 280669, (some ⟨(-114898), (-73741), (-24398), 0⟩)⟩ .empty) ⟨(-7), 292213, (some ⟨(-110935), (-65467), (-27055), 0⟩)⟩ .empty) ⟨(-6), 303255, (some ⟨(-104835), (-68136), (-27007), 0⟩)⟩ (.node (.node .empty ⟨(-5), 315037, (some ⟨(-98750), (-69335), (-27294), 0⟩)⟩ .empty) ⟨(-4), 325477, (some ⟨(-93040), (-70040), (-27358), 0⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨(-1), 357637, (some ⟨(-81358), (-64270), (-28563), 0⟩)⟩ .empty) ⟨2, 383122, (some ⟨(-66525), (-65057), (-28741), 0⟩)⟩ .empty) ⟨7, 423533, (some ⟨(-56854), (-64918), (-26174), 0⟩)⟩ (.node .empty ⟨16, 483015, (some ⟨(-22758), (-53704), (-31545), 0⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-3), 337903, (some ⟨(-87182), (-71002), (-27320), 0⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-3), 337903, (some ⟨(-87182), (-71002), (-27320), 0⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-9), 268308, (some ⟨(-120458), (-72167), (-24093), 0⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-9), 268308, (some ⟨(-120458), (-72167), (-24093), 0⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-23), 101419, (some ⟨(-179991), (-79296), (-3791), 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-23), 101419, (some ⟨(-179991), (-79296), (-3791), 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box039
