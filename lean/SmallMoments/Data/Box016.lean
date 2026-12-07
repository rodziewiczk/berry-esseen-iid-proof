module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box016
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨7500,10000,11000,12000⟩
def d : ℤ := 48
def c : ℤ := 40970
def checker1 := pointPass box start 0 9 c d
def g1ll : Staircase := (.node (.node (.node .empty ⟨(-231), (-49148), (some ⟨18766, (-50042), (-20789), 0⟩)⟩ .empty) ⟨(-96), (-49117), (some ⟨55019, (-146716), (-60952), 79149⟩)⟩ (.node .empty ⟨(-62), (-48868), (some ⟨358728, (-956608), (-397415), 742222⟩)⟩ .empty)) ⟨(-52), (-48391), (some ⟨941349, (-2510264), (-1042868), 2014229⟩)⟩ (.node (.node .empty ⟨(-46), (-47377), (some ⟨2175841, (-5802241), (-2410492), 4709431⟩)⟩ .empty) ⟨(-44), (-46599), (some ⟨3124460, (-8331894), (-3461415), 6780503⟩)⟩ (.node .empty ⟨(-41), (-44102), (some ⟨6167383, (-16446356), (-6832500), 13423961⟩)⟩ .empty)))
private theorem g1ll_ok : g1ll.pass checker1 = true := by decide +kernel
def g1lr : Staircase := (.node (.node (.node .empty ⟨(-39), (-39893), (some ⟨11295948, (-30122528), (-12514151), 24620892⟩)⟩ .empty) ⟨(-38), (-35609), (some ⟨16516002, (-44042673), (-18297157), 36017568⟩)⟩ (.node .empty ⟨(-37), (-27655), (some ⟨26208802, (-69890139), (-29035270), 57179359⟩)⟩ .empty)) ⟨(-36), (-10320), (some ⟨47331749, (-126217997), (-52436204), 103296001⟩)⟩ (.node (.node .empty ⟨(-35), 39640, (some ⟨108211156, (-288563082), (-119881102), 236210878⟩)⟩ .empty) ⟨(-34), 241622, (some ⟨186229744, (-489776687), (-210346836), 407407836⟩)⟩ .empty))
private theorem g1lr_ok : g1lr.pass checker1 = true := by decide +kernel
def g1l : Staircase := .node g1ll ⟨(-40), (-42453), (some ⟨8175395, (-21801054), (-9057064), 17807949⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-40), (-42453), (some ⟨8175395, (-21801054), (-9057064), 17807949⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rl : Staircase := (.node (.node (.node .empty ⟨37, 492184, (some ⟨593087, (-3038113), (-1029851), 2293493⟩)⟩ .empty) ⟨43, 492621, (some ⟨1120544, (-4425488), (-1611031), 3429627⟩)⟩ (.node .empty ⟨48, 493279, (some ⟨1916796, (-6519880), (-2488383), 5144745⟩)⟩ .empty)) ⟨52, 494242, (some ⟨3077766, (-9573595), (-3767601), 7645461⟩)⟩ (.node (.node .empty ⟨59, 499148, (some ⟨9001202, (-25154083), (-10294352), 20404471⟩)⟩ .empty) ⟨62, 506332, (some ⟨17675673, (-47970657), (-19852339), 39089180⟩)⟩ .empty))
private theorem g1rl_ok : g1rl.pass checker1 = true := by decide +kernel
def g1rr : Staircase := (.node (.node (.node .empty ⟨65, 528914, (some ⟨40155383, (-105637898), (-44378914), 86335813⟩)⟩ .empty) ⟨66, 549515, (some ⟨62423524, (-163414696), (-68783004), 133661963⟩)⟩ (.node .empty ⟨67, 589665, (some ⟨82167356, (-211786768), (-89939151), 173336092⟩)⟩ .empty)) ⟨68, 663754, (some ⟨84722592, (-212643957), (-91751883), 174156614⟩)⟩ (.node (.node .empty ⟨69, 746424, (some ⟨8949164, (-18710393), (-9071376), 15342322⟩)⟩ .empty) ⟨521, 750852, (some ⟨18766, (-50042), (-20789), 0⟩)⟩ .empty))
private theorem g1rr_ok : g1rr.pass checker1 = true := by decide +kernel
def g1r : Staircase := .node g1rl ⟨64, 517662, (some ⟨27992184, (-74079326), (-31049027), 60485545⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨64, 517662, (some ⟨27992184, (-74079326), (-31049027), 60485545⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨18, 491632, (some ⟨(-66638), (-1328181), (-307110), 892857⟩)⟩ g1r
private theorem g1_point : checker1 ⟨18, 491632, (some ⟨(-66638), (-1328181), (-307110), 892857⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 9 c d
def g2ll : Staircase := (.node (.node (.node .empty ⟨(-207), (-98265), (some ⟨18766, (-50042), (-20789), 0⟩)⟩ .empty) ⟨(-114), (-97965), (some ⟨76721, (-204741), (-85033), 126640⟩)⟩ (.node .empty ⟨(-91), (-97390), (some ⟨374423, (-999292), (-415012), 777084⟩)⟩ .empty)) ⟨(-81), (-96005), (some ⟨1246367, (-3326476), (-1381497), 2682188⟩)⟩ (.node (.node .empty ⟨(-79), (-95018), (some ⟨1741534, (-4648065), (-1930354), 3764080⟩)⟩ .empty) ⟨(-76), (-91896), (some ⟨3219570, (-8592913), (-3568652), 6993450⟩)⟩ (.node .empty ⟨(-74), (-89083), (some ⟨5452489, (-14552572), (-6043696), 11872200⟩)⟩ .empty)))
private theorem g2ll_ok : g2ll.pass checker2 = true := by decide +kernel
def g2lr : Staircase := (.node (.node (.node .empty ⟨(-72), (-80007), (some ⟨10873899, (-29022550), (-12053033), 23717720⟩)⟩ .empty) ⟨(-71), (-69607), (some ⟨16994945, (-45360311), (-18837986), 37092216⟩)⟩ (.node .empty ⟨(-70), (-46433), (some ⟨21224893, (-55730978), (-24063991), 46445471⟩)⟩ .empty)) ⟨(-69), 20020, (some ⟨45406880, (-118833042), (-51711527), 99456920⟩)⟩ (.node (.node .empty ⟨(-68), 152906, (some ⟨20928159, (-52068747), (-25743467), 46474387⟩)⟩ .empty) ⟨(-13), 267844, (some ⟨(-5953), (-1001234), (-250767), 674959⟩)⟩ .empty))
private theorem g2lr_ok : g2lr.pass checker2 = true := by decide +kernel
def g2l : Staircase := .node g2ll ⟨(-73), (-85673), (some ⟨7497570, (-20010941), (-8310546), 16340575⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-73), (-85673), (some ⟨7497570, (-20010941), (-8310546), 16340575⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rl : Staircase := (.node (.node (.node .empty ⟨12, 269515, (some ⟨1037783, (-3730508), (-1398312), 2910060⟩)⟩ .empty) ⟨17, 270984, (some ⟨1831641, (-5819825), (-2273337), 4620895⟩)⟩ (.node .empty ⟨26, 286154, (some ⟨7392210, (-20454176), (-8402381), 16604241⟩)⟩ .empty)) ⟨30, 305344, (some ⟨18564981, (-49179835), (-20604881), 40136344⟩)⟩ (.node (.node .empty ⟨32, 350271, (some ⟨33862574, (-87896632), (-37209892), 71863279⟩)⟩ .empty) ⟨33, 404366, (some ⟨51445594, (-132588673), (-56327677), 108483377⟩)⟩ .empty))
private theorem g2rl_ok : g2rl.pass checker2 = true := by decide +kernel
def g2rr : Staircase := (.node (.node (.node .empty ⟨35, 611710, (some ⟨5793100, (-12455341), (-5971309), 10151120⟩)⟩ .empty) ⟨97, 618185, (some ⟨62439, (-650250), (-191880), 441730⟩)⟩ (.node .empty ⟨118, 619715, (some ⟨757990, (-2469299), (-956278), 1931785⟩)⟩ .empty)) ⟨130, 629127, (some ⟨5000377, (-13492756), (-5606705), 10962646⟩)⟩ (.node (.node .empty ⟨134, 645525, (some ⟨11370518, (-29045859), (-12420617), 23722972⟩)⟩ .empty) ⟨393, 701704, (some ⟨18766, (-50042), (-20789), 0⟩)⟩ .empty))
private theorem g2rr_ok : g2rr.pass checker2 = true := by decide +kernel
def g2r : Staircase := .node g2rl ⟨34, 502389, (some ⟨52972636, (-133068247), (-57416036), 108936982⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨34, 502389, (some ⟨52972636, (-133068247), (-57416036), 108936982⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨4, 268526, (some ⟨445887, (-2172704), (-745892), 1634457⟩)⟩ g2r
private theorem g2_point : checker2 ⟨4, 268526, (some ⟨445887, (-2172704), (-745892), 1634457⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 9 c d
def g3ll : Staircase := (.node (.node (.node .empty ⟨(-178), (-147118), (some ⟨18758, (-50045), (-20787), 0⟩)⟩ .empty) ⟨(-126), (-146009), (some ⟨230138, (-614710), (-255212), 462202⟩)⟩ .empty) ⟨(-113), (-143151), (some ⟨1171471, (-3129273), (-1299161), 2520478⟩)⟩ (.node (.node .empty ⟨(-110), (-140999), (some ⟨2158390, (-5765650), (-2393675), 4678459⟩)⟩ .empty) ⟨(-108), (-137501), (some ⟨3636461, (-9714143), (-4032911), 7910451⟩)⟩ .empty))
private theorem g3ll_ok : g3ll.pass checker3 = true := by decide +kernel
def g3lr : Staircase := (.node (.node (.node .empty ⟨(-105), (-117094), (some ⟨13151661, (-35124672), (-14583544), 28710774⟩)⟩ .empty) ⟨(-104), (-92464), (some ⟨13470769, (-35033335), (-15504919), 29538314⟩)⟩ .empty) ⟨(-103), (-35166), (some ⟨17280611, (-44253544), (-20358122), 38052988⟩)⟩ (.node .empty ⟨(-102), 45836, (some ⟨5274207, (-12419300), (-7157859), 12025779⟩)⟩ .empty))
private theorem g3lr_ok : g3lr.pass checker3 = true := by decide +kernel
def g3l : Staircase := .node g3ll ⟨(-106), (-128662), (some ⟨7622037, (-20359434), (-8452631), 16624202⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-106), (-128662), (some ⟨7622037, (-20359434), (-8452631), 16624202⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rl : Staircase := (.node (.node (.node .empty ⟨(-25), 102117, (some ⟨509187, (-2016565), (-733489), 1540093⟩)⟩ .empty) ⟨(-8), 129659, (some ⟨4958760, (-13735442), (-5640109), 11135225⟩)⟩ .empty) ⟨(-3), 187460, (some ⟨15944509, (-41780740), (-17607474), 34110826⟩)⟩ (.node (.node .empty ⟨(-2), 198300, (some ⟨21524413, (-55275990), (-23794804), 45467025⟩)⟩ .empty) ⟨(-1), 257761, (some ⟨33594464, (-85188835), (-37130451), 70404907⟩)⟩ .empty))
private theorem g3rl_ok : g3rl.pass checker3 = true := by decide +kernel
def g3rr : Staircase := (.node (.node (.node .empty ⟨1, 449342, (some ⟨3750529, (-8307042), (-3935895), 6723450⟩)⟩ .empty) ⟨59, 456248, (some ⟨30678, (-737207), (-200139), 495393⟩)⟩ .empty) ⟨81, 458346, (some ⟨727077, (-2558000), (-965504), 1986770⟩)⟩ (.node .empty ⟨172, 635446, (some ⟨50854, (-289141), (-95536), 179737⟩)⟩ .empty))
private theorem g3rr_ok : g3rr.pass checker3 = true := by decide +kernel
def g3r : Staircase := .node g3rl ⟨0, 358580, (some ⟨17140678, (-40262285), (-19335653), 34399865⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨0, 358580, (some ⟨17140678, (-40262285), (-19335653), 34399865⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-44), 100950, (some ⟨27463, (-760516), (-204364), 511504⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-44), 100950, (some ⟨27463, (-760516), (-204364), 511504⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 9 c d
def g4l : Staircase := (.node (.node (.node .empty ⟨(-77), (-27106), (some ⟨26403, (-534696), (-146792), 349352⟩)⟩ .empty) ⟨(-46), 158, (some ⟨1635588, (-4768062), (-1920818), 3815259⟩)⟩ .empty) ⟨(-37), 62780, (some ⟨13449736, (-35202644), (-14987415), 28927840⟩)⟩ (.node .empty ⟨(-35), 134620, (some ⟨18245557, (-44901250), (-20652511), 37968755⟩)⟩ .empty))
private theorem g4l_ok : g4l.pass checker4 = true := by decide +kernel
def g4r : Staircase := (.node (.node (.node .empty ⟨(-33), 286874, (some ⟨3766140, (-8684292), (-4008847), 7027326⟩)⟩ .empty) ⟨23, 292001, (some ⟨8578, (-687728), (-178036), 453932⟩)⟩ .empty) ⟨57, 473642, (some ⟨2635073, (-7560009), (-3065940), 6082352⟩)⟩ (.node .empty ⟨86, 552783, (some ⟨(-72298), (-127993), (-1076), 31081⟩)⟩ .empty))
private theorem g4r_ok : g4r.pass checker4 = true := by decide +kernel
def g4 : Staircase := .node g4l ⟨(-34), 224511, (some ⟨6287757, (-13515894), (-7668082), 12484491⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-34), 224511, (some ⟨6287757, (-13515894), (-7668082), 12484491⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box016
