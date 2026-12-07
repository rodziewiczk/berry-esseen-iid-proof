module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box011
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-5000),0,11000,12000⟩
def d : ℤ := 48
def c : ℤ := 40970
def checker1 := pointPass box start 0 9 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-221), (-43101), (some ⟨0, (-28680), 0, (-21443)⟩)⟩ .empty) ⟨(-190), (-43027), (some ⟨0, (-29764), 0, (-20705)⟩)⟩ (.node .empty ⟨(-167), (-41820), (some ⟨0, (-47370), 0, (-8718)⟩)⟩ .empty)) ⟨(-157), (-40986), (some ⟨0, (-59498), 0, (-461)⟩)⟩ (.node (.node .empty ⟨(-150), (-39594), (some ⟨0, (-66670), 0, 5925⟩)⟩ .empty) ⟨(-143), (-37712), (some ⟨0, (-78276), 0, 14693⟩)⟩ (.node .empty ⟨(-139), (-36407), (some ⟨0, (-87186), 0, 21029⟩)⟩ .empty)))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-134), (-34480), (some ⟨0, (-100365), 0, 30401⟩)⟩ .empty) ⟨(-132), (-33598), (some ⟨0, (-106392), 0, 34687⟩)⟩ (.node .empty ⟨(-130), (-32641), (some ⟨0, (-112919), 0, 39328⟩)⟩ .empty)) ⟨(-128), (-31611), (some ⟨0, (-117416), 0, 43475⟩)⟩ (.node (.node .empty ⟨(-126), (-30490), (some ⟨0, (-124912), 0, 48866⟩)⟩ .empty) ⟨(-124), (-29271), (some ⟨0, (-133071), 0, 54734⟩)⟩ (.node .empty ⟨(-122), (-27941), (some ⟨0, (-138856), 0, 60016⟩)⟩ .empty)))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-136), (-35288), (some ⟨0, (-94790), 0, 26436⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-136), (-35288), (some ⟨0, (-94790), 0, 26436⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-118), (-24909), (some ⟨0, (-158681), 0, 74434⟩)⟩ .empty) ⟨(-116), (-23172), (some ⟨0, (-170048), 0, 82701⟩)⟩ (.node .empty ⟨(-114), (-21266), (some ⟨0, (-182550), 0, 91794⟩)⟩ .empty)) ⟨(-112), (-19161), (some ⟨0, (-191581), 0, 99982⟩)⟩ (.node (.node .empty ⟨(-110), (-16843), (some ⟨0, (-206363), 0, 110857⟩)⟩ .empty) ⟨(-108), (-14282), (some ⟨0, (-217288), 0, 120733⟩)⟩ (.node .empty ⟨(-106), (-11450), (some ⟨0, (-234931), 0, 133863⟩)⟩ .empty)))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-102), (-4770), (some ⟨0, (-276542), 0, 164829⟩)⟩ .empty) ⟨(-100), (-831), (some ⟨0, (-293016), 0, 179684⟩)⟩ (.node .empty ⟨(-98), 3577, (some ⟨0, (-311164), 0, 196108⟩)⟩ .empty)) ⟨(-96), 8526, (some ⟨0, (-340361), 0, 218353⟩)⟩ (.node (.node .empty ⟨(-94), 14131, (some ⟨0, (-373429), 0, 243548⟩)⟩ .empty) ⟨(-92), 20470, (some ⟨0, (-398887), 0, 266650⟩)⟩ (.node .empty ⟨(-90), 27652, (some ⟨0, (-427261), 0, 292502⟩)⟩ .empty)))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-104), (-8296), (some ⟨0, (-254583), 0, 148487⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-104), (-8296), (some ⟨0, (-254583), 0, 148487⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-120), (-26494), (some ⟨0, (-148320), 0, 66899⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-120), (-26494), (some ⟨0, (-148320), 0, 66899⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-86), 44994, (some ⟨9451, (-453639), (-13623), 322395⟩)⟩ .empty) ⟨(-84), 55353, (some ⟨16428, (-450188), (-24671), 327562⟩)⟩ (.node .empty ⟨(-82), 67007, (some ⟨23256, (-446506), (-36404), 333302⟩)⟩ .empty)) ⟨(-80), 80083, (some ⟨30963, (-424641), (-51476), 327787⟩)⟩ (.node (.node .empty ⟨(-78), 94691, (some ⟨39567, (-399977), (-69419), 319263⟩)⟩ .empty) ⟨(-77), 102584, (some ⟨42659, (-372299), (-78926), 306046⟩)⟩ (.node .empty ⟨(-76), 110875, (some ⟨45026, (-345894), (-88061), 293762⟩)⟩ .empty)))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-74), 128653, (some ⟨46935, (-281607), (-106369), 261641⟩)⟩ .empty) ⟨(-73), 138109, (some ⟨46116, (-245951), (-115058), 243197⟩)⟩ (.node .empty ⟨(-72), 147915, (some ⟨43202, (-202350), (-123398), 219212⟩)⟩ .empty)) ⟨(-71), 158038, (some ⟨39620, (-161822), (-131520), 196594⟩)⟩ (.node (.node .empty ⟨(-70), 168435, (some ⟨31476, (-111916), (-137315), 167910⟩)⟩ .empty) ⟨(-69), 179059, (some ⟨22457, (-70674), (-141810), 144909⟩)⟩ (.node .empty ⟨(-68), 189867, (some ⟨9653, (-25741), (-144358), 118667⟩)⟩ .empty)))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-75), 119571, (some ⟨46642, (-319829), (-96911), 281790⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-75), 119571, (some ⟨46642, (-319829), (-96911), 281790⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node .empty ⟨(-66), 212415, (some ⟨0, 0, (-153869), 112899⟩)⟩ .empty) ⟨(-65), 224674, (some ⟨0, 0, (-161081), 120111⟩)⟩ (.node .empty ⟨(-64), 237711, (some ⟨0, 0, (-168750), 127780⟩)⟩ .empty)) ⟨(-63), 246274, (some ⟨(-217572), 143061, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-62), 254738, none⟩ .empty) ⟨(-61), 260859, none⟩ (.node .empty ⟨(-60), 267129, none⟩ .empty)))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-58), 280128, none⟩ .empty) ⟨(-57), 286862, none⟩ (.node .empty ⟨(-56), 293757, none⟩ .empty)) ⟨(-55), 300815, none⟩ (.node (.node .empty ⟨(-54), 308037, none⟩ .empty) ⟨(-53), 315426, none⟩ (.node .empty ⟨(-52), 322985, none⟩ .empty)))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-59), 273551, none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-59), 273551, none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-67), 200876, (some ⟨0, 0, (-147082), 106112⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-67), 200876, (some ⟨0, 0, (-147082), 106112⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-88), 35799, (some ⟨4585, (-440165), (-6442), 306921⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-88), 35799, (some ⟨4585, (-440165), (-6442), 306921⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-50), 338614, none⟩ .empty) ⟨(-49), 346687, none⟩ (.node .empty ⟨(-48), 354933, none⟩ .empty)) ⟨(-47), 363354, none⟩ (.node (.node .empty ⟨(-46), 371947, none⟩ .empty) ⟨(-45), 380713, none⟩ (.node .empty ⟨(-44), 386151, (some ⟨(-465097), 78195, 40970, 0⟩)⟩ .empty)))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-42), 396270, (some ⟨(-521084), (-130271), 105133, 75019⟩)⟩ .empty) ⟨(-41), 399411, (some ⟨(-536107), (-207888), 124307, 106817⟩)⟩ (.node .empty ⟨(-40), 402134, (some ⟨(-536668), (-216834), 124073, 108676⟩)⟩ .empty)) ⟨(-39), 404629, (some ⟨(-542181), (-252127), 130766, 124573⟩)⟩ (.node (.node .empty ⟨(-38), 406855, (some ⟨(-546246), (-282713), 135889, 138836⟩)⟩ .empty) ⟨(-37), 408833, (some ⟨(-545044), (-307442), 136611, 148158⟩)⟩ (.node .empty ⟨(-36), 410655, (some ⟨(-547214), (-330294), 139553, 159329⟩)⟩ .empty)))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-43), 392104, (some ⟨(-490213), 0, 67014, 26044⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-43), 392104, (some ⟨(-490213), 0, 67014, 26044⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨(-33), 415448, (some ⟨(-551060), (-390218), 145616, 189789⟩)⟩ .empty) ⟨(-31), 418295, (some ⟨(-552391), (-422886), 148046, 207069⟩)⟩ (.node .empty ⟨(-29), 420986, (some ⟨(-548098), (-448363), 145867, 218175⟩)⟩ .empty)) ⟨(-27), 423583, (some ⟨(-548147), (-476688), 146915, 233772⟩)⟩ (.node (.node .empty ⟨(-25), 426160, (some ⟨(-543085), (-496452), 143685, 242070⟩)⟩ .empty) ⟨(-23), 428741, (some ⟨(-542471), (-522697), 143958, 256911⟩)⟩ (.node .empty ⟨(-21), 431386, (some ⟨(-542276), (-546335), 144255, 270318⟩)⟩ .empty)))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨(-17), 437025, (some ⟨(-541895), (-594189), 144634, 297685⟩)⟩ .empty) ⟨(-15), 440064, (some ⟨(-535242), (-614505), 140030, 306801⟩)⟩ (.node .empty ⟨(-13), 443311, (some ⟨(-527902), (-636270), 134969, 316926⟩)⟩ .empty)) ⟨(-11), 446785, (some ⟨(-526911), (-664389), 134455, 333265⟩)⟩ (.node (.node .empty ⟨(-9), 450575, (some ⟨(-526856), (-692282), 134489, 349156⟩)⟩ .empty) ⟨(-7), 454727, (some ⟨(-518982), (-717781), 128981, 361479⟩)⟩ (.node .empty ⟨(-5), 459283, (some ⟨(-512022), (-742564), 124064, 372875⟩)⟩ .empty)))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨(-19), 434137, (some ⟨(-541558), (-571855), 144214, 285025⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-19), 434137, (some ⟨(-541558), (-571855), 144214, 285025⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-35), 412346, (some ⟨(-548885), (-351286), 141954, 169808⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-35), 412346, (some ⟨(-548885), (-351286), 141954, 169808⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨(-1), 469991, (some ⟨(-502947), (-811652), 117794, 409809⟩)⟩ .empty) ⟨1, 476353, (some ⟨(-494268), (-847562), 111780, 427711⟩)⟩ (.node .empty ⟨3, 483531, (some ⟨(-484844), (-888119), 105336, 448351⟩)⟩ .empty)) ⟨5, 491532, (some ⟨(-477189), (-929424), 100195, 468209⟩)⟩ (.node (.node .empty ⟨7, 500449, (some ⟨(-465934), (-979777), 92601, 494489⟩)⟩ .empty) ⟨9, 510288, (some ⟨(-446628), (-1020065), 79889, 512435⟩)⟩ (.node .empty ⟨11, 521130, (some ⟨(-436295), (-1075439), 73263, 539982⟩)⟩ .empty)))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨14, 539433, (some ⟨(-397928), (-1127977), 49373, 559597⟩)⟩ .empty) ⟨15, 546103, (some ⟨(-388114), (-1151036), 43537, 569505⟩)⟩ (.node .empty ⟨16, 553045, (some ⟨(-377965), (-1174789), 37549, 579744⟩)⟩ .empty)) ⟨17, 560309, (some ⟨(-356588), (-1184758), 24651, 582463⟩)⟩ (.node (.node .empty ⟨18, 567849, (some ⟨(-345722), (-1209710), 18436, 593523⟩)⟩ .empty) ⟨19, 575686, (some ⟨(-334478), (-1235388), 12047, 604930⟩)⟩ (.node .empty ⟨20, 583812, (some ⟨(-317068), (-1240502), 2738, 603016⟩)⟩ .empty)))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨13, 533059, (some ⟨(-418228), (-1118515), 62064, 557822⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨13, 533059, (some ⟨(-418228), (-1118515), 62064, 557822⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node .empty ⟨22, 601441, (some ⟨(-307157), (-1280739), 0, 612746⟩)⟩ .empty) ⟨23, 611178, (some ⟨(-304578), (-1306977), 0, 620775⟩)⟩ (.node .empty ⟨24, 621590, (some ⟨(-301095), (-1320375), 0, 619948⟩)⟩ .empty)) ⟨25, 632706, (some ⟨(-299205), (-1356438), 0, 633916⟩)⟩ (.node (.node .empty ⟨26, 644509, (some ⟨(-295313), (-1363269), 0, 628525⟩)⟩ .empty) ⟨27, 657061, (some ⟨(-291106), (-1364450), 0, 619687⟩)⟩ (.node .empty ⟨28, 670344, (some ⟨(-287182), (-1368255), 0, 612697⟩)⟩ .empty)))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨30, 699047, (some ⟨(-277390), (-1338294), 0, 576655⟩)⟩ .empty) ⟨31, 714312, (some ⟨(-255906), (-1262062), (-6639), 527197⟩)⟩ (.node .empty ⟨32, 727994, (some ⟨(-172228), (-956477), (-32896), 365708⟩)⟩ .empty)) ⟨33, 738746, (some ⟨(-96544), (-649799), (-46256), 217351⟩)⟩ (.node (.node .empty ⟨34, 746124, (some ⟨(-42341), (-360411), (-40708), 89324⟩)⟩ .empty) ⟨35, 750003, (some ⟨(-12430), (-159428), (-25276), 11137⟩)⟩ (.node .empty ⟨36, 752303, (some ⟨(-6246), (-123063), (-20329), 0⟩)⟩ .empty)))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨29, 684349, (some ⟨(-283361), (-1372039), 0, 605844⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨29, 684349, (some ⟨(-283361), (-1372039), 0, 605844⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨21, 592344, (some ⟨(-310110), (-1260212), 0, 608372⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨21, 592344, (some ⟨(-310110), (-1260212), 0, 608372⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-3), 464324, (some ⟨(-510870), (-779918), 123305, 394334⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-3), 464324, (some ⟨(-510870), (-779918), 123305, 394334⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-51), 330713, none⟩ g1r
private theorem g1_point : checker1 ⟨(-51), 330713, none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 9 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-360), (-86207), (some ⟨0, (-28609), 0, (-21491)⟩)⟩ .empty) ⟨(-263), (-86133), (some ⟨0, (-28609), 0, (-21491)⟩)⟩ .empty) ⟨(-219), (-85162), (some ⟨(-513), (-27187), 0, (-21871)⟩)⟩ (.node (.node .empty ⟨(-199), (-82286), (some ⟨(-1651), (-31480), 0, (-17420)⟩)⟩ .empty) ⟨(-190), (-81084), (some ⟨(-2868), (-39656), 0, (-10992)⟩)⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-181), (-78790), (some ⟨(-4499), (-50118), 0, (-2271)⟩)⟩ .empty) ⟨(-179), (-78008), (some ⟨(-4927), (-52646), 0, 0⟩)⟩ .empty) ⟨(-177), (-77014), (some ⟨(-5143), (-50712), 0, 710⟩)⟩ (.node .empty ⟨(-175), (-75817), (some ⟨(-5651), (-53775), 0, 3388⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-185), (-80040), (some ⟨(-3739), (-45609), 0, (-6316)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-185), (-80040), (some ⟨(-3739), (-45609), 0, (-6316)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-171), (-73098), (some ⟨(-6798), (-60575), 0, 9414⟩)⟩ .empty) ⟨(-169), (-71601), (some ⟨(-6615), (-60957), (-953), 10582⟩)⟩ .empty) ⟨(-167), (-69917), (some ⟨(-7174), (-64719), (-1138), 13958⟩)⟩ (.node (.node .empty ⟨(-164), (-67141), (some ⟨(-7236), (-66767), (-2470), 16917⟩)⟩ .empty) ⟨(-161), (-63976), (some ⟨(-7339), (-68824), (-3998), 20097⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-155), (-56217), (some ⟨(-7780), (-73236), (-7679), 27424⟩)⟩ .empty) ⟨(-152), (-51566), (some ⟨(-7330), (-70256), (-11069), 28059⟩)⟩ .empty) ⟨(-149), (-46183), (some ⟨(-6495), (-66890), (-15496), 28099⟩)⟩ (.node .empty ⟨(-146), (-40122), (some ⟨(-6083), (-58424), (-20280), 25680⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-158), (-60346), (some ⟨(-7592), (-71431), (-5626), 23876⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-158), (-60346), (some ⟨(-7592), (-71431), (-5626), 23876⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-173), (-74516), (some ⟨(-6207), (-57164), 0, 6323⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-173), (-74516), (some ⟨(-6207), (-57164), 0, 6323⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-141), (-28294), (some ⟨(-7570), (-39789), (-27995), 20010⟩)⟩ .empty) ⟨(-139), (-22889), (some ⟨(-8881), (-30483), (-31247), 16650⟩)⟩ .empty) ⟨(-137), (-17144), (some ⟨(-10727), (-17989), (-34858), 10944⟩)⟩ (.node (.node .empty ⟨(-135), (-11128), (some ⟨(-14780), (-1882), (-37292), 3249⟩)⟩ .empty) ⟨(-133), (-4632), (some ⟨(-18063), 7323, (-39981), 0⟩)⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-130), 6649, (some ⟨(-22232), 11889, (-43786), 2816⟩)⟩ .empty) ⟨(-129), 10967, (some ⟨(-24048), 13760, (-44821), 3851⟩)⟩ .empty) ⟨(-128), 14340, (some ⟨(-34268), 20071, (-40970), 0⟩)⟩ (.node .empty ⟨(-127), 18268, (some ⟨(-38262), 22092, (-40970), 0⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-131), 2587, (some ⟨(-20764), 10550, (-42557), 1587⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-131), 2587, (some ⟨(-20764), 10550, (-42557), 1587⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-125), 24670, (some ⟨(-81885), 49242, (-17092), (-23878)⟩)⟩ .empty) ⟨(-124), 27625, (some ⟨(-100570), 62153, (-6480), (-34490)⟩)⟩ .empty) ⟨(-123), 30371, (some ⟨(-104770), 64442, (-5444), (-35526)⟩)⟩ (.node (.node .empty ⟨(-122), 33136, (some ⟨(-107704), 66074, (-5199), (-35771)⟩)⟩ .empty) ⟨(-121), 35910, (some ⟨(-110708), 67873, (-4903), (-36067)⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-119), 41440, (some ⟨(-120274), 56636, (-1360), (-27077)⟩)⟩ .empty) ⟨(-118), 44227, (some ⟨(-124573), 52492, 0, (-23524)⟩)⟩ .empty) ⟨(-117), 46938, (some ⟨(-127304), 56044, 0, (-24880)⟩)⟩ (.node .empty ⟨(-116), 50041, (some ⟨(-130111), 59879, 0, (-26436)⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-120), 38665, (some ⟨(-113782), 69243, (-4699), (-36271)⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-120), 38665, (some ⟨(-113782), 69243, (-4699), (-36271)⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-126), 21547, (some ⟨(-67555), 40716, (-24278), (-16692)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-126), 21547, (some ⟨(-67555), 40716, (-24278), (-16692)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-143), (-33268), (some ⟨(-6978), (-50352), (-24272), 24488⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-143), (-33268), (some ⟨(-6978), (-50352), (-24272), 24488⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-114), 56352, (some ⟨(-136159), 65811, 0, (-28850)⟩)⟩ .empty) ⟨(-113), 59467, (some ⟨(-139316), 68644, 0, (-30068)⟩)⟩ .empty) ⟨(-112), 62555, (some ⟨(-140691), 82608, (-1949), (-39021)⟩)⟩ (.node (.node .empty ⟨(-111), 65606, (some ⟨(-144439), 84515, (-1441), (-39529)⟩)⟩ .empty) ⟨(-110), 68626, (some ⟨(-148290), 86550, (-865), (-40105)⟩)⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-108), 74737, (some ⟨(-156068), 89400, 0, (-40970)⟩)⟩ .empty) ⟨(-107), 78027, (some ⟨(-159793), 89400, 0, (-40970)⟩)⟩ .empty) ⟨(-106), 81395, (some ⟨(-163518), 89400, 0, (-40970)⟩)⟩ (.node .empty ⟨(-105), 84840, (some ⟨(-167243), 89400, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-109), 71563, (some ⟨(-152299), 89054, (-108), (-40862)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-109), 71563, (some ⟨(-152299), 89054, (-108), (-40862)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-103), 91964, (some ⟨(-174693), 89400, 0, (-40970)⟩)⟩ .empty) ⟨(-102), 95642, (some ⟨(-178418), 89400, 0, (-40970)⟩)⟩ .empty) ⟨(-101), 99398, (some ⟨(-182143), 89400, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-100), 103231, (some ⟨(-185868), 89400, 0, (-40970)⟩)⟩ .empty) ⟨(-99), 107142, (some ⟨(-189593), 89400, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-97), 115197, (some ⟨(-197043), 89400, 0, (-40970)⟩)⟩ .empty) ⟨(-96), 119341, (some ⟨(-200768), 89400, 0, (-40970)⟩)⟩ .empty) ⟨(-95), 123373, (some ⟨(-205087), 89044, 529, (-40441)⟩)⟩ (.node .empty ⟨(-94), 127562, (some ⟨(-209975), 88319, 1553, (-39417)⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-98), 111131, (some ⟨(-193318), 89400, 0, (-40970)⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-98), 111131, (some ⟨(-193318), 89400, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-104), 88363, (some ⟨(-170968), 89400, 0, (-40970)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-104), 88363, (some ⟨(-170968), 89400, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-92), 136442, (some ⟨(-225806), 66176, 10721, (-30249)⟩)⟩ .empty) ⟨(-91), 140265, (some ⟨(-234798), 50495, 16934, (-24036)⟩)⟩ .empty) ⟨(-90), 142831, (some ⟨(-248300), 19751, 28664, (-12306)⟩)⟩ (.node (.node .empty ⟨(-89), 146007, (some ⟨(-260898), (-11944), 39975, 1⟩)⟩ .empty) ⟨(-88), 148821, (some ⟨(-262437), (-15524), 39676, 0⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-86), 154521, (some ⟨(-266508), (-17641), 39500, 1⟩)⟩ .empty) ⟨(-85), 157322, (some ⟨(-268559), (-18605), 39420, 1⟩)⟩ .empty) ⟨(-84), 160090, (some ⟨(-270597), (-19583), 39338, 0⟩)⟩ (.node .empty ⟨(-83), 163077, (some ⟨(-272734), (-20622), 39328, 77⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-87), 151676, (some ⟨(-264440), (-16690), 39579, 0⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-87), 151676, (some ⟨(-264440), (-16690), 39579, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-81), 169218, (some ⟨(-278678), (-23442), 40593, 1577⟩)⟩ .empty) ⟨(-80), 172284, (some ⟨(-281192), (-81148), 46980, 30328⟩)⟩ .empty) ⟨(-79), 174978, (some ⟨(-283361), (-84890), 47539, 32267⟩)⟩ (.node .empty ⟨(-78), 177207, (some ⟨(-283969), (-146091), 53381, 62922⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-74), 185222, (some ⟨(-285894), (-222906), 59054, 102642⟩)⟩ .empty) ⟨(-72), 189039, (some ⟨(-286053), (-238499), 59155, 111252⟩)⟩ .empty) ⟨(-69), 194293, (some ⟨(-285135), (-264440), 58860, 125761⟩)⟩ (.node .empty ⟨(-66), 199254, (some ⟨(-278776), (-274530), 53146, 129582⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-76), 181243, (some ⟨(-285423), (-188106), 56865, 84495⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-76), 181243, (some ⟨(-285423), (-188106), 56865, 84495⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-82), 166113, (some ⟨(-275814), (-22060), 40046, 915⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-82), 166113, (some ⟨(-275814), (-22060), 40046, 915⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-93), 131921, (some ⟨(-214554), 87751, 2270, (-38700)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-93), 131921, (some ⟨(-214554), 87751, 2270, (-38700)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-115), 53192, (some ⟨(-133137), 62356, 0, (-27368)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-115), 53192, (some ⟨(-133137), 62356, 0, (-27368)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-58), 214875, (some ⟨(-270968), (-305470), 44141, 150229⟩)⟩ .empty) ⟨(-54), 225920, (some ⟨(-260996), (-316236), 34251, 156480⟩)⟩ .empty) ⟨(-50), 240326, (some ⟨(-250312), (-328233), 23189, 164243⟩)⟩ (.node (.node .empty ⟨(-46), 256046, (some ⟨(-239217), (-340051), 10858, 172776⟩)⟩ .empty) ⟨(-43), 269305, (some ⟨(-232794), (-355340), 2391, 184598⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-38), 308693, (some ⟨(-215614), (-425985), (-17235), 228407⟩)⟩ .empty) ⟨(-36), 329317, (some ⟨(-189915), (-382809), (-37433), 202476⟩)⟩ .empty) ⟨(-35), 339869, (some ⟨(-178388), (-359425), (-46107), 189701⟩)⟩ (.node .empty ⟨(-34), 347483, (some ⟨(-189978), (-323544), (-41591), 164118⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-40), 290217, (some ⟨(-235277), (-435621), 0, 235777⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-40), 290217, (some ⟨(-235277), (-435621), 0, 235777⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-32), 363347, (some ⟨(-254685), (-192725), (-6209), 66795⟩)⟩ .empty) ⟨(-31), 370643, (some ⟨(-263924), (-153942), 0, 40712⟩)⟩ .empty) ⟨(-30), 377316, (some ⟨(-263861), (-150221), 0, 37573⟩)⟩ (.node (.node .empty ⟨(-29), 383839, (some ⟨(-263633), (-147030), 0, 34756⟩)⟩ .empty) ⟨(-28), 390229, (some ⟨(-263242), (-144326), 0, 32242⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-26), 402637, (some ⟨(-262025), (-140076), 0, 27905⟩)⟩ .empty) ⟨(-25), 408672, (some ⟨(-261209), (-138448), 0, 26032⟩)⟩ .empty) ⟨(-24), 414598, (some ⟨(-260261), (-137099), 0, 24319⟩)⟩ (.node .empty ⟨(-23), 420421, (some ⟨(-259182), (-136011), 0, 22758⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-27), 396491, (some ⟨(-262705), (-142018), 0, 29963⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-27), 396491, (some ⟨(-262705), (-142018), 0, 29963⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-33), 355826, (some ⟨(-216520), (-243687), (-27058), 108170⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-33), 355826, (some ⟨(-216520), (-243687), (-27058), 108170⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨(-21), 431759, (some ⟨(-256856), (-134265), 171, 19762⟩)⟩ .empty) ⟨(-20), 437238, (some ⟨(-272467), (-116549), 13827, 0⟩)⟩ .empty) ⟨(-19), 442187, (some ⟨(-269683), (-117868), 13244, 0⟩)⟩ (.node (.node .empty ⟨(-18), 447111, (some ⟨(-266876), (-119187), 12683, 0⟩)⟩ .empty) ⟨(-17), 451988, (some ⟨(-264018), (-120513), 12142, 0⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨(-15), 461558, (some ⟨(-265121), (-116986), 17332, (-7805)⟩)⟩ .empty) ⟨(-14), 466040, (some ⟨(-261807), (-118726), 16803, (-7633)⟩)⟩ .empty) ⟨(-13), 470468, (some ⟨(-258403), (-120487), 16262, (-7434)⟩)⟩ (.node .empty ⟨(-12), 474842, (some ⟨(-254908), (-122269), 15708, (-7206)⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨(-16), 456809, (some ⟨(-261894), (-121132), 12324, (-890)⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-16), 456809, (some ⟨(-261894), (-121132), 12324, (-890)⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨(-10), 483421, (some ⟨(-247637), (-125896), 14555, (-6660)⟩)⟩ .empty) ⟨(-9), 487624, (some ⟨(-243858), (-127741), 13950, (-6339)⟩)⟩ .empty) ⟨(-8), 491769, (some ⟨(-239981), (-129606), 13325, (-5984)⟩)⟩ (.node (.node .empty ⟨(-7), 495795, (some ⟨(-237006), (-138262), 13839, (-1952)⟩)⟩ .empty) ⟨(-6), 499742, (some ⟨(-233070), (-143043), 13443, 0⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨(-4), 507562, (some ⟨(-223977), (-145160), 11439, 0⟩)⟩ .empty) ⟨(-3), 511413, (some ⟨(-219340), (-146080), 10418, 0⟩)⟩ .empty) ⟨(-2), 515227, (some ⟨(-214652), (-146906), 9386, 0⟩)⟩ (.node .empty ⟨(-1), 519003, (some ⟨(-209921), (-147637), 8344, 0⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨(-5), 503671, (some ⟨(-228556), (-144147), 12448, 0⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨(-5), 503671, (some ⟨(-228556), (-144147), 12448, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨(-11), 479160, (some ⟨(-251320), (-124072), 15140, (-6949)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-11), 479160, (some ⟨(-251320), (-124072), 15140, (-6949)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-22), 426141, (some ⟨(-257976), (-135147), 0, 21322⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-22), 426141, (some ⟨(-257976), (-135147), 0, 21322⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨1, 526441, (some ⟨(-200356), (-148806), 6238, 0⟩)⟩ .empty) ⟨2, 530108, (some ⟨(-195525), (-149378), 5175, 72⟩)⟩ .empty) ⟨3, 533792, (some ⟨(-191056), (-149229), 4377, 0⟩)⟩ (.node (.node .empty ⟨4, 537419, (some ⟨(-186580), (-149171), 3566, 0⟩)⟩ .empty) ⟨5, 540990, (some ⟨(-182130), (-149049), 2758, 0⟩)⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨7, 547936, (some ⟨(-173308), (-148614), 1158, 0⟩)⟩ .empty) ⟨8, 551315, (some ⟨(-170988), (-146942), 1726, 0⟩)⟩ .empty) ⟨9, 554569, (some ⟨(-169047), (-146013), 2488, 520⟩)⟩ (.node .empty ⟨10, 556772, (some ⟨(-176343), (-156162), 10363, 12070⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨6, 544489, (some ⟨(-177699), (-148862), 1955, 0⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨6, 544489, (some ⟨(-177699), (-148862), 1955, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨12, 561421, (some ⟨(-205386), (-191615), 35860, 49796⟩)⟩ .empty) ⟨14, 564746, (some ⟨(-209547), (-205272), 41171, 61597⟩)⟩ .empty) ⟨16, 567675, (some ⟨(-206406), (-211666), 40540, 65351⟩)⟩ (.node (.node .empty ⟨18, 570289, (some ⟨(-208614), (-223266), 43599, 74365⟩)⟩ .empty) ⟨21, 574880, (some ⟨(-208927), (-238685), 45607, 85131⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨27, 582169, (some ⟨(-199987), (-266584), 42026, 101052⟩)⟩ .empty) ⟨30, 586319, (some ⟨(-197013), (-284062), 41123, 111333⟩)⟩ .empty) ⟨33, 590848, (some ⟨(-189824), (-296199), 37198, 116311⟩)⟩ (.node .empty ⟨36, 596112, (some ⟨(-181039), (-312736), 32278, 124085⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨24, 578329, (some ⟨(-206692), (-255276), 45574, 95859⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨24, 578329, (some ⟨(-206692), (-255276), 45574, 95859⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨11, 559374, (some ⟨(-195162), (-177350), 26635, 35282⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨11, 559374, (some ⟨(-195162), (-177350), 26635, 35282⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨42, 608613, (some ⟨(-162296), (-350030), 22086, 141387⟩)⟩ .empty) ⟨45, 615900, (some ⟨(-152809), (-370605), 17229, 150611⟩)⟩ .empty) ⟨48, 623945, (some ⟨(-137540), (-384885), 8965, 155633⟩)⟩ (.node (.node .empty ⟨50, 629655, (some ⟨(-127422), (-398687), 3533, 162176⟩)⟩ .empty) ⟨52, 635767, (some ⟨(-119404), (-407609), 0, 164293⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨56, 650407, (some ⟨(-113404), (-425397), 0, 164827⟩)⟩ .empty) ⟨58, 658875, (some ⟨(-110466), (-433359), 0, 164326⟩)⟩ .empty) ⟨60, 668391, (some ⟨(-107638), (-441887), 0, 164137⟩)⟩ (.node .empty ⟨61, 673390, (some ⟨(-106119), (-443078), 0, 162114⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨54, 642619, (some ⟨(-116469), (-417832), 0, 165552⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨54, 642619, (some ⟨(-116469), (-417832), 0, 165552⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨63, 683477, (some ⟨(-88787), (-394548), (-6069), 131061⟩)⟩ .empty) ⟨64, 687919, (some ⟨(-72742), (-347395), (-11355), 105478⟩)⟩ .empty) ⟨65, 692451, (some ⟨(-62462), (-323081), (-14235), 92496⟩)⟩ (.node .empty ⟨66, 696501, (some ⟨(-37941), (-225362), (-18325), 45515⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨68, 699967, (some ⟨(-15203), (-124155), (-18257), 0⟩)⟩ .empty) ⟨69, 702079, (some ⟨(-11601), (-122789), (-19154), 0⟩)⟩ .empty) ⟨70, 704154, (some ⟨(-8780), (-121927), (-19734), 0⟩)⟩ (.node .empty ⟨71, 706195, (some ⟨(-5998), (-121043), (-20305), 0⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨67, 697695, (some ⟨(-23121), (-154555), (-18190), 13255⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨67, 697695, (some ⟨(-23121), (-154555), (-18190), 13255⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨62, 678607, (some ⟨(-104355), (-436959), 0, 155656⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨62, 678607, (some ⟨(-104355), (-436959), 0, 155656⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨39, 602033, (some ⟨(-172116), (-330308), 27406, 132117⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨39, 602033, (some ⟨(-172116), (-330308), 27406, 132117⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨0, 522741, (some ⟨(-205153), (-148270), 7294, 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨0, 522741, (some ⟨(-205153), (-148270), 7294, 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-62), 206426, (some ⟨(-275413), (-290846), 49319, 140146⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-62), 206426, (some ⟨(-275413), (-290846), 49319, 140146⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 9 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-211), (-110059), (some ⟨(-7623), (-30894), (-1653), (-9246)⟩)⟩ .empty) ⟨(-186), (-84552), (some ⟨(-37037), 22680, (-3361), (-37609)⟩)⟩ .empty) ⟨(-171), (-67177), (some ⟨(-58379), 19443, 0, (-30422)⟩)⟩ (.node (.node .empty ⟨(-162), (-54529), (some ⟨(-71316), 18116, 0, (-27349)⟩)⟩ .empty) ⟨(-155), (-42899), (some ⟨(-83679), 40981, 0, (-40970)⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-148), (-29824), (some ⟨(-95632), 40981, 0, (-40970)⟩)⟩ .empty) ⟨(-145), (-23821), (some ⟨(-101607), 40404, 713, (-40257)⟩)⟩ .empty) ⟨(-143), (-20109), (some ⟨(-106443), 39352, 1897, (-39073)⟩)⟩ (.node .empty ⟨(-141), (-16293), (some ⟨(-110860), 38485, 2692, (-38278)⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-151), (-35642), (some ⟨(-90509), 40981, 0, (-40970)⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-151), (-35642), (some ⟨(-90509), 40981, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-138), (-9883), (some ⟨(-118481), 34323, 4971, (-35999)⟩)⟩ .empty) ⟨(-137), (-7984), (some ⟨(-123965), 22911, 9253, (-31717)⟩)⟩ .empty) ⟨(-136), (-6081), (some ⟨(-126090), 22562, 9727, (-31243)⟩)⟩ (.node .empty ⟨(-135), (-4025), (some ⟨(-127920), 22294, 9928, (-31042)⟩)⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-133), (-8), (some ⟨(-132500), 14448, 11606, (-26643)⟩)⟩ .empty) ⟨(-131), 3763, (some ⟨(-138698), (-23003), 16896, (-6770)⟩)⟩ .empty) ⟨(-129), 7368, (some ⟨(-140813), (-24159), 16483, (-6346)⟩)⟩ (.node .empty ⟨(-127), 11124, (some ⟨(-142648), (-25178), 15887, (-6084)⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-134), (-1989), (some ⟨(-129916), 21967, 10267, (-30703)⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-134), (-1989), (some ⟨(-129916), 21967, 10267, (-30703)⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-139), (-11975), (some ⟨(-115404), 37397, 3591, (-37379)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-139), (-11975), (some ⟨(-115404), 37397, 3591, (-37379)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-123), 19000, (some ⟨(-147530), (-28711), 15839, (-3817)⟩)⟩ .empty) ⟨(-121), 23470, (some ⟨(-149772), (-30574), 15653, (-2686)⟩)⟩ .empty) ⟨(-119), 27938, (some ⟨(-150917), (-36514), 14868, 0⟩)⟩ (.node .empty ⟨(-117), 32511, (some ⟨(-151795), (-37386), 13573, 0⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-113), 41947, (some ⟨(-154356), (-37906), 11526, 0⟩)⟩ .empty) ⟨(-111), 46902, (some ⟨(-155042), (-38493), 10102, 0⟩)⟩ .empty) ⟨(-109), 52001, (some ⟨(-153404), (-58904), 8763, 11707⟩)⟩ (.node .empty ⟨(-106), 60033, (some ⟨(-153033), (-68222), 6309, 17774⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-115), 37214, (some ⟨(-153606), (-37186), 12913, 0⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-115), 37214, (some ⟨(-153606), (-37186), 12913, 0⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-101), 74690, (some ⟨(-149885), (-83367), 0, 28703⟩)⟩ .empty) ⟨(-99), 81942, (some ⟨(-151722), (-70249), (-1780), 20782⟩)⟩ .empty) ⟨(-97), 89560, (some ⟨(-150568), (-58054), (-5225), 12529⟩)⟩ (.node .empty ⟨(-95), 97090, (some ⟨(-152703), (-38911), (-6233), 0⟩)⟩ .empty))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-92), 109886, (some ⟨(-153567), (-38290), (-8744), 0⟩)⟩ .empty) ⟨(-91), 114514, (some ⟨(-157382), (-39904), (-7622), 0⟩)⟩ .empty) ⟨(-90), 118218, (some ⟨(-155624), (-27231), (-9142), (-6501)⟩)⟩ (.node .empty ⟨(-89), 121397, (some ⟨(-159029), (-23018), (-7319), (-8712)⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-93), 105610, (some ⟨(-153660), (-38737), (-7702), 0⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-93), 105610, (some ⟨(-153660), (-38737), (-7702), 0⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-103), 68514, (some ⟨(-149807), (-84995), 2216, 28847⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-103), 68514, (some ⟨(-149807), (-84995), 2216, 28847⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-125), 15017, (some ⟨(-145135), (-26899), 15900, (-4967)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-125), 15017, (some ⟨(-145135), (-26899), 15900, (-4967)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-87), 129612, (some ⟨(-168513), (-21584), 0, (-6199)⟩)⟩ .empty) ⟨(-86), 133616, (some ⟨(-170712), (-17406), 0, (-9814)⟩)⟩ .empty) ⟨(-85), 137600, (some ⟨(-171777), (-18704), 0, (-8464)⟩)⟩ (.node (.node .empty ⟨(-84), 141581, (some ⟨(-173900), (-14628), 0, (-12103)⟩)⟩ .empty) ⟨(-83), 145560, (some ⟨(-175004), (-16128), 0, (-10689)⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-81), 153516, (some ⟨(-178141), (-13737), 0, (-12928)⟩)⟩ .empty) ⟨(-80), 157486, (some ⟨(-180130), (-8584), 0, (-17637)⟩)⟩ .empty) ⟨(-79), 161469, (some ⟨(-181242), (-10367), 0, (-16167)⟩)⟩ (.node .empty ⟨(-78), 165424, (some ⟨(-184025), 7141, 0, (-31689)⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-82), 149534, (some ⟨(-177017), (-12053), 0, (-14401)⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-82), 149534, (some ⟨(-177017), (-12053), 0, (-14401)⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-76), 173264, (some ⟨(-185934), 7413, 0, (-32083)⟩)⟩ .empty) ⟨(-75), 177183, (some ⟨(-186863), 7505, 0, (-32257)⟩)⟩ .empty) ⟨(-74), 181126, (some ⟨(-187784), 7579, 0, (-32421)⟩)⟩ (.node .empty ⟨(-73), 185084, (some ⟨(-188690), 7630, 0, (-32574)⟩)⟩ .empty))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-71), 193027, (some ⟨(-190467), 7680, 0, (-32851)⟩)⟩ .empty) ⟨(-70), 197012, (some ⟨(-191582), 7902, 220, (-33252)⟩)⟩ .empty) ⟨(-69), 200986, (some ⟨(-193207), 8563, 902, (-34216)⟩)⟩ (.node .empty ⟨(-68), 204936, (some ⟨(-194820), 9182, 1607, (-35183)⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-72), 189051, (some ⟨(-189586), 7664, 0, (-32717)⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-72), 189051, (some ⟨(-189586), 7664, 0, (-32717)⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-77), 169341, (some ⟨(-184988), 7293, 0, (-31894)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-77), 169341, (some ⟨(-184988), 7293, 0, (-31894)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-66), 212740, (some ⟨(-200594), 6815, 5203, (-35767)⟩)⟩ .empty) ⟨(-65), 216589, (some ⟨(-201942), 5084, 5775, (-35195)⟩)⟩ .empty) ⟨(-64), 220429, (some ⟨(-203268), 3245, 6352, (-34618)⟩)⟩ (.node .empty ⟨(-63), 224264, (some ⟨(-204510), 1400, 6893, (-34077)⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-61), 231929, (some ⟨(-206702), (-2503), 7834, (-32927)⟩)⟩ .empty) ⟨(-60), 235759, (some ⟨(-207614), (-4420), 8206, (-32395)⟩)⟩ .empty) ⟨(-59), 239583, (some ⟨(-208996), (-7620), 8974, (-31361)⟩)⟩ (.node .empty ⟨(-58), 243396, (some ⟨(-208947), (-7723), 8690, (-31636)⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-62), 228098, (some ⟨(-205679), (-525), 7408, (-33518)⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-62), 228098, (some ⟨(-205679), (-525), 7408, (-33518)⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-56), 250992, (some ⟨(-210358), (-12115), 9423, (-30537)⟩)⟩ .empty) ⟨(-55), 254796, (some ⟨(-210614), (-13433), 9493, (-30357)⟩)⟩ .empty) ⟨(-54), 258601, (some ⟨(-210388), (-13541), 9205, (-30636)⟩)⟩ (.node .empty ⟨(-53), 262407, (some ⟨(-210504), (-14721), 9231, (-30512)⟩)⟩ .empty))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-51), 270029, (some ⟨(-210426), (-16531), 9120, (-30472)⟩)⟩ .empty) ⟨(-50), 273840, (some ⟨(-210165), (-16867), 8918, (-30646)⟩)⟩ .empty) ⟨(-49), 277652, (some ⟨(-210057), (-17857), 8886, (-30595)⟩)⟩ (.node .empty ⟨(-48), 281466, (some ⟨(-209918), (-18883), 8862, (-30534)⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-52), 266217, (some ⟨(-210519), (-15736), 9205, (-30453)⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-52), 266217, (some ⟨(-210519), (-15736), 9205, (-30453)⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-57), 247192, (some ⟨(-210087), (-10895), 9375, (-30687)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-57), 247192, (some ⟨(-210087), (-10895), 9375, (-30687)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-67), 208940, (some ⟨(-197694), 10839, 3447, (-37523)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-67), 208940, (some ⟨(-197694), 10839, 3447, (-37523)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-88), 125602, (some ⟨(-166201), (-26157), 0, (-2288)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-88), 125602, (some ⟨(-166201), (-26157), 0, (-2288)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-46), 289084, (some ⟨(-209212), (-19551), 8490, (-30850)⟩)⟩ .empty) ⟨(-45), 292894, (some ⟨(-208832), (-19863), 8310, (-31004)⟩)⟩ .empty) ⟨(-44), 296705, (some ⟨(-208406), (-19985), 8096, (-31208)⟩)⟩ (.node (.node .empty ⟨(-43), 300511, (some ⟨(-208147), (-21266), 8134, (-31063)⟩)⟩ .empty) ⟨(-42), 304254, (some ⟨(-210834), (-24482), 10844, (-28085)⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-40), 311179, (some ⟨(-221662), (-33575), 20780, (-17392)⟩)⟩ .empty) ⟨(-39), 314368, (some ⟨(-225258), (-37823), 23986, (-13832)⟩)⟩ .empty) ⟨(-37), 320941, (some ⟨(-226635), (-43161), 25222, (-12151)⟩)⟩ (.node .empty ⟨(-35), 327137, (some ⟨(-226293), (-43922), 24722, (-12587)⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-41), 307824, (some ⟨(-216224), (-28799), 15850, (-22720)⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-41), 307824, (some ⟨(-216224), (-28799), 15850, (-22720)⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-31), 338886, (some ⟨(-225825), (-71249), 26006, 0⟩)⟩ .empty) ⟨(-29), 344922, (some ⟨(-229099), (-67302), 28442, 0⟩)⟩ .empty) ⟨(-26), 353846, (some ⟨(-232037), (-65907), 29985, 0⟩)⟩ (.node .empty ⟨(-23), 362474, (some ⟨(-236176), (-88382), 34050, 13749⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-15), 383582, (some ⟨(-226903), (-207866), 35503, 83627⟩)⟩ .empty) ⟨(-10), 395337, (some ⟨(-216519), (-215177), 26821, 87268⟩)⟩ .empty) ⟨(-6), 407578, (some ⟨(-191997), (-200733), 9051, 73336⟩)⟩ (.node .empty ⟨(-3), 419002, (some ⟨(-179272), (-207627), 0, 76491⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-19), 373618, (some ⟨(-232631), (-166666), 37395, 58665⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-19), 373618, (some ⟨(-232631), (-166666), 37395, 58665⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-33), 333294, (some ⟨(-226309), (-48001), 24830, (-11089)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-33), 333294, (some ⟨(-226309), (-48001), 24830, (-11089)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨2, 443526, (some ⟨(-181388), (-176079), 0, 49795⟩)⟩ .empty) ⟨4, 452772, (some ⟨(-179566), (-155649), 0, 35303⟩)⟩ .empty) ⟨6, 460768, (some ⟨(-176936), (-141504), 0, 25040⟩)⟩ (.node .empty ⟨8, 468284, (some ⟨(-173908), (-130697), 0, 17134⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨11, 479480, (some ⟨(-166674), (-102693), 0, 0⟩)⟩ .empty) ⟨12, 483379, (some ⟨(-165677), (-103973), 0, 0⟩)⟩ .empty) ⟨13, 487229, (some ⟨(-164574), (-105293), 0, 0⟩)⟩ (.node .empty ⟨14, 491025, (some ⟨(-163352), (-106656), 0, 0⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨10, 476257, (some ⟨(-170430), (-121107), 0, 10264⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨10, 476257, (some ⟨(-170430), (-121107), 0, 10264⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨16, 498463, (some ⟨(-160607), (-109483), 0, 0⟩)⟩ .empty) ⟨17, 502099, (some ⟨(-159072), (-110949), 0, 0⟩)⟩ .empty) ⟨18, 505580, (some ⟨(-156516), (-103475), 0, (-4088)⟩)⟩ (.node .empty ⟨19, 508962, (some ⟨(-153196), (-86769), 0, (-12153)⟩)⟩ .empty))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨21, 515371, (some ⟨(-149726), (-86740), 0, (-13131)⟩)⟩ .empty) ⟨22, 517749, (some ⟨(-154407), (-79226), 6130, (-21972)⟩)⟩ .empty) ⟨23, 520605, (some ⟨(-152032), (-79966), 5855, (-21910)⟩)⟩ (.node .empty ⟨24, 523425, (some ⟨(-149545), (-80778), 5507, (-21750)⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨20, 512219, (some ⟨(-151486), (-86842), 0, (-12609)⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨20, 512219, (some ⟨(-151486), (-86842), 0, (-12609)⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨15, 494809, (some ⟨(-162017), (-108058), 0, 0⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨15, 494809, (some ⟨(-162017), (-108058), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨0, 433973, (some ⟨(-181813), (-199900), 0, 67145⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨0, 433973, (some ⟨(-181813), (-199900), 0, 67145⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨26, 528946, (some ⟨(-144440), (-82432), 4779, (-21374)⟩)⟩ .empty) ⟨27, 531649, (some ⟨(-141822), (-83275), 4397, (-21156)⟩)⟩ .empty) ⟨28, 534313, (some ⟨(-139159), (-84127), 4000, (-20917)⟩)⟩ (.node (.node .empty ⟨29, 536939, (some ⟨(-136450), (-84990), 3587, (-20654)⟩)⟩ .empty) ⟨30, 539519, (some ⟨(-133786), (-84681), 3201, (-20848)⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨32, 544575, (some ⟨(-128386), (-85060), 2395, (-20788)⟩)⟩ .empty) ⟨33, 547048, (some ⟨(-125568), (-85921), 1938, (-20453)⟩)⟩ .empty) ⟨34, 549476, (some ⟨(-123262), (-86915), 1931, (-19658)⟩)⟩ (.node .empty ⟨35, 551857, (some ⟨(-120352), (-89491), 1512, (-18326)⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨31, 542066, (some ⟨(-131158), (-84210), 2830, (-21096)⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨31, 542066, (some ⟨(-131158), (-84210), 2830, (-21096)⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨37, 556248, (some ⟨(-118446), (-95667), 3761, (-12563)⟩)⟩ .empty) ⟨38, 558391, (some ⟨(-116094), (-96826), 3584, (-11611)⟩)⟩ .empty) ⟨39, 560494, (some ⟨(-113745), (-98052), 3397, (-10578)⟩)⟩ (.node .empty ⟨40, 562561, (some ⟨(-111477), (-98440), 3212, (-10016)⟩)⟩ .empty))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨42, 566591, (some ⟨(-106882), (-99207), 2738, (-8896)⟩)⟩ .empty) ⟨43, 568540, (some ⟨(-105082), (-100088), 2895, (-7734)⟩)⟩ .empty) ⟨44, 570416, (some ⟨(-103403), (-100584), 3096, (-6792)⟩)⟩ (.node .empty ⟨46, 574145, (some ⟨(-98808), (-100395), 2360, (-6337)⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨41, 564593, (some ⟨(-109178), (-98803), 2983, (-9477)⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨41, 564593, (some ⟨(-109178), (-98803), 2983, (-9477)⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨36, 554071, (some ⟨(-120727), (-93692), 3816, (-14006)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨36, 554071, (some ⟨(-120727), (-93692), 3816, (-14006)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨50, 581400, (some ⟨(-89932), (-97926), 879, (-6820)⟩)⟩ .empty) ⟨52, 584914, (some ⟨(-85458), (-96575), 20, (-7177)⟩)⟩ .empty) ⟨54, 588462, (some ⟨(-82024), (-95553), 0, (-6892)⟩)⟩ (.node .empty ⟨56, 591841, (some ⟨(-78727), (-93909), 0, (-7131)⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨60, 598150, (some ⟨(-72935), (-96370), 457, (-2960)⟩)⟩ .empty) ⟨63, 602385, (some ⟨(-72183), (-97997), 3017, 0⟩)⟩ .empty) ⟨67, 607509, (some ⟨(-72191), (-103192), 6060, 5131⟩)⟩ (.node .empty ⟨72, 612904, (some ⟨(-70160), (-116997), 7180, 15307⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨58, 595090, (some ⟨(-75430), (-95188), 0, (-5049)⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨58, 595090, (some ⟨(-75430), (-95188), 0, (-5049)⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨82, 625874, (some ⟨(-54784), (-137034), 841, 25228⟩)⟩ .empty) ⟨87, 632565, (some ⟨(-50427), (-151559), 0, 31136⟩)⟩ .empty) ⟨91, 639382, (some ⟨(-47796), (-159610), 0, 32541⟩)⟩ (.node .empty ⟨94, 645171, (some ⟨(-45844), (-164204), 0, 32536⟩)⟩ .empty))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨100, 654289, (some ⟨(-20362), (-105525), (-8333), 0⟩)⟩ .empty) ⟨102, 657462, (some ⟨(-15843), (-105049), (-9703), 0⟩)⟩ .empty) ⟨104, 660119, (some ⟨(-10490), (-90355), (-10634), (-7065)⟩)⟩ (.node .empty ⟨106, 662557, (some ⟨(-6773), (-80959), (-11022), (-11560)⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨97, 650141, (some ⟨(-29457), (-116067), (-5640), 5176⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨97, 650141, (some ⟨(-29457), (-116067), (-5640), 5176⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨77, 619443, (some ⟨(-63212), (-126350), 4474, 20223⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨77, 619443, (some ⟨(-63212), (-126350), 4474, 20223⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨48, 577812, (some ⟨(-94349), (-99162), 1631, (-6580)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨48, 577812, (some ⟨(-94349), (-99162), 1631, (-6580)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨25, 526204, (some ⟨(-147014), (-81600), 5149, (-21572)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨25, 526204, (some ⟨(-147014), (-81600), 5149, (-21572)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-47), 285273, (some ⟨(-209523), (-19000), 8622, (-30764)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-47), 285273, (some ⟨(-209523), (-19000), 8622, (-30764)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 9 c d
def g4lll : Staircase := (.node (.node (.node (.node .empty ⟨(-153), (-28703), (some ⟨(-77217), (-11832), (-7828), (-17550)⟩)⟩ .empty) ⟨(-130), 12079, (some ⟨(-115682), 26042, 0, (-38437)⟩)⟩ .empty) ⟨(-115), 51242, (some ⟨(-134873), 27562, 609, (-40361)⟩)⟩ (.node .empty ⟨(-103), 78187, (some ⟨(-151049), 16537, 4263, (-36707)⟩)⟩ .empty)) ⟨(-94), 102784, (some ⟨(-159803), 12122, 5109, (-35861)⟩)⟩ (.node (.node .empty ⟨(-87), 117227, (some ⟨(-173124), (-5118), 13122, (-27421)⟩)⟩ .empty) ⟨(-80), 138724, (some ⟨(-183504), (-31227), 19276, (-11377)⟩)⟩ (.node .empty ⟨(-74), 155637, (some ⟨(-185229), (-42424), 18202, (-6683)⟩)⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-64), 183354, (some ⟨(-186060), (-56546), 15218, 0⟩)⟩ .empty) ⟨(-59), 198199, (some ⟨(-181967), (-59520), 10382, 0⟩)⟩ (.node .empty ⟨(-55), 211407, (some ⟨(-176026), (-61535), 4942, 0⟩)⟩ .empty)) ⟨(-52), 221851, (some ⟨(-171591), (-61851), 959, 0⟩)⟩ (.node (.node .empty ⟨(-49), 231413, (some ⟨(-170925), (-49220), 0, (-8853)⟩)⟩ .empty) ⟨(-46), 241059, (some ⟨(-171526), (-45166), 0, (-12678)⟩)⟩ (.node .empty ⟨(-44), 248149, (some ⟨(-171653), (-42251), 0, (-15189)⟩)⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-69), 169650, (some ⟨(-186984), (-53520), 17931, (-594)⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-69), 169650, (some ⟨(-186984), (-53520), 17931, (-594)⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-40), 261919, (some ⟨(-171321), (-35050), 0, (-20474)⟩)⟩ .empty) ⟨(-38), 268559, (some ⟨(-171255), (-34684), 0, (-21330)⟩)⟩ (.node .empty ⟨(-36), 275810, (some ⟨(-171053), (-34507), 0, (-22067)⟩)⟩ .empty)) ⟨(-35), 279433, (some ⟨(-170888), (-34487), 0, (-22398)⟩)⟩ (.node (.node .empty ⟨(-34), 283052, (some ⟨(-170701), (-34495), 0, (-22710)⟩)⟩ .empty) ⟨(-33), 286643, (some ⟨(-170471), (-34541), 0, (-23002)⟩)⟩ (.node .empty ⟨(-32), 290215, (some ⟨(-170204), (-34621), 0, (-23275)⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-30), 297194, (some ⟨(-172827), (-31655), 3012, (-27679)⟩)⟩ .empty) ⟨(-29), 300667, (some ⟨(-172699), (-30215), 3409, (-28936)⟩)⟩ (.node .empty ⟨(-28), 304071, (some ⟨(-172526), (-30128), 3702, (-29514)⟩)⟩ .empty)) ⟨(-27), 307444, (some ⟨(-172046), (-29037), 3815, (-30352)⟩)⟩ (.node (.node .empty ⟨(-26), 310653, (some ⟨(-172247), (-22418), 4861, (-34240)⟩)⟩ .empty) ⟨(-25), 313923, (some ⟨(-171583), (-22433), 4738, (-34362)⟩)⟩ (.node .empty ⟨(-24), 317207, (some ⟨(-171003), (-22819), 4681, (-34387)⟩)⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-31), 293786, (some ⟨(-169969), (-34678), 53, (-23598)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-31), 293786, (some ⟨(-169969), (-34678), 53, (-23598)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-42), 255142, (some ⟨(-171327), (-36163), 0, (-19200)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-42), 255142, (some ⟨(-171327), (-36163), 0, (-19200)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-22), 323720, (some ⟨(-169793), (-23631), 4577, (-34423)⟩)⟩ .empty) ⟨(-21), 326954, (some ⟨(-169121), (-23814), 4491, (-34494)⟩)⟩ (.node .empty ⟨(-20), 330194, (some ⟨(-168489), (-24333), 4459, (-34483)⟩)⟩ .empty)) ⟨(-19), 333397, (some ⟨(-167805), (-24631), 4394, (-34523)⟩)⟩ (.node (.node .empty ⟨(-18), 336613, (some ⟨(-167141), (-25290), 4383, (-34479)⟩)⟩ .empty) ⟨(-17), 339771, (some ⟨(-166406), (-25499), 4307, (-34538)⟩)⟩ (.node .empty ⟨(-16), 342947, (some ⟨(-165665), (-25774), 4241, (-34581)⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-14), 347582, (some ⟨(-164635), (-27484), 4635, (-34044)⟩)⟩ .empty) ⟨(-13), 350694, (some ⟨(-163982), (-28185), 4722, (-33899)⟩)⟩ (.node .empty ⟨(-12), 353783, (some ⟨(-163537), (-29469), 5052, (-33462)⟩)⟩ .empty)) ⟨(-11), 357734, (some ⟨(-163841), (-33845), 6309, (-31840)⟩)⟩ (.node (.node .empty ⟨(-10), 360934, (some ⟨(-162975), (-34123), 6277, (-31849)⟩)⟩ .empty) ⟨(-9), 363895, (some ⟨(-162138), (-34119), 6251, (-31875)⟩)⟩ (.node .empty ⟨(-8), 366851, (some ⟨(-161343), (-34135), 6258, (-31867)⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-15), 344459, (some ⟨(-165278), (-27036), 4572, (-34145)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-15), 344459, (some ⟨(-165278), (-27036), 4572, (-34145)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-4), 378810, (some ⟨(-157428), (-38539), 6085, (-30228)⟩)⟩ .empty) ⟨(-2), 384707, (some ⟨(-155219), (-40285), 5849, (-29652)⟩)⟩ (.node .empty ⟨0, 391037, (some ⟨(-153014), (-42481), 5699, (-28774)⟩)⟩ .empty)) ⟨2, 397114, (some ⟨(-150687), (-44229), 5476, (-28086)⟩)⟩ (.node (.node .empty ⟨4, 402742, (some ⟨(-148090), (-44536), 4972, (-28213)⟩)⟩ .empty) ⟨7, 410969, (some ⟨(-144944), (-45132), 4905, (-27733)⟩)⟩ (.node .empty ⟨10, 418832, (some ⟨(-145822), (-49636), 8176, (-22753)⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨19, 442228, (some ⟨(-141195), (-59941), 10384, (-15076)⟩)⟩ .empty) ⟨26, 460558, (some ⟨(-137189), (-81786), 12189, 0⟩)⟩ (.node .empty ⟨34, 477761, (some ⟨(-117294), (-86326), 1161, 0⟩)⟩ .empty)) ⟨43, 502532, (some ⟨(-111003), (-92958), 0, 0⟩)⟩ (.node (.node .empty ⟨54, 529417, (some ⟨(-98514), (-73815), 0, (-16762)⟩)⟩ .empty) ⟨72, 553756, (some ⟨(-70584), (-54530), 124, (-27414)⟩)⟩ (.node .empty ⟨85, 569628, (some ⟨(-53990), (-57047), 0, (-22063)⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨14, 429369, (some ⟨(-145439), (-55096), 10560, (-17950)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨14, 429369, (some ⟨(-145439), (-55096), 10560, (-17950)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-6), 372790, (some ⟨(-159415), (-36408), 6168, (-31047)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-6), 372790, (some ⟨(-159415), (-36408), 6168, (-31047)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-23), 320452, (some ⟨(-170408), (-23223), 4629, (-34405)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-23), 320452, (some ⟨(-170408), (-23223), 4629, (-34405)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box011
