module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box025
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨7500,10000,13000,14000⟩
def d : ℤ := 96
def c : ℤ := 40970
def checker1 := pointPass box start 0 10 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-433), (-52223), (some ⟨4884, (-11505), (-5617), (-30964)⟩)⟩ .empty) ⟨(-362), (-52004), (some ⟨5925, (-13958), (-6814), (-28830)⟩)⟩ (.node .empty ⟨(-309), (-51129), (some ⟨9934, (-23261), (-11542), (-20562)⟩)⟩ .empty)) ⟨(-285), (-50453), (some ⟨13050, (-30557), (-15162), (-14161)⟩)⟩ (.node (.node .empty ⟨(-268), (-49809), (some ⟨15942, (-37100), (-18716), (-8127)⟩)⟩ .empty) ⟨(-258), (-49336), (some ⟨17987, (-41609), (-21339), (-3803)⟩)⟩ (.node .empty ⟨(-251), (-48946), (some ⟨19781, (-45759), (-23467), (-96)⟩)⟩ .empty)))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-241), (-47903), (some ⟨21238, (-43380), (-27387), 2026⟩)⟩ .empty) ⟨(-237), (-47346), (some ⟨22209, (-45121), (-28984), 4233⟩)⟩ (.node .empty ⟨(-232), (-46582), (some ⟨23592, (-47682), (-31160), 7313⟩)⟩ .empty)) ⟨(-228), (-45920), (some ⟨25048, (-50624), (-33083), 10293⟩)⟩ (.node (.node .empty ⟨(-224), (-45198), (some ⟨26628, (-53817), (-35169), 13526⟩)⟩ .empty) ⟨(-220), (-44411), (some ⟨28439, (-57177), (-37478), 16966⟩)⟩ (.node .empty ⟨(-216), (-43560), (some ⟨29901, (-59803), (-39893), 20298⟩)⟩ .empty)))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-246), (-48531), (some ⟨20083, (-42454), (-25428), 0⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-246), (-48531), (some ⟨20083, (-42454), (-25428), 0⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-208), (-41617), (some ⟨33644, (-66940), (-45438), 28372⟩)⟩ .empty) ⟨(-204), (-40505), (some ⟨36016, (-71660), (-48642), 33261⟩)⟩ (.node .empty ⟨(-200), (-39293), (some ⟨38058, (-75332), (-52051), 37954⟩)⟩ .empty)) ⟨(-196), (-37957), (some ⟨40404, (-79158), (-55833), 42970⟩)⟩ (.node (.node .empty ⟨(-192), (-36489), (some ⟨43464, (-85155), (-60063), 49329⟩)⟩ .empty) ⟨(-187), (-34435), (some ⟨47010, (-91632), (-65805), 57338⟩)⟩ (.node .empty ⟨(-182), (-32108), (some ⟨50987, (-98884), (-72294), 66365⟩)⟩ .empty)))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-172), (-26417), (some ⟨60468, (-116099), (-88025), 88116⟩)⟩ .empty) ⟨(-168), (-23662), (some ⟨64726, (-123655), (-95507), 98226⟩)⟩ (.node .empty ⟨(-165), (-21385), (some ⟨68118, (-128855), (-101660), 106008⟩)⟩ .empty)) ⟨(-162), (-18894), (some ⟨72831, (-137771), (-108694), 116177⟩)⟩ (.node (.node .empty ⟨(-159), (-16177), (some ⟨75208, (-140879), (-115392), 123869⟩)⟩ .empty) ⟨(-156), (-13203), (some ⟨80643, (-151060), (-123731), 135782⟩)⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-177), (-29453), (some ⟨55437, (-106972), (-79648), 76548⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-177), (-29453), (some ⟨55437, (-106972), (-79648), 76548⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-212), (-42633), (some ⟨31478, (-62630), (-42513), 23907⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-212), (-42633), (some ⟨31478, (-62630), (-42513), 23907⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-152), (-8781), (some ⟨85665, (-158150), (-134944), 149173⟩)⟩ .empty) ⟨(-150), (-6348), (some ⟨89951, (-166063), (-141695), 158686⟩)⟩ (.node .empty ⟨(-148), (-3757), (some ⟨92674, (-170269), (-148132), 166532⟩)⟩ .empty)) ⟨(-146), (-996), (some ⟨95548, (-174716), (-154963), 174853⟩)⟩ (.node (.node .empty ⟨(-144), 1958, (some ⟨98514, (-179284), (-162187), 183607⟩)⟩ .empty) ⟨(-142), 5111, (some ⟨101650, (-184120), (-169867), 192905⟩)⟩ (.node .empty ⟨(-140), 8491, (some ⟨107148, (-194079), (-179054), 205555⟩)⟩ .empty)))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-136), 15979, (some ⟨114367, (-205218), (-197082), 227313⟩)⟩ .empty) ⟨(-134), 20132, (some ⟨115920, (-205134), (-205769), 235577⟩)⟩ (.node .empty ⟨(-132), 24596, (some ⟨119827, (-211072), (-216196), 247979⟩)⟩ .empty)) ⟨(-130), 29387, (some ⟨123979, (-217391), (-227343), 261229⟩)⟩ (.node (.node .empty ⟨(-129), 31918, (some ⟨124623, (-217523), (-232382), 266240⟩)⟩ .empty) ⟨(-128), 34540, (some ⟨125308, (-217732), (-237590), 271445⟩)⟩ (.node .empty ⟨(-127), 37258, (some ⟨129317, (-223683), (-244729), 280355⟩)⟩ .empty)))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-138), 12103, (some ⟨108321, (-194370), (-186664), 213131⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-138), 12103, (some ⟨108321, (-194370), (-186664), 213131⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-125), 43010, (some ⟨130673, (-224011), (-255962), 291548⟩)⟩ .empty) ⟨(-124), 46050, (some ⟨134631, (-230796), (-263714), 301618⟩)⟩ (.node .empty ⟨(-123), 49208, (some ⟨135301, (-230911), (-269779), 307644⟩)⟩ .empty)) ⟨(-122), 52480, (some ⟨136020, (-231114), (-276058), 313913⟩)⟩ (.node (.node .empty ⟨(-121), 55884, (some ⟨136656, (-231170), (-282478), 320273⟩)⟩ .empty) ⟨(-120), 59414, (some ⟨137344, (-231316), (-289128), 326894⟩)⟩ (.node .empty ⟨(-119), 63084, (some ⟨141662, (-238588), (-298218), 338459⟩)⟩ .empty)))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-117), 70850, (some ⟨143011, (-238767), (-312635), 352774⟩)⟩ .empty) ⟨(-116), 74960, (some ⟨140050, (-230814), (-317769), 354775⟩)⟩ (.node .empty ⟨(-115), 79233, (some ⟨140559, (-230661), (-325424), 362300⟩)⟩ .empty)) ⟨(-114), 83666, (some ⟨141125, (-230607), (-333368), 370148⟩)⟩ (.node (.node .empty ⟨(-113), 88281, (some ⟨141583, (-230373), (-341502), 378124⟩)⟩ .empty) ⟨(-112), 93066, (some ⟨142374, (-229713), (-350032), 386085⟩)⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-118), 66892, (some ⟨138595, (-231394), (-302981), 340615⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-118), 66892, (some ⟨138595, (-231394), (-302981), 340615⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-126), 40083, (some ⟨129972, (-223806), (-250251), 285843⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-126), 40083, (some ⟨129972, (-223806), (-250251), 285843⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-154), (-11057), (some ⟨82975, (-154672), (-129133), 142397⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-154), (-11057), (some ⟨82975, (-154672), (-129133), 142397⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-110), 103214, (some ⟨138914, (-221338), (-364651), 397672⟩)⟩ .empty) ⟨(-109), 108582, (some ⟨139269, (-220989), (-373827), 406657⟩)⟩ (.node .empty ⟨(-108), 114163, (some ⟨135209, (-212789), (-380144), 410091⟩)⟩ .empty)) ⟨(-107), 119957, (some ⟨135327, (-212101), (-389752), 419398⟩)⟩ (.node (.node .empty ⟨(-106), 125973, (some ⟨131062, (-203754), (-396446), 423177⟩)⟩ .empty) ⟨(-105), 132219, (some ⟨131346, (-202559), (-406724), 432759⟩)⟩ (.node .empty ⟨(-104), 138703, (some ⟨126863, (-194088), (-413833), 436935⟩)⟩ .empty)))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-102), 152408, (some ⟨117812, (-176718), (-428722), 445655⟩)⟩ .empty) ⟨(-101), 159648, (some ⟨113059, (-168274), (-436486), 450540⟩)⟩ (.node .empty ⟨(-100), 167150, (some ⟨103939, (-152920), (-440975), 449856⟩)⟩ .empty)) ⟨(-99), 174925, (some ⟨99207, (-144302), (-449246), 455064⟩)⟩ (.node (.node .empty ⟨(-98), 182975, (some ⟨90280, (-129842), (-454382), 455383⟩)⟩ .empty) ⟨(-97), 191312, (some ⟨81482, (-115456), (-459781), 455892⟩)⟩ (.node .empty ⟨(-96), 199933, (some ⟨72865, (-102118), (-465669), 457396⟩)⟩ .empty)))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-103), 145428, (some ⟨122483, (-185171), (-421192), 441018⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-103), 145428, (some ⟨122483, (-185171), (-421192), 441018⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-94), 218068, (some ⟨56213, (-76819), (-478733), 462128⟩)⟩ .empty) ⟨(-93), 227588, (some ⟨45178, (-60659), (-483149), 461276⟩)⟩ (.node .empty ⟨(-92), 237423, (some ⟨32184, (-42325), (-485898), 458141⟩)⟩ .empty)) ⟨(-91), 247577, (some ⟨21015, (-27079), (-490591), 458004⟩)⟩ (.node (.node .empty ⟨(-90), 258070, (some ⟨13512, (-17125), (-499224), 463516⟩)⟩ .empty) ⟨(-89), 268923, (some ⟨4796, (-5940), (-507004), 467842⟩)⟩ (.node .empty ⟨(-88), 280193, (some ⟨0, 0, (-519309), 478339⟩)⟩ .empty)))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-86), 304295, (some ⟨0, 0, (-556389), 515419⟩)⟩ .empty) ⟨(-85), 317210, (some ⟨0, 0, (-576258), 535288⟩)⟩ (.node .empty ⟨(-84), 330748, (some ⟨0, 0, (-597085), 556115⟩)⟩ .empty)) ⟨(-83), 344945, (some ⟨0, 0, (-618927), 577957⟩)⟩ (.node (.node .empty ⟨(-82), 359844, (some ⟨0, 0, (-641848), 600878⟩)⟩ .empty) ⟨(-81), 375487, (some ⟨0, 0, (-665915), 624945⟩)⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-87), 291967, (some ⟨0, 0, (-537423), 496453⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-87), 291967, (some ⟨0, 0, (-537423), 496453⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-95), 208852, (some ⟨64332, (-89181), (-471895), 459392⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-95), 208852, (some ⟨64332, (-89181), (-471895), 459392⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-79), 409201, (some ⟨0, 0, (-717782), 676812⟩)⟩ .empty) ⟨(-78), 424682, (some ⟨(-445883), 181376, (-40970), 0⟩)⟩ (.node .empty ⟨(-77), 430359, (some ⟨(-449840), 179936, (-40970), 0⟩)⟩ .empty)) ⟨(-76), 436064, (some ⟨(-454562), 180322, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-75), 441797, (some ⟨(-458374), 178877, (-40970), 0⟩)⟩ .empty) ⟨(-74), 448564, none⟩ (.node .empty ⟨(-73), 453635, none⟩ .empty)))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-71), 463875, none⟩ .empty) ⟨(-70), 469040, none⟩ (.node .empty ⟨(-69), 474235, none⟩ .empty)) ⟨(-68), 479456, none⟩ (.node (.node .empty ⟨(-67), 484704, none⟩ .empty) ⟨(-66), 489976, none⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-72), 458739, none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-72), 458739, none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-64), 500586, none⟩ .empty) ⟨(-63), 505920, none⟩ (.node .empty ⟨(-62), 511272, none⟩ .empty)) ⟨(-61), 516640, none⟩ (.node (.node .empty ⟨(-60), 522020, none⟩ .empty) ⟨(-59), 524923, (some ⟨(-455985), (-49393), 36854, 1⟩)⟩ (.node .empty ⟨(-58), 527848, (some ⟨(-434674), (-108669), 44226, 12312⟩)⟩ .empty)))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-56), 530804, (some ⟨(-376796), (-266372), 48215, 63820⟩)⟩ .empty) ⟨(-55), 531610, (some ⟨(-362264), (-303289), 44020, 81108⟩)⟩ (.node .empty ⟨(-53), 532702, (some ⟨(-341922), (-347441), 34759, 104973⟩)⟩ .empty)) ⟨(-50), 533749, (some ⟨(-324842), (-385780), 23816, 129237⟩)⟩ (.node (.node .empty ⟨(-46), 534696, (some ⟨(-308742), (-415398), 11788, 150450⟩)⟩ .empty) ⟨(-42), 535438, (some ⟨(-298774), (-435955), 3032, 166233⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-57), 529657, (some ⟨(-399857), (-208417), 50846, 41237⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-57), 529657, (some ⟨(-399857), (-208417), 50846, 41237⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-65), 495270, none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-65), 495270, none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-80), 391922, (some ⟨0, 0, (-691200), 650230⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-80), 391922, (some ⟨0, 0, (-691200), 650230⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-111), 98043, (some ⟨138620, (-221791), (-355823), 389070⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-111), 98043, (some ⟨138620, (-221791), (-355823), 389070⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-34), 537030, (some ⟨(-294975), (-451947), 0, 175997⟩)⟩ .empty) ⟨(-30), 538140, (some ⟨(-294890), (-459757), 0, 179923⟩)⟩ (.node .empty ⟨(-26), 539517, (some ⟨(-294704), (-468499), 0, 184242⟩)⟩ .empty)) ⟨(-21), 541674, (some ⟨(-294094), (-480154), 0, 189713⟩)⟩ (.node (.node .empty ⟨(-17), 543815, (some ⟨(-294642), (-494390), 0, 197286⟩)⟩ .empty) ⟨(-14), 545702, (some ⟨(-293558), (-501438), 0, 200024⟩)⟩ (.node .empty ⟨(-11), 547795, (some ⟨(-286981), (-512231), (-4244), 206961⟩)⟩ .empty)))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-7), 550780, (some ⟨(-276617), (-530538), (-11710), 219681⟩)⟩ .empty) ⟨(-5), 552371, (some ⟨(-269832), (-535242), (-15518), 222780⟩)⟩ (.node .empty ⟨(-3), 554036, (some ⟨(-265550), (-545736), (-18758), 229723⟩)⟩ .empty)) ⟨(-1), 555783, (some ⟨(-257414), (-552271), (-23869), 234698⟩)⟩ (.node (.node .empty ⟨0, 556689, (some ⟨(-255484), (-557419), (-25211), 237866⟩)⟩ .empty) ⟨1, 557618, (some ⟨(-253495), (-562724), (-26592), 241131⟩)⟩ (.node .empty ⟨2, 558571, (some ⟨(-249169), (-566392), (-29370), 243968⟩)⟩ .empty)))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-9), 549255, (some ⟨(-281234), (-519881), (-8054), 212277⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-9), 549255, (some ⟨(-281234), (-519881), (-8054), 212277⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨4, 560543, (some ⟨(-242576), (-575844), (-33750), 250436⟩)⟩ .empty) ⟨5, 561566, (some ⟨(-239056), (-578652), (-35590), 252090⟩)⟩ (.node .empty ⟨6, 562611, (some ⟨(-234439), (-582713), (-38624), 255304⟩)⟩ .empty)) ⟨7, 563676, (some ⟨(-232046), (-588798), (-40304), 259108⟩)⟩ (.node (.node .empty ⟨8, 564765, (some ⟨(-228504), (-596242), (-43252), 264582⟩)⟩ .empty) ⟨9, 565877, (some ⟨(-224752), (-599424), (-45250), 266510⟩)⟩ (.node .empty ⟨10, 567010, (some ⟨(-220954), (-602671), (-47272), 268482⟩)⟩ .empty)))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨12, 569346, (some ⟨(-212062), (-610630), (-52731), 274277⟩)⟩ .empty) ⟨13, 570548, (some ⟨(-209266), (-617467), (-54703), 278597⟩)⟩ (.node .empty ⟨14, 571770, (some ⟨(-204056), (-622299), (-58257), 282565⟩)⟩ .empty)) ⟨15, 573015, (some ⟨(-199993), (-625936), (-60452), 284836⟩)⟩ (.node (.node .empty ⟨16, 574288, (some ⟨(-196987), (-633152), (-62578), 289421⟩)⟩ .empty) ⟨17, 575579, (some ⟨(-191743), (-633413), (-64906), 289520⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨11, 568169, (some ⟨(-215961), (-607235), (-50641), 272186⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨11, 568169, (some ⟨(-215961), (-607235), (-50641), 272186⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨3, 559546, (some ⟨(-244775), (-570139), (-32209), 246888⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨3, 559546, (some ⟨(-244775), (-570139), (-32209), 246888⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨19, 578231, (some ⟨(-183028), (-646095), (-70993), 298656⟩)⟩ .empty) ⟨20, 579591, (some ⟨(-178711), (-650095), (-73342), 301195⟩)⟩ (.node .empty ⟨22, 582378, (some ⟨(-168551), (-659638), (-79781), 308448⟩)⟩ .empty)) ⟨24, 585259, (some ⟨(-159563), (-668098), (-84694), 313894⟩)⟩ (.node (.node .empty ⟨26, 588237, (some ⟨(-150393), (-676801), (-89699), 319511⟩)⟩ .empty) ⟨28, 591308, (some ⟨(-139490), (-687159), (-96702), 327569⟩)⟩ (.node .empty ⟨29, 592881, (some ⟨(-134719), (-691735), (-99319), 330562⟩)⟩ .empty)))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨31, 596094, (some ⟨(-123419), (-702494), (-106633), 339043⟩)⟩ .empty) ⟨32, 597734, (some ⟨(-118477), (-707248), (-109357), 342189⟩)⟩ (.node .empty ⟨33, 599403, (some ⟨(-112773), (-707818), (-111855), 342674⟩)⟩ .empty)) ⟨34, 601092, (some ⟨(-107757), (-712655), (-114608), 345887⟩)⟩ (.node (.node .empty ⟨35, 602805, (some ⟨(-102690), (-717541), (-117388), 349134⟩)⟩ .empty) ⟨36, 604547, (some ⟨(-96939), (-718138), (-119881), 349666⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨30, 594477, (some ⟨(-129899), (-696360), (-101961), 333590⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨30, 594477, (some ⟨(-129899), (-696360), (-101961), 333590⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨38, 608099, (some ⟨(-86600), (-728122), (-125529), 356327⟩)⟩ .empty) ⟨39, 609911, (some ⟨(-79005), (-730238), (-130315), 359563⟩)⟩ (.node .empty ⟨40, 611750, (some ⟨(-73707), (-735345), (-133220), 363011⟩)⟩ .empty)) ⟨41, 613611, (some ⟨(-68354), (-740499), (-136152), 366494⟩)⟩ (.node (.node .empty ⟨42, 615488, (some ⟨(-62496), (-741134), (-138656), 367126⟩)⟩ .empty) ⟨43, 617399, (some ⟨(-56645), (-741769), (-141146), 367770⟩)⟩ (.node .empty ⟨44, 619328, (some ⟨(-49286), (-748529), (-146579), 374151⟩)⟩ .empty)))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨46, 623255, (some ⟨(-37832), (-754474), (-152122), 378482⟩)⟩ .empty) ⟨47, 625257, (some ⟨(-31926), (-755118), (-154614), 379190⟩)⟩ (.node .empty ⟨48, 627277, (some ⟨(-26027), (-755760), (-157091), 379909⟩)⟩ .empty)) ⟨49, 629320, (some ⟨(-20134), (-756399), (-159554), 380638⟩)⟩ (.node (.node .empty ⟨50, 631389, (some ⟨(-14249), (-757036), (-162002), 381376⟩)⟩ .empty) ⟨51, 633477, (some ⟨(-8369), (-757670), (-164435), 382123⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨45, 621282, (some ⟨(-43400), (-749167), (-149081), 374837⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨45, 621282, (some ⟨(-43400), (-749167), (-149081), 374837⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨37, 606312, (some ⟨(-91797), (-723106), (-122692), 352979⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨37, 606312, (some ⟨(-91797), (-723106), (-122692), 352979⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨18, 576892, (some ⟨(-187299), (-642147), (-68668), 296153⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨18, 576892, (some ⟨(-187299), (-642147), (-68668), 296153⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨53, 637717, (some ⟨3369, (-758930), (-169261), 383644⟩)⟩ .empty) ⟨54, 639869, (some ⟨9227, (-759554), (-171653), 384416⟩)⟩ (.node .empty ⟨55, 642037, (some ⟨17167, (-761693), (-176818), 388315⟩)⟩ .empty)) ⟨56, 644223, (some ⟨22994, (-757548), (-178434), 386138⟩)⟩ (.node (.node .empty ⟨57, 646428, (some ⟨28813, (-758152), (-180788), 386949⟩)⟩ .empty) ⟨58, 648649, (some ⟨34526, (-754011), (-182325), 384802⟩)⟩ (.node .empty ⟨59, 650887, (some ⟨40298, (-754599), (-184635), 385624⟩)⟩ .empty)))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨61, 655407, (some ⟨53541, (-747840), (-190379), 384606⟩)⟩ .empty) ⟨62, 657688, (some ⟨59239, (-748400), (-192637), 385459⟩)⟩ (.node .empty ⟨63, 659978, (some ⟨64391, (-739711), (-193101), 380541⟩)⟩ .empty)) ⟨64, 662279, (some ⟨70012, (-740249), (-195301), 381398⟩)⟩ (.node (.node .empty ⟨65, 664590, (some ⟨74966, (-731689), (-195666), 376590⟩)⟩ .empty) ⟨66, 666909, (some ⟨80154, (-727724), (-196892), 374659⟩)⟩ (.node .empty ⟨67, 669245, (some ⟨85274, (-723774), (-198081), 372747⟩)⟩ .empty)))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨60, 653141, (some ⟨45899, (-750487), (-186098), 383522⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨60, 653141, (some ⟨45899, (-750487), (-186098), 383522⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨69, 673899, (some ⟨94451, (-707327), (-198482), 363647⟩)⟩ .empty) ⟨70, 676234, (some ⟨98869, (-699307), (-198618), 359244⟩)⟩ (.node .empty ⟨71, 678568, (some ⟨103178, (-691420), (-198714), 354934⟩)⟩ .empty)) ⟨72, 680904, (some ⟨107381, (-683661), (-198771), 350714⟩)⟩ (.node (.node .empty ⟨73, 683227, (some ⟨111481, (-676029), (-198791), 346583⟩)⟩ .empty) ⟨74, 685548, (some ⟨114943, (-664618), (-197851), 340129⟩)⟩ (.node .empty ⟨75, 687859, (some ⟨120264, (-654671), (-199679), 336869⟩)⟩ .empty)))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨77, 692438, (some ⟨126502, (-633183), (-197623), 324798⟩)⟩ .empty) ⟨78, 694705, (some ⟨128849, (-619331), (-195665), 316856⟩)⟩ (.node .empty ⟨79, 696953, (some ⟨131067, (-605934), (-193715), 309205⟩)⟩ .empty)) ⟨80, 699188, (some ⟨133162, (-592971), (-191777), 301830⟩)⟩ (.node (.node .empty ⟨81, 701384, (some ⟨135141, (-580424), (-189851), 294719⟩)⟩ .empty) ⟨82, 703556, (some ⟨138164, (-566198), (-189629), 288679⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨76, 690155, (some ⟨123444, (-643797), (-198661), 330749⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨76, 690155, (some ⟨123444, (-643797), (-198661), 330749⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨68, 671571, (some ⟨89920, (-715482), (-198304), 368147⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨68, 671571, (some ⟨89920, (-715482), (-198304), 368147⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨84, 707803, (some ⟨139673, (-534712), (-183366), 270476⟩)⟩ .empty) ⟨85, 709874, (some ⟨139986, (-518632), (-179953), 261176⟩)⟩ (.node .empty ⟨86, 711906, (some ⟨139626, (-500755), (-175880), 250775⟩)⟩ .empty)) ⟨87, 713894, (some ⟨139211, (-483799), (-171946), 240944⟩)⟩ (.node (.node .empty ⟨88, 715837, (some ⟨138177, (-465449), (-167452), 230262⟩)⟩ .empty) ⟨89, 717732, (some ⟨137124, (-448143), (-163141), 220223⟩)⟩ (.node .empty ⟨90, 719573, (some ⟨134977, (-427821), (-157736), 208340⟩)⟩ .empty)))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨92, 723088, (some ⟨130346, (-389469), (-147187), 185984⟩)⟩ .empty) ⟨93, 724764, (some ⟨127422, (-369848), (-141535), 174536⟩)⟩ (.node .empty ⟨94, 726358, (some ⟨124171, (-350238), (-135727), 163095⟩)⟩ .empty)) ⟨95, 727916, (some ⟨120228, (-329510), (-129373), 150974⟩)⟩ (.node (.node .empty ⟨96, 729372, (some ⟨116124, (-309391), (-123059), 139224⟩)⟩ .empty) ⟨97, 730755, (some ⟨112491, (-289302), (-117879), 128736⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨91, 721366, (some ⟨132884, (-408876), (-152613), 197302⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨91, 721366, (some ⟨132884, (-408876), (-152613), 197302⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨99, 733327, (some ⟨102256, (-248763), (-104114), 104890⟩)⟩ .empty) ⟨100, 734508, (some ⟨96610, (-228597), (-96999), 93025⟩)⟩ (.node .empty ⟨101, 735572, (some ⟨93363, (-215586), (-92478), 85494⟩)⟩ .empty)) ⟨102, 736653, (some ⟨95618, (-217008), (-93503), 86709⟩)⟩ (.node (.node .empty ⟨103, 737745, (some ⟨98621, (-218712), (-95665), 89093⟩)⟩ .empty) ⟨104, 738846, (some ⟨100929, (-220165), (-96725), 90347⟩)⟩ (.node .empty ⟨105, 739959, (some ⟨103260, (-221632), (-97795), 91613⟩)⟩ .empty)))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨107, 742218, (some ⟨107993, (-224612), (-99968), 94184⟩)⟩ .empty) ⟨109, 743199, (some ⟨33391, (-66630), (-30561), 1⟩)⟩ (.node .empty ⟨111, 743859, (some ⟨33984, (-65181), (-30814), 0⟩)⟩ .empty)) ⟨113, 744493, (some ⟨34626, (-64272), (-30979), 0⟩)⟩ (.node (.node .empty ⟨115, 745105, (some ⟨35115, (-62842), (-31228), 1⟩)⟩ .empty) ⟨117, 745694, (some ⟨35547, (-61422), (-31473), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨106, 741082, (some ⟨105614, (-223114), (-98876), 92892⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨106, 741082, (some ⟨105614, (-223114), (-98876), 92892⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨98, 732085, (some ⟨107490, (-268835), (-111013), 116694⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨98, 732085, (some ⟨107490, (-268835), (-111013), 116694⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨83, 705699, (some ⟨139275, (-551566), (-186875), 280260⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨83, 705699, (some ⟨139275, (-551566), (-186875), 280260⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨52, 635587, (some ⟨(-2497), (-758302), (-166855), 382879⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨52, 635587, (some ⟨(-2497), (-758302), (-166855), 382879⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-38), 536144, (some ⟨(-294959), (-444957), 0, 172408⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-38), 536144, (some ⟨(-294959), (-444957), 0, 172408⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 10 c d
def g2lllll : Staircase := (.node (.node (.node (.node .empty ⟨(-448), (-104229), (some ⟨4833, (-11308), (-5623), (-31037)⟩)⟩ .empty) ⟨(-386), (-103044), (some ⟨5317, (-13201), (-7040), (-28851)⟩)⟩ .empty) ⟨(-358), (-102112), (some ⟨6913, (-17516), (-9630), (-24580)⟩)⟩ (.node .empty ⟨(-334), (-101167), (some ⟨9053, (-23258), (-13021), (-18953)⟩)⟩ .empty)) ⟨(-322), (-100405), (some ⟨10378, (-26694), (-15325), (-15318)⟩)⟩ (.node (.node .empty ⟨(-312), (-99407), (some ⟨11687, (-30057), (-17669), (-11674)⟩)⟩ .empty) ⟨(-304), (-98363), (some ⟨11284, (-28117), (-19753), (-10392)⟩)⟩ (.node .empty ⟨(-296), (-96988), (some ⟨12559, (-32410), (-22263), (-6163)⟩)⟩ .empty)))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-284), (-94669), (some ⟨13838, (-36338), (-26788), (-123)⟩)⟩ .empty) ⟨(-280), (-93653), (some ⟨13375, (-33152), (-28510), 0⟩)⟩ (.node .empty ⟨(-276), (-92400), (some ⟨13423, (-32096), (-30394), 1219⟩)⟩ .empty)) ⟨(-272), (-90996), (some ⟨13235, (-31880), (-32283), 3042⟩)⟩ (.node (.node .empty ⟨(-268), (-89450), (some ⟨14196, (-34706), (-34595), 6423⟩)⟩ .empty) ⟨(-264), (-87746), (some ⟨14729, (-36434), (-37007), 9495⟩)⟩ (.node .empty ⟨(-259), (-85411), (some ⟨14832, (-37221), (-40172), 12979⟩)⟩ .empty)))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-289), (-95759), (some ⟨13633, (-35690), (-24828), (-2341)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-289), (-95759), (some ⟨13633, (-35690), (-24828), (-2341)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-249), (-79668), (some ⟨16199, (-41993), (-47984), 22630⟩)⟩ .empty) ⟨(-244), (-76021), (some ⟨17365, (-45403), (-52770), 28656⟩)⟩ (.node .empty ⟨(-239), (-72226), (some ⟨17350, (-46340), (-57720), 34004⟩)⟩ .empty)) ⟨(-233), (-66950), (some ⟨17902, (-48512), (-64719), 41756⟩)⟩ (.node (.node .empty ⟨(-226), (-59648), (some ⟨18461, (-51444), (-74260), 52410⟩)⟩ .empty) ⟨(-221), (-53896), (some ⟨18633, (-52296), (-82080), 60364⟩)⟩ (.node .empty ⟨(-217), (-48932), (some ⟨17861, (-52881), (-88726), 67480⟩)⟩ .empty)))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-210), (-38669), (some ⟨15865, (-51189), (-101889), 80077⟩)⟩ .empty) ⟨(-207), (-33316), (some ⟨14168, (-49680), (-107962), 85809⟩)⟩ (.node .empty ⟨(-205), (-29469), (some ⟨12601, (-47593), (-112064), 89234⟩)⟩ .empty)) ⟨(-203), (-25433), (some ⟨10881, (-46012), (-116380), 93229⟩)⟩ (.node (.node .empty ⟨(-201), (-21071), (some ⟨10758, (-46363), (-121834), 98706⟩)⟩ .empty) ⟨(-199), (-16548), (some ⟨9162, (-43843), (-126734), 102624⟩)⟩ (.node .empty ⟨(-197), (-11799), (some ⟨6646, (-40769), (-131466), 106465⟩)⟩ .empty)))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-213), (-43259), (some ⟨16956, (-52754), (-96063), 74892⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-213), (-43259), (some ⟨16956, (-52754), (-96063), 74892⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-254), (-82771), (some ⟨15924, (-40588), (-43980), 18067⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-254), (-82771), (some ⟨15924, (-40588), (-43980), 18067⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node (.node .empty ⟨(-193), (-1530), (some ⟨1404, (-34283), (-141774), 114790⟩)⟩ .empty) ⟨(-191), 4125, (some ⟨(-3181), (-26649), (-146055), 116323⟩)⟩ .empty) ⟨(-189), 10007, (some ⟨(-6324), (-24108), (-151902), 121763⟩)⟩ (.node .empty ⟨(-187), 16216, (some ⟨(-9169), (-20193), (-158180), 126633⟩)⟩ .empty)) ⟨(-185), 22948, (some ⟨(-14492), (-12275), (-163111), 128855⟩)⟩ (.node (.node .empty ⟨(-183), 30074, (some ⟨(-20303), (-4970), (-168226), 131792⟩)⟩ .empty) ⟨(-181), 37617, (some ⟨(-26071), 2868, (-173687), 134676⟩)⟩ (.node .empty ⟨(-179), 45536, (some ⟨(-31124), 9082, (-180235), 139265⟩)⟩ .empty)))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-175), 62798, (some ⟨(-35772), 10917, (-200095), 159125⟩)⟩ .empty) ⟨(-173), 72623, (some ⟨(-38725), 12247, (-210792), 169822⟩)⟩ (.node .empty ⟨(-171), 83156, (some ⟨(-41736), 13585, (-222343), 181373⟩)⟩ .empty)) ⟨(-169), 94468, (some ⟨(-44675), 14798, (-234960), 193990⟩)⟩ (.node (.node .empty ⟨(-168), 100445, (some ⟨(-46499), 15680, (-241375), 200405⟩)⟩ .empty) ⟨(-167), 106619, (some ⟨(-48366), 16573, (-248034), 207064⟩)⟩ (.node .empty ⟨(-166), 113034, (some ⟨(-49820), 17086, (-255358), 214388⟩)⟩ .empty)))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-177), 53713, (some ⟨(-33736), 10237, (-189571), 148601⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-177), 53713, (some ⟨(-33736), 10237, (-189571), 148601⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-164), 126568, (some ⟨(-54056), 19218, (-269762), 228792⟩)⟩ .empty) ⟨(-163), 133735, (some ⟨(-55619), 19734, (-277987), 237017⟩)⟩ (.node .empty ⟨(-162), 141170, (some ⟨(-57862), 20858, (-285928), 244958⟩)⟩ .empty)) ⟨(-161), 148838, (some ⟨(-60706), 22525, (-293640), 252670⟩)⟩ (.node (.node .empty ⟨(-160), 156755, (some ⟨(-62557), 23196, (-302724), 261754⟩)⟩ .empty) ⟨(-159), 164925, (some ⟨(-65357), 24773, (-311250), 270280⟩)⟩ (.node .empty ⟨(-158), 173335, (some ⟨(-67268), 25410, (-321134), 280164⟩)⟩ .empty)))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-156), 182666, (some ⟨(-256286), 101632, (-40970), 0⟩)⟩ .empty) ⟨(-155), 186385, (some ⟨(-258829), 100850, (-40970), 0⟩)⟩ (.node .empty ⟨(-154), 190075, (some ⟨(-261885), 101224, (-40970), 0⟩)⟩ .empty)) ⟨(-153), 193830, (some ⟨(-264231), 100243, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-152), 197563, (some ⟨(-266936), 100049, (-40970), 0⟩)⟩ .empty) ⟨(-151), 201639, (some ⟨(-273808), 102293, (-34096), (-6874)⟩)⟩ (.node .empty ⟨(-150), 205366, (some ⟨(-278157), 104198, (-32770), (-8200)⟩)⟩ .empty)))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-157), 179001, (some ⟨(-253185), 101234, (-40970), 0⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-157), 179001, (some ⟨(-253185), 101234, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-165), 119698, (some ⟨(-51481), 17755, (-262815), 221845⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-165), 119698, (some ⟨(-51481), 17755, (-262815), 221845⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-195), (-6804), (some ⟨4202, (-37776), (-136558), 110644⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-195), (-6804), (some ⟨4202, (-37776), (-136558), 110644⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node (.node .empty ⟨(-148), 212773, (some ⟨(-286146), 107083, (-30676), (-10294)⟩)⟩ .empty) ⟨(-147), 216462, (some ⟨(-290279), 108652, (-29506), (-11464)⟩)⟩ .empty) ⟨(-146), 219591, (some ⟨(-302353), 113233, (-13099), (-27871)⟩)⟩ (.node .empty ⟨(-145), 222557, (some ⟨(-310525), 115422, (-2451), (-38519)⟩)⟩ .empty)) ⟨(-144), 225890, (some ⟨(-313324), 115861, (-2215), (-38755)⟩)⟩ (.node (.node .empty ⟨(-143), 229366, (some ⟨(-318359), 118877, (-185), (-40785)⟩)⟩ .empty) ⟨(-142), 232700, (some ⟨(-320875), 118921, (-159), (-40811)⟩)⟩ (.node .empty ⟨(-141), 236062, (some ⟨(-323552), 119148, 0, (-40970)⟩)⟩ .empty)))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-139), 242855, (some ⟨(-328517), 119148, 0, (-40970)⟩)⟩ .empty) ⟨(-138), 246290, (some ⟨(-330999), 119148, 0, (-40970)⟩)⟩ (.node .empty ⟨(-137), 249750, (some ⟨(-333481), 119148, 0, (-40970)⟩)⟩ .empty)) ⟨(-136), 253234, (some ⟨(-335883), 119027, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-135), 256746, (some ⟨(-338363), 119027, 0, (-40970)⟩)⟩ .empty) ⟨(-134), 260281, (some ⟨(-340792), 118955, 0, (-40970)⟩)⟩ (.node .empty ⟨(-133), 263843, (some ⟨(-343244), 118918, 0, (-40970)⟩)⟩ .empty)))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-140), 239445, (some ⟨(-326034), 119148, 0, (-40970)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-140), 239445, (some ⟨(-326034), 119148, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-131), 271040, (some ⟨(-348149), 118855, 0, (-40970)⟩)⟩ .empty) ⟨(-130), 274654, (some ⟨(-350350), 118508, 0, (-40970)⟩)⟩ (.node .empty ⟨(-129), 278316, (some ⟨(-352819), 118508, 0, (-40970)⟩)⟩ .empty)) ⟨(-128), 281980, (some ⟨(-355007), 118166, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-127), 285690, (some ⟨(-357468), 118166, 0, (-40970)⟩)⟩ .empty) ⟨(-126), 289262, (some ⟨(-358115), 116045, 0, (-40970)⟩)⟩ (.node .empty ⟨(-125), 293041, (some ⟨(-359547), 114945, 0, (-40970)⟩)⟩ .empty)))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-123), 301237, (some ⟨(-341665), 40991, 0, (-12596)⟩)⟩ .empty) ⟨(-122), 304383, (some ⟨(-332708), 7181, 0, 0⟩)⟩ (.node .empty ⟨(-121), 307294, (some ⟨(-331674), 4221, 0, 0⟩)⟩ .empty)) ⟨(-120), 310175, (some ⟨(-331414), 2164, 0, 0⟩)⟩ (.node (.node .empty ⟨(-119), 312004, (some ⟨(-320255), (-51096), 20247, 0⟩)⟩ .empty) ⟨(-118), 314057, (some ⟨(-314077), (-83912), 32968, 0⟩)⟩ (.node .empty ⟨(-117), 315729, (some ⟨(-313205), (-84955), 32563, 0⟩)⟩ .empty)))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-124), 296852, (some ⟨(-359083), 107799, 0, (-38644)⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-124), 296852, (some ⟨(-359083), 107799, 0, (-38644)⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-132), 267427, (some ⟨(-345673), 118855, 0, (-40970)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-132), 267427, (some ⟨(-345673), 118855, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-114), 320126, (some ⟨(-283469), (-160296), 26815, 31122⟩)⟩ .empty) ⟨(-111), 322550, (some ⟨(-254702), (-229948), 18083, 63741⟩)⟩ (.node .empty ⟨(-106), 325193, (some ⟨(-234604), (-275988), 6617, 90926⟩)⟩ .empty)) ⟨(-101), 327382, (some ⟨(-228347), (-297326), 0, 106398⟩)⟩ (.node (.node .empty ⟨(-95), 329931, (some ⟨(-233112), (-303627), 0, 111652⟩)⟩ .empty) ⟨(-88), 335674, (some ⟨(-238006), (-309294), 0, 116225⟩)⟩ (.node .empty ⟨(-83), 339944, (some ⟨(-233564), (-320382), (-5189), 125139⟩)⟩ .empty)))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-74), 348648, (some ⟨(-220967), (-336950), (-17538), 140042⟩)⟩ .empty) ⟨(-70), 353070, (some ⟨(-215541), (-343614), (-23076), 146321⟩)⟩ (.node .empty ⟨(-66), 357851, (some ⟨(-209388), (-350554), (-29274), 153097⟩)⟩ .empty)) ⟨(-63), 361698, (some ⟨(-206733), (-358700), (-33217), 159946⟩)⟩ (.node (.node .empty ⟨(-60), 365685, (some ⟨(-201748), (-364248), (-38157), 165246⟩)⟩ .empty) ⟨(-57), 369734, (some ⟨(-196581), (-370068), (-43252), 170749⟩)⟩ (.node .empty ⟨(-55), 372587, (some ⟨(-191631), (-373735), (-47780), 174873⟩)⟩ .empty)))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-78), 344549, (some ⟨(-225964), (-331097), (-12549), 134594⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-78), 344549, (some ⟨(-225964), (-331097), (-12549), 134594⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-51), 378902, (some ⟨(-186657), (-382649), (-53114), 181961⟩)⟩ .empty) ⟨(-49), 382428, (some ⟨(-182980), (-390805), (-57652), 189105⟩)⟩ (.node .empty ⟨(-47), 385882, (some ⟨(-179231), (-393617), (-60834), 191701⟩)⟩ .empty)) ⟨(-45), 389631, (some ⟨(-175820), (-396217), (-63597), 193850⟩)⟩ (.node (.node .empty ⟨(-43), 393559, (some ⟨(-169984), (-401992), (-69292), 199997⟩)⟩ .empty) ⟨(-41), 397503, (some ⟨(-166172), (-405033), (-72407), 202603⟩)⟩ (.node .empty ⟨(-39), 401462, (some ⟨(-162284), (-408759), (-75719), 205768⟩)⟩ .empty)))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-37), 405717, (some ⟨(-158407), (-411933), (-78832), 208419⟩)⟩ .empty) ⟨(-36), 407961, (some ⟨(-154991), (-418703), (-83116), 214957⟩)⟩ (.node .empty ⟨(-35), 410123, (some ⟨(-152319), (-418367), (-84882), 215210⟩)⟩ .empty)) ⟨(-34), 412323, (some ⟨(-150864), (-422350), (-86519), 218071⟩)⟩ (.node (.node .empty ⟨(-33), 414540, (some ⟨(-148299), (-421935), (-88147), 218185⟩)⟩ .empty) ⟨(-32), 416696, (some ⟨(-146811), (-426298), (-89866), 221313⟩)⟩ (.node .empty ⟨(-31), 418979, (some ⟨(-144242), (-425909), (-91493), 221449⟩)⟩ .empty)))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-38), 403613, (some ⟨(-160973), (-412369), (-77196), 208333⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-38), 403613, (some ⟨(-160973), (-412369), (-77196), 208333⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-53), 375518, (some ⟨(-189996), (-379655), (-50147), 179292⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-53), 375518, (some ⟨(-189996), (-379655), (-50147), 179292⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-116), 317392, (some ⟨(-310126), (-86795), 31518, 0⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-116), 317392, (some ⟨(-310126), (-86795), 31518, 0⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-149), 209074, (some ⟨(-282350), 105898, (-31580), (-9390)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-149), 209074, (some ⟨(-282350), 105898, (-31580), (-9390)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node (.node .empty ⟨(-29), 423722, (some ⟨(-140295), (-429690), (-94612), 224405⟩)⟩ .empty) ⟨(-28), 426124, (some ⟨(-137808), (-429269), (-96130), 224465⟩)⟩ .empty) ⟨(-27), 428587, (some ⟨(-136294), (-433955), (-97830), 227700⟩)⟩ (.node .empty ⟨(-26), 431028, (some ⟨(-131262), (-435762), (-102538), 231522⟩)⟩ .empty)) ⟨(-25), 433506, (some ⟨(-128806), (-435333), (-104008), 231565⟩)⟩ (.node (.node .empty ⟨(-24), 435994, (some ⟨(-126363), (-434942), (-105451), 231615⟩)⟩ .empty) ⟨(-23), 438510, (some ⟨(-124033), (-434475), (-106750), 231525⟩)⟩ (.node .empty ⟨(-22), 441049, (some ⟨(-122242), (-439150), (-108584), 234776⟩)⟩ .empty)))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-20), 446203, (some ⟨(-117644), (-438213), (-111058), 234517⟩)⟩ .empty) ⟨(-19), 448819, (some ⟨(-115887), (-443212), (-112825), 237854⟩)⟩ (.node .empty ⟨(-18), 451454, (some ⟨(-113609), (-442748), (-114004), 237690⟩)⟩ .empty)) ⟨(-17), 454114, (some ⟨(-111108), (-442480), (-115472), 237880⟩)⟩ (.node (.node .empty ⟨(-16), 456800, (some ⟨(-109293), (-441684), (-116047), 237074⟩)⟩ .empty) ⟨(-15), 459500, (some ⟨(-107162), (-441160), (-117017), 236745⟩)⟩ (.node .empty ⟨(-14), 462221, (some ⟨(-104902), (-440754), (-118147), 236623⟩)⟩ .empty)))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-21), 443613, (some ⟨(-119967), (-438652), (-109791), 234599⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-21), 443613, (some ⟨(-119967), (-438652), (-109791), 234599⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-12), 467720, (some ⟨(-97554), (-442150), (-124109), 240636⟩)⟩ .empty) ⟨(-11), 470486, (some ⟨(-95394), (-441707), (-125084), 240401⟩)⟩ (.node .empty ⟨(-10), 473253, (some ⟨(-93585), (-441031), (-125571), 239643⟩)⟩ .empty)) ⟨(-9), 476076, (some ⟨(-91409), (-434991), (-125586), 235802⟩)⟩ (.node (.node .empty ⟨(-8), 478872, (some ⟨(-89538), (-434419), (-126153), 235206⟩)⟩ .empty) ⟨(-7), 481693, (some ⟨(-87772), (-433788), (-126561), 234454⟩)⟩ (.node .empty ⟨(-6), 484538, (some ⟨(-85937), (-433224), (-127041), 233803⟩)⟩ .empty)))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-4), 490236, (some ⟨(-82423), (-432031), (-127723), 232256⟩)⟩ .empty) ⟨(-3), 493095, (some ⟨(-80668), (-426334), (-127315), 228425⟩)⟩ (.node .empty ⟨(-2), 495962, (some ⟨(-79404), (-425456), (-126955), 226947⟩)⟩ .empty)) ⟨(-1), 498809, (some ⟨(-77740), (-424872), (-127098), 226050⟩)⟩ (.node (.node .empty ⟨0, 501575, (some ⟨(-76433), (-418753), (-126073), 221587⟩)⟩ .empty) ⟨1, 504438, (some ⟨(-75098), (-417998), (-125735), 220218⟩)⟩ (.node .empty ⟨2, 507243, (some ⟨(-73894), (-412345), (-124633), 215972⟩)⟩ .empty)))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-5), 487391, (some ⟨(-84155), (-432637), (-127428), 233069⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-5), 487391, (some ⟨(-84155), (-432637), (-127428), 233069⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-13), 464963, (some ⟨(-102842), (-440210), (-119013), 236222⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-13), 464963, (some ⟨(-102842), (-440210), (-119013), 236222⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨6, 518542, (some ⟨(-66112), (-396563), (-124875), 206514⟩)⟩ .empty) ⟨8, 524051, (some ⟨(-64251), (-390705), (-122433), 200539⟩)⟩ (.node .empty ⟨10, 529500, (some ⟨(-63307), (-379806), (-118310), 191030⟩)⟩ .empty)) ⟨11, 532221, (some ⟨(-63174), (-369767), (-115523), 183804⟩)⟩ (.node (.node .empty ⟨12, 534864, (some ⟨(-63222), (-364446), (-112767), 178575⟩)⟩ .empty) ⟨13, 537485, (some ⟨(-62233), (-359653), (-111460), 174903⟩)⟩ (.node .empty ⟨14, 540073, (some ⟨(-63034), (-352211), (-107563), 167862⟩)⟩ .empty)))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨16, 545072, (some ⟨(-61782), (-345000), (-103914), 160637⟩)⟩ .empty) ⟨17, 547514, (some ⟨(-61994), (-339347), (-100833), 155118⟩)⟩ (.node .empty ⟨18, 549909, (some ⟨(-62076), (-331354), (-97899), 148884⟩)⟩ .empty)) ⟨19, 552249, (some ⟨(-63494), (-322459), (-93082), 140632⟩)⟩ (.node (.node .empty ⟨20, 554545, (some ⟨(-62600), (-311963), (-91617), 134950⟩)⟩ .empty) ⟨21, 556833, (some ⟨(-61209), (-305423), (-90982), 131546⟩)⟩ (.node .empty ⟨22, 559108, (some ⟨(-60822), (-294806), (-89092), 125587⟩)⟩ .empty)))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨15, 542588, (some ⟨(-62526), (-349220), (-105607), 164359⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨15, 542588, (some ⟨(-62526), (-349220), (-105607), 164359⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨24, 563617, (some ⟨(-59911), (-276201), (-85919), 115402⟩)⟩ .empty) ⟨25, 565851, (some ⟨(-57934), (-274259), (-86439), 114867⟩)⟩ (.node .empty ⟨26, 568046, (some ⟨(-67482), (-264342), (-70326), 96088⟩)⟩ .empty)) ⟨27, 569917, (some ⟨(-73951), (-250926), (-58611), 80281⟩)⟩ (.node (.node .empty ⟨28, 571613, (some ⟨(-73457), (-242825), (-56817), 75596⟩)⟩ .empty) ⟨29, 573252, (some ⟨(-73814), (-231952), (-54103), 69224⟩)⟩ (.node .empty ⟨30, 574878, (some ⟨(-72713), (-224143), (-53496), 65890⟩)⟩ .empty)))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨32, 577942, (some ⟨(-75318), (-199311), (-46433), 51090⟩)⟩ .empty) ⟨33, 579414, (some ⟨(-76776), (-187404), (-42930), 44019⟩)⟩ (.node .empty ⟨35, 582663, (some ⟨(-80402), (-163308), (-35525), 29704⟩)⟩ .empty)) ⟨37, 585578, (some ⟨(-83759), (-142396), (-28914), 17381⟩)⟩ (.node (.node .empty ⟨39, 588277, (some ⟨(-85424), (-127952), (-24388), 9004⟩)⟩ .empty) ⟨41, 590308, (some ⟨(-87987), (-119626), (-17490), 0⟩)⟩ (.node .empty ⟨43, 592544, (some ⟨(-84827), (-122805), (-16961), 0⟩)⟩ .empty)))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨31, 576432, (some ⟨(-73911), (-211759), (-50013), 58495⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨31, 576432, (some ⟨(-73911), (-211759), (-50013), 58495⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨23, 561369, (some ⟨(-60279), (-285452), (-87558), 120488⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨23, 561369, (some ⟨(-60279), (-285452), (-87558), 120488⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨4, 512924, (some ⟨(-71597), (-405841), (-122808), 210067⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨4, 512924, (some ⟨(-71597), (-405841), (-122808), 210067⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node (.node .empty ⟨47, 596863, (some ⟨(-78642), (-120154), (-18151), 0⟩)⟩ .empty) ⟨49, 599045, (some ⟨(-75680), (-118715), (-18749), 0⟩)⟩ .empty) ⟨51, 601168, (some ⟨(-72789), (-117381), (-19306), 0⟩)⟩ (.node .empty ⟨53, 603262, (some ⟨(-69974), (-116054), (-19847), 0⟩)⟩ .empty)) ⟨55, 605339, (some ⟨(-67258), (-114592), (-20405), 0⟩)⟩ (.node (.node .empty ⟨57, 607004, (some ⟨(-64696), (-113652), (-20680), 0⟩)⟩ .empty) ⟨59, 609006, (some ⟨(-62427), (-112125), (-20982), 1⟩)⟩ (.node .empty ⟨61, 610950, (some ⟨(-60239), (-110613), (-21280), 1⟩)⟩ .empty)))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨65, 614551, (some ⟨(-66608), (-91623), (-12418), (-11893)⟩)⟩ .empty) ⟨67, 616218, (some ⟨(-65567), (-89345), (-11818), (-12895)⟩)⟩ (.node .empty ⟨69, 617834, (some ⟨(-64414), (-87389), (-11377), (-13686)⟩)⟩ .empty)) ⟨71, 619400, (some ⟨(-63157), (-85716), (-11074), (-14294)⟩)⟩ (.node (.node .empty ⟨73, 620921, (some ⟨(-61808), (-84289), (-10893), (-14741)⟩)⟩ .empty) ⟨75, 622403, (some ⟨(-60493), (-82927), (-10720), (-15168)⟩)⟩ (.node .empty ⟨77, 623842, (some ⟨(-59086), (-81781), (-10659), (-15449)⟩)⟩ .empty)))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨63, 612824, (some ⟨(-67528), (-94261), (-13198), (-10655)⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨63, 612824, (some ⟨(-67528), (-94261), (-13198), (-10655)⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨81, 626613, (some ⟨(-56235), (-79783), (-10662), (-15839)⟩)⟩ .empty) ⟨83, 627949, (some ⟨(-54792), (-78916), (-10722), (-15953)⟩)⟩ (.node .empty ⟨85, 629253, (some ⟨(-53376), (-78085), (-10786), (-16057)⟩)⟩ .empty)) ⟨87, 630523, (some ⟨(-51861), (-77423), (-10961), (-16024)⟩)⟩ (.node (.node .empty ⟨90, 632249, (some ⟨(-65871), (-99186), (-4808), 0⟩)⟩ .empty) ⟨93, 633508, (some ⟨(-64470), (-98898), (-4907), 0⟩)⟩ (.node .empty ⟨96, 634676, (some ⟨(-60267), (-98049), (-6698), 0⟩)⟩ .empty)))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨103, 637543, (some ⟨(-64235), (-116383), (-5522), 12287⟩)⟩ .empty) ⟨107, 639053, (some ⟨(-63964), (-125844), (-6466), 18713⟩)⟩ (.node .empty ⟨111, 640385, (some ⟨(-62648), (-134969), (-8008), 24883⟩)⟩ .empty)) ⟨115, 641539, (some ⟨(-59776), (-141979), (-10152), 29709⟩)⟩ (.node (.node .empty ⟨119, 642934, (some ⟨(-55804), (-146377), (-12443), 32708⟩)⟩ .empty) ⟨123, 644356, (some ⟨(-50266), (-149056), (-15607), 35105⟩)⟩ (.node .empty ⟨127, 646059, (some ⟨(-44177), (-148845), (-18329), 35324⟩)⟩ .empty)))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨99, 635737, (some ⟨(-58063), (-97886), (-7187), 0⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨99, 635737, (some ⟨(-58063), (-97886), (-7187), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨79, 625243, (some ⟨(-57583), (-80835), (-10711), (-15586)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨79, 625243, (some ⟨(-57583), (-80835), (-10711), (-15586)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨134, 649174, (some ⟨(-34865), (-155017), (-23160), 39854⟩)⟩ .empty) ⟨137, 650654, (some ⟨(-30558), (-158299), (-25603), 42440⟩)⟩ (.node .empty ⟨140, 652136, (some ⟨(-25966), (-159388), (-27872), 43695⟩)⟩ .empty)) ⟨143, 653631, (some ⟨(-21652), (-158539), (-29454), 43421⟩)⟩ (.node (.node .empty ⟨146, 655231, (some ⟨(-17501), (-160971), (-31438), 45232⟩)⟩ .empty) ⟨149, 656800, (some ⟨(-12903), (-159697), (-33332), 45141⟩)⟩ (.node .empty ⟨152, 658436, (some ⟨(-8757), (-160406), (-35022), 45925⟩)⟩ .empty)))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨158, 661829, (some ⟨(-588), (-154697), (-37447), 43538⟩)⟩ .empty) ⟨160, 662962, (some ⟨1835, (-152503), (-37944), 42441⟩)⟩ (.node .empty ⟨162, 664236, (some ⟨3887, (-147200), (-37733), 39423⟩)⟩ .empty)) ⟨164, 665366, (some ⟨6217, (-146004), (-38337), 38965⟩)⟩ (.node (.node .empty ⟨166, 666481, (some ⟨8500, (-144820), (-38916), 38520⟩)⟩ .empty) ⟨168, 667560, (some ⟨9705, (-135690), (-37621), 33165⟩)⟩ (.node .empty ⟨170, 668679, (some ⟨11547, (-132777), (-37687), 31660⟩)⟩ .empty)))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨155, 660112, (some ⟨(-4335), (-158890), (-36778), 45766⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨155, 660112, (some ⟨(-4335), (-158890), (-36778), 45766⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨175, 671029, (some ⟨13566, (-110331), (-34242), 18939⟩)⟩ .empty) ⟨178, 672374, (some ⟨15215, (-104055), (-33469), 15504⟩)⟩ (.node .empty ⟨181, 673777, (some ⟨17515, (-102490), (-33844), 14975⟩)⟩ .empty)) ⟨184, 675187, (some ⟨19741, (-100977), (-34197), 14475⟩)⟩ (.node (.node .empty ⟨187, 676553, (some ⟨21899, (-99513), (-34528), 14003⟩)⟩ .empty) ⟨190, 677869, (some ⟨19474, (-75997), (-28942), 233⟩)⟩ (.node .empty ⟨193, 679095, (some ⟨21498, (-76463), (-29597), 923⟩)⟩ .empty)))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨199, 681549, (some ⟨25583, (-77471), (-30939), 2348⟩)⟩ .empty) ⟨202, 682778, (some ⟨27899, (-78118), (-32006), 3475⟩)⟩ (.node .empty ⟨205, 684010, (some ⟨29986, (-78690), (-32718), 4239⟩)⟩ .empty)) ⟨209, 685658, (some ⟨33060, (-79601), (-34091), 5700⟩)⟩ (.node (.node .empty ⟨213, 687331, (some ⟨35919, (-80460), (-35101), 6793⟩)⟩ .empty) ⟨219, 689591, (some ⟨32501, (-65340), (-30757), 0⟩)⟩ (.node .empty ⟨228, 692659, (some ⟨13838, (-26134), (-13411), (-23491)⟩)⟩ .empty)))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨196, 680321, (some ⟨23534, (-76954), (-30262), 1628⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨196, 680321, (some ⟨23534, (-76954), (-30262), 1628⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨172, 669682, (some ⟨13413, (-128472), (-37819), 29713⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨172, 669682, (some ⟨13413, (-128472), (-37819), 29713⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨131, 647787, (some ⟨(-39061), (-154217), (-21340), 39186⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨131, 647787, (some ⟨(-39061), (-154217), (-21340), 39186⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨45, 594648, (some ⟨(-81694), (-121477), (-17565), 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨45, 594648, (some ⟨(-81694), (-121477), (-17565), 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-30), 421320, (some ⟨(-141847), (-425385), (-92909), 221364⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-30), 421320, (some ⟨(-141847), (-425385), (-92909), 221364⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 10 c d
def g3llll : Staircase := (.node (.node (.node (.node .empty ⟨(-512), (-155278), (some ⟨4859, (-11427), (-5606), (-31006)⟩)⟩ .empty) ⟨(-433), (-154449), (some ⟨3582, (-9087), (-6031), (-31431)⟩)⟩ .empty) ⟨(-398), (-152987), (some ⟨5095, (-14269), (-9349), (-26034)⟩)⟩ (.node .empty ⟨(-379), (-151261), (some ⟨6436, (-18778), (-12280), (-21297)⟩)⟩ .empty)) ⟨(-364), (-148969), (some ⟨6592, (-19496), (-15344), (-17961)⟩)⟩ (.node (.node .empty ⟨(-352), (-147046), (some ⟨7327, (-23020), (-18581), (-13271)⟩)⟩ .empty) ⟨(-343), (-145119), (some ⟨7159, (-23546), (-21427), (-10167)⟩)⟩ (.node .empty ⟨(-333), (-141708), (some ⟨5670, (-21355), (-24908), (-7438)⟩)⟩ .empty)))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node (.node .empty ⟨(-310), (-129816), (some ⟨661, (-14595), (-35930), 1017⟩)⟩ .empty) ⟨(-297), (-117225), (some ⟨(-3169), (-12226), (-45079), 9634⟩)⟩ .empty) ⟨(-284), (-102028), (some ⟨(-9591), (-6191), (-56779), 19518⟩)⟩ (.node .empty ⟨(-272), (-84497), (some ⟨(-19282), 3164, (-70306), 30408⟩)⟩ .empty)) ⟨(-262), (-66020), (some ⟨(-28185), 8950, (-86349), 45379⟩)⟩ (.node (.node .empty ⟨(-254), (-48112), (some ⟨(-35068), 11350, (-104533), 63563⟩)⟩ .empty) ⟨(-248), (-30968), (some ⟨(-42650), 14800, (-120421), 79451⟩)⟩ (.node .empty ⟨(-244), (-17787), (some ⟨(-47984), 17030, (-133182), 92212⟩)⟩ .empty)))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-322), (-136691), (some ⟨5207, (-23639), (-30093), (-1204)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-322), (-136691), (some ⟨5207, (-23639), (-30093), (-1204)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-239), 1206, (some ⟨(-56082), 20782, (-151186), 110216⟩)⟩ .empty) ⟨(-237), 10012, (some ⟨(-59848), 22661, (-159073), 118103⟩)⟩ .empty) ⟨(-235), 13599, (some ⟨(-140878), 54562, (-40970), 0⟩)⟩ (.node .empty ⟨(-233), 18550, (some ⟨(-145087), 55321, (-40970), 0⟩)⟩ .empty)) ⟨(-231), 23543, (some ⟨(-148757), 55134, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-229), 28270, (some ⟨(-158424), 58632, (-31006), (-9964)⟩)⟩ .empty) ⟨(-227), 32895, (some ⟨(-164143), 61013, (-28929), (-12041)⟩)⟩ (.node .empty ⟨(-225), 37577, (some ⟨(-170225), 62843, (-25250), (-15720)⟩)⟩ .empty)))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-221), 46748, (some ⟨(-181693), 67413, (-20611), (-20359)⟩)⟩ .empty) ⟨(-219), 51195, (some ⟨(-193476), 71556, (-5970), (-35000)⟩)⟩ .empty) ⟨(-217), 55439, (some ⟨(-198041), 72641, (-4083), (-36887)⟩)⟩ (.node .empty ⟨(-215), 59761, (some ⟨(-201764), 73393, (-3820), (-37150)⟩)⟩ .empty)) ⟨(-213), 64180, (some ⟨(-207117), 76013, (-2360), (-38610)⟩)⟩ (.node (.node .empty ⟨(-211), 68636, (some ⟨(-210333), 76031, (-2465), (-38505)⟩)⟩ .empty) ⟨(-209), 73161, (some ⟨(-215037), 77712, (-1440), (-39530)⟩)⟩ (.node .empty ⟨(-207), 77747, (some ⟨(-219699), 79262, (-407), (-40563)⟩)⟩ .empty)))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-223), 42126, (some ⟨(-176621), 65598, (-21941), (-19029)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-223), 42126, (some ⟨(-176621), 65598, (-21941), (-19029)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-241), (-6817), (some ⟨(-52513), 19004, (-143810), 102840⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-241), (-6817), (some ⟨(-52513), 19004, (-143810), 102840⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-203), 87083, (some ⟨(-226863), 79835, 0, (-40970)⟩)⟩ .empty) ⟨(-201), 91845, (some ⟨(-230190), 79835, 0, (-40970)⟩)⟩ .empty) ⟨(-199), 96675, (some ⟨(-233516), 79835, 0, (-40970)⟩)⟩ (.node .empty ⟨(-197), 101575, (some ⟨(-236843), 79835, 0, (-40970)⟩)⟩ .empty)) ⟨(-195), 106543, (some ⟨(-240169), 79835, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-193), 111582, (some ⟨(-243496), 79835, 0, (-40970)⟩)⟩ .empty) ⟨(-191), 116689, (some ⟨(-246822), 79835, 0, (-40970)⟩)⟩ (.node .empty ⟨(-190), 119268, (some ⟨(-248485), 79835, 0, (-40970)⟩)⟩ .empty)))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-188), 124480, (some ⟨(-251812), 79835, 0, (-40970)⟩)⟩ .empty) ⟨(-187), 127112, (some ⟨(-253475), 79835, 0, (-40970)⟩)⟩ .empty) ⟨(-186), 129823, (some ⟨(-252296), 71492, 0, (-37948)⟩)⟩ (.node .empty ⟨(-185), 132354, (some ⟨(-241322), 28189, 0, (-20931)⟩)⟩ .empty)) ⟨(-184), 134579, (some ⟨(-236004), 6796, 0, (-12828)⟩)⟩ (.node (.node .empty ⟨(-183), 136665, (some ⟨(-236593), 1875, 0, (-10447)⟩)⟩ .empty) ⟨(-182), 138700, (some ⟨(-231062), (-20690), 0, (-1732)⟩)⟩ (.node .empty ⟨(-181), 140513, (some ⟨(-229854), (-26258), 0, 0⟩)⟩ .empty)))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-189), 121865, (some ⟨(-250148), 79835, 0, (-40970)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-189), 121865, (some ⟨(-250148), 79835, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-177), 147060, (some ⟨(-219320), (-71688), 15557, 0⟩)⟩ .empty) ⟨(-174), 150717, (some ⟨(-219111), (-74263), 15699, 0⟩)⟩ .empty) ⟨(-170), 155318, (some ⟨(-190120), (-143287), 6213, 32365⟩)⟩ (.node .empty ⟨(-164), 160024, (some ⟨(-181241), (-177691), 0, 52692⟩)⟩ .empty)) ⟨(-156), 165423, (some ⟨(-189770), (-186363), 0, 60660⟩)⟩ (.node (.node .empty ⟨(-147), 174461, (some ⟨(-180281), (-201986), (-10038), 73975⟩)⟩ .empty) ⟨(-137), 185006, (some ⟨(-175146), (-214390), (-20193), 87492⟩)⟩ (.node .empty ⟨(-127), 197052, (some ⟨(-171550), (-219558), (-29670), 96415⟩)⟩ .empty)))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-108), 228517, (some ⟨(-159325), (-232835), (-52740), 117138⟩)⟩ .empty) ⟨(-99), 248030, (some ⟨(-154837), (-238511), (-61819), 124615⟩)⟩ (.node .empty ⟨(-91), 266646, (some ⟨(-150419), (-240518), (-68860), 128283⟩)⟩ .empty)) ⟨(-84), 284440, (some ⟨(-146551), (-241546), (-73936), 130033⟩)⟩ (.node (.node .empty ⟨(-78), 300349, (some ⟨(-145670), (-235803), (-73307), 123831⟩)⟩ .empty) ⟨(-73), 313246, (some ⟨(-143324), (-235848), (-74753), 122850⟩)⟩ (.node .empty ⟨(-68), 325286, (some ⟨(-144075), (-226466), (-69971), 111881⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-117), 211727, (some ⟨(-164587), (-225122), (-42062), 106801⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-117), 211727, (some ⟨(-164587), (-225122), (-42062), 106801⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-179), 144059, (some ⟨(-221032), (-55002), 8834, 0⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-179), 144059, (some ⟨(-221032), (-55002), 8834, 0⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-205), 82392, (some ⟨(-223537), 79835, 0, (-40970)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-205), 82392, (some ⟨(-223537), 79835, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node (.node .empty ⟨(-59), 347801, (some ⟨(-142328), (-210197), (-63241), 94567⟩)⟩ .empty) ⟨(-55), 357411, (some ⟨(-143779), (-202195), (-56614), 83567⟩)⟩ .empty) ⟨(-51), 365911, (some ⟨(-145719), (-187952), (-47537), 67840⟩)⟩ (.node .empty ⟨(-47), 374922, (some ⟨(-146348), (-172572), (-40107), 53507⟩)⟩ .empty)) ⟨(-43), 383135, (some ⟨(-145965), (-157892), (-34171), 41218⟩)⟩ (.node (.node .empty ⟨(-39), 390436, (some ⟨(-147102), (-142679), (-26127), 27162⟩)⟩ .empty) ⟨(-35), 397915, (some ⟨(-146864), (-121352), (-20860), 14077⟩)⟩ (.node .empty ⟨(-32), 403043, (some ⟨(-145077), (-114526), (-19254), 9748⟩)⟩ .empty)))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-26), 413321, (some ⟨(-142639), (-97318), (-15599), 0⟩)⟩ .empty) ⟨(-23), 418336, (some ⟨(-139332), (-95920), (-16505), 0⟩)⟩ .empty) ⟨(-20), 423163, (some ⟨(-136174), (-95534), (-17080), 0⟩)⟩ (.node .empty ⟨(-18), 426313, (some ⟨(-134080), (-95108), (-17499), 0⟩)⟩ .empty)) ⟨(-16), 429532, (some ⟨(-132010), (-94490), (-17961), 0⟩)⟩ (.node (.node .empty ⟨(-14), 432712, (some ⟨(-129694), (-98007), (-17276), 0⟩)⟩ .empty) ⟨(-12), 435814, (some ⟨(-127508), (-97510), (-17705), 0⟩)⟩ (.node .empty ⟨(-10), 438877, (some ⟨(-125287), (-97520), (-17987), 0⟩)⟩ .empty)))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-29), 408195, (some ⟨(-145797), (-98152), (-15135), 292⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-29), 408195, (some ⟨(-145797), (-98152), (-15135), 292⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-6), 444855, (some ⟨(-123665), (-91885), (-15754), (-4131)⟩)⟩ .empty) ⟨(-4), 447625, (some ⟨(-137502), (-60139), (-1115), (-26257)⟩)⟩ .empty) ⟨(-2), 450370, (some ⟨(-137107), (-57562), 0, (-28096)⟩)⟩ (.node .empty ⟨0, 453022, (some ⟨(-135501), (-57369), 0, (-28296)⟩)⟩ .empty)) ⟨2, 455651, (some ⟨(-133938), (-57066), 0, (-28516)⟩)⟩ (.node (.node .empty ⟨4, 458219, (some ⟨(-132351), (-56849), 0, (-28712)⟩)⟩ .empty) ⟨6, 460865, (some ⟨(-130638), (-57138), 0, (-28725)⟩)⟩ (.node .empty ⟨8, 463373, (some ⟨(-129135), (-57010), 0, (-28778)⟩)⟩ .empty)))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨12, 468248, (some ⟨(-126073), (-56861), (-134), (-28732)⟩)⟩ .empty) ⟨14, 470635, (some ⟨(-124468), (-56918), (-280), (-28610)⟩)⟩ (.node .empty ⟨16, 473006, (some ⟨(-122752), (-57163), (-475), (-28410)⟩)⟩ .empty)) ⟨18, 475345, (some ⟨(-120999), (-57463), (-692), (-28180)⟩)⟩ (.node (.node .empty ⟨20, 477630, (some ⟨(-119403), (-57532), (-856), (-28037)⟩)⟩ .empty) ⟨22, 479889, (some ⟨(-117710), (-57753), (-1066), (-27826)⟩)⟩ (.node .empty ⟨24, 482116, (some ⟨(-116011), (-57983), (-1286), (-27603)⟩)⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨10, 465828, (some ⟨(-127669), (-56836), 0, (-28837)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨10, 465828, (some ⟨(-127669), (-56836), 0, (-28837)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-8), 441895, (some ⟨(-123055), (-97542), (-18261), 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-8), 441895, (some ⟨(-123055), (-97542), (-18261), 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node (.node .empty ⟨29, 487254, (some ⟨(-116570), (-79265), 0, (-14082)⟩)⟩ .empty) ⟨33, 490590, (some ⟨(-117080), (-98248), 0, (-1371)⟩)⟩ .empty) ⟨38, 494095, (some ⟨(-116338), (-99329), 0, 0⟩)⟩ (.node .empty ⟨43, 497593, (some ⟨(-117948), (-109616), 0, 7467⟩)⟩ .empty)) ⟨48, 501712, (some ⟨(-111802), (-116120), (-4032), 12913⟩)⟩ (.node (.node .empty ⟨53, 506018, (some ⟨(-103949), (-120036), (-8794), 16831⟩)⟩ .empty) ⟨58, 510469, (some ⟨(-97944), (-127694), (-12833), 22698⟩)⟩ (.node .empty ⟨62, 514172, (some ⟨(-91984), (-128482), (-15909), 24022⟩)⟩ .empty)))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node (.node .empty ⟨70, 522284, (some ⟨(-82392), (-143135), (-22354), 34400⟩)⟩ .empty) ⟨74, 526298, (some ⟨(-77096), (-144440), (-24773), 35600⟩)⟩ .empty) ⟨78, 530389, (some ⟨(-71261), (-148014), (-28225), 38897⟩)⟩ (.node .empty ⟨81, 533495, (some ⟨(-67083), (-146627), (-29899), 38599⟩)⟩ .empty)) ⟨84, 536590, (some ⟨(-63562), (-144685), (-30740), 37417⟩)⟩ (.node (.node .empty ⟨87, 539700, (some ⟨(-59985), (-143021), (-31739), 36589⟩)⟩ .empty) ⟨90, 542272, (some ⟨(-58098), (-124003), (-28658), 24409⟩)⟩ (.node .empty ⟨94, 546463, (some ⟨(-55559), (-110679), (-26504), 15810⟩)⟩ .empty)))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨66, 518274, (some ⟨(-87333), (-137210), (-19351), 30230⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨66, 518274, (some ⟨(-87333), (-137210), (-19351), 30230⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node (.node .empty ⟨100, 552574, (some ⟨(-50028), (-104275), (-27314), 12836⟩)⟩ .empty) ⟨104, 556672, (some ⟨(-48113), (-90718), (-25188), 4819⟩)⟩ .empty) ⟨108, 560411, (some ⟨(-46775), (-84640), (-22987), 0⟩)⟩ (.node .empty ⟨112, 564047, (some ⟨(-43294), (-82938), (-24071), 0⟩)⟩ .empty)) ⟨116, 567645, (some ⟨(-39977), (-81189), (-25105), 0⟩)⟩ (.node (.node .empty ⟨120, 571202, (some ⟨(-36831), (-79444), (-26075), 0⟩)⟩ .empty) ⟨124, 574717, (some ⟨(-33831), (-77578), (-27035), 0⟩)⟩ (.node .empty ⟨128, 578194, (some ⟨(-31126), (-76913), (-27503), 1⟩)⟩ .empty)))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨136, 585632, (some ⟨(-26079), (-78655), (-27317), 0⟩)⟩ .empty) ⟨141, 590150, (some ⟨(-22811), (-78987), (-27330), 0⟩)⟩ (.node .empty ⟨146, 594048, (some ⟨(-20027), (-76618), (-27783), 0⟩)⟩ .empty)) ⟨153, 598695, (some ⟨(-15668), (-76156), (-27951), 1⟩)⟩ (.node (.node .empty ⟨165, 604826, (some ⟨(-26287), (-47849), (-12122), (-20325)⟩)⟩ .empty) ⟨194, 614387, (some ⟨(-22097), (-31898), (-4581), (-30612)⟩)⟩ (.node .empty ⟨258, 629396, (some ⟨(-6308), (-36520), (-8481), (-21732)⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨132, 581715, (some ⟨(-28648), (-77745), (-27416), 1⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨132, 581715, (some ⟨(-28648), (-77745), (-27416), 1⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨97, 549565, (some ⟨(-52463), (-107128), (-27266), 14453⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨97, 549565, (some ⟨(-52463), (-107128), (-27266), 14453⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨26, 484252, (some ⟨(-117772), (-62408), 0, (-24382)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨26, 484252, (some ⟨(-117772), (-62408), 0, (-24382)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-63), 337882, (some ⟨(-145021), (-215070), (-63747), 98906⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-63), 337882, (some ⟨(-145021), (-215070), (-63747), 98906⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 10 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-298), (-82195), (some ⟨(-108743), 39987, (-16218), (-24752)⟩)⟩ .empty) ⟨(-242), 5843, (some ⟨(-160264), (-31718), 0, (-6670)⟩)⟩ .empty) ⟨(-204), 57579, (some ⟨(-141779), (-120197), (-13351), 38218⟩)⟩ (.node (.node .empty ⟨(-178), 90950, (some ⟨(-140712), (-126581), (-33147), 55917⟩)⟩ .empty) ⟨(-159), 122548, (some ⟨(-145198), (-125254), (-41441), 59379⟩)⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-134), 168790, (some ⟨(-155536), (-92254), (-30690), 27815⟩)⟩ .empty) ⟨(-125), 186806, (some ⟨(-157295), (-85298), (-26511), 19151⟩)⟩ .empty) ⟨(-117), 201439, (some ⟨(-159481), (-79724), (-20343), 9657⟩)⟩ (.node (.node .empty ⟨(-111), 211789, (some ⟨(-158799), (-77927), (-18251), 5866⟩)⟩ .empty) ⟨(-106), 219990, (some ⟨(-156997), (-77542), (-17872), 4425⟩)⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-145), 148774, (some ⟨(-149344), (-107638), (-38917), 44660⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-145), 148774, (some ⟨(-149344), (-107638), (-38917), 44660⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-97), 236310, (some ⟨(-153691), (-70434), (-17413), 0⟩)⟩ .empty) ⟨(-93), 243009, (some ⟨(-151728), (-71942), (-17531), 0⟩)⟩ .empty) ⟨(-90), 248047, (some ⟨(-149999), (-71790), (-18056), 0⟩)⟩ (.node (.node .empty ⟨(-87), 253253, (some ⟨(-148309), (-72633), (-18237), 0⟩)⟩ .empty) ⟨(-84), 258659, (some ⟨(-146532), (-72651), (-18680), 0⟩)⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-79), 267496, (some ⟨(-143292), (-76162), (-18320), 0⟩)⟩ .empty) ⟨(-77), 271000, (some ⟨(-141779), (-77817), (-18116), 0⟩)⟩ .empty) ⟨(-75), 274488, (some ⟨(-146676), (-63895), (-11898), (-10272)⟩)⟩ (.node .empty ⟨(-73), 277626, (some ⟨(-148688), (-56420), (-9075), (-15299)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-81), 263931, (some ⟨(-144688), (-73623), (-18813), 0⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-81), 263931, (some ⟨(-144688), (-73623), (-18813), 0⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-101), 229147, (some ⟨(-155687), (-69908), (-16941), 0⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-101), 229147, (some ⟨(-155687), (-69908), (-16941), 0⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-69), 283196, (some ⟨(-155917), (-37046), (-176), (-29375)⟩)⟩ .empty) ⟨(-67), 286243, (some ⟨(-155344), (-36158), 0, (-29919)⟩)⟩ .empty) ⟨(-65), 289270, (some ⟨(-154473), (-36077), 0, (-30085)⟩)⟩ (.node (.node .empty ⟨(-63), 292266, (some ⟨(-153532), (-36200), 0, (-30198)⟩)⟩ .empty) ⟨(-60), 296724, (some ⟨(-152189), (-36140), 0, (-30421)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-54), 305810, (some ⟨(-149299), (-36465), 0, (-30746)⟩)⟩ .empty) ⟨(-51), 310270, (some ⟨(-147789), (-36705), 0, (-30884)⟩)⟩ .empty) ⟨(-48), 314636, (some ⟨(-146281), (-36890), 0, (-31030)⟩)⟩ (.node (.node .empty ⟨(-45), 318934, (some ⟨(-144811), (-36957), 0, (-31198)⟩)⟩ .empty) ⟨(-41), 324597, (some ⟨(-142607), (-37473), 0, (-31323)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-57), 301274, (some ⟨(-150757), (-36298), 0, (-30587)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-57), 301274, (some ⟨(-150757), (-36298), 0, (-30587)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-32), 338003, (some ⟨(-137946), (-56297), 0, (-21062)⟩)⟩ .empty) ⟨(-24), 346034, (some ⟨(-141494), (-87185), 0, 0⟩)⟩ .empty) ⟨(-14), 356055, (some ⟨(-142514), (-88232), 0, 1559⟩)⟩ (.node (.node .empty ⟨(-2), 371463, (some ⟨(-130291), (-89564), (-7588), 4832⟩)⟩ .empty) ⟨12, 388916, (some ⟨(-116634), (-80115), (-12620), 0⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨47, 433806, (some ⟨(-90365), (-77657), (-20404), 0⟩)⟩ .empty) ⟨71, 462761, (some ⟨(-76740), (-67518), (-21848), (-4594)⟩)⟩ .empty) ⟨112, 509746, (some ⟨(-63667), (-49660), (-7293), (-24073)⟩)⟩ (.node .empty ⟨156, 536499, (some ⟨(-48611), (-36645), (-3975), (-29874)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨28, 409858, (some ⟨(-104997), (-80676), (-15870), 0⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨28, 409858, (some ⟨(-104997), (-80676), (-15870), 0⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-37), 331854, (some ⟨(-138906), (-40507), 0, (-30919)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-37), 331854, (some ⟨(-138906), (-40507), 0, (-30919)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-71), 280124, (some ⟨(-154728), (-41823), (-1996), (-26225)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-71), 280124, (some ⟨(-154728), (-41823), (-1996), (-26225)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box025
