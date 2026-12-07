module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box020
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨0,5000,12000,14000⟩
def d : ℤ := 96
def c : ℤ := 40970
def checker1 := pointPass box start 0 10 c d
def g1lllll : Staircase := (.node (.node (.node (.node .empty ⟨(-1536), (-46051), none⟩ .empty) ⟨(-1535), (-46047), none⟩ .empty) ⟨(-1534), (-46043), none⟩ (.node .empty ⟨(-1533), (-46039), none⟩ .empty)) ⟨(-1532), (-46034), none⟩ (.node (.node .empty ⟨(-1531), (-46030), none⟩ .empty) ⟨(-1530), (-46026), none⟩ (.node .empty ⟨(-1529), (-46022), none⟩ .empty)))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node (.node .empty ⟨(-1527), (-46014), none⟩ .empty) ⟨(-1526), (-46010), none⟩ .empty) ⟨(-1525), (-46006), none⟩ (.node .empty ⟨(-1524), (-46002), none⟩ .empty)) ⟨(-1523), (-45998), none⟩ (.node (.node .empty ⟨(-1522), (-45993), none⟩ .empty) ⟨(-1521), (-45989), none⟩ (.node .empty ⟨(-1520), (-45985), none⟩ .empty)))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-1528), (-46018), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-1528), (-46018), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node (.node .empty ⟨(-1518), (-45977), none⟩ .empty) ⟨(-1517), (-45973), none⟩ .empty) ⟨(-1516), (-45968), none⟩ (.node .empty ⟨(-1515), (-45964), none⟩ .empty)) ⟨(-1514), (-45960), none⟩ (.node (.node .empty ⟨(-1513), (-45956), none⟩ .empty) ⟨(-1512), (-45951), none⟩ (.node .empty ⟨(-1511), (-45947), none⟩ .empty)))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node (.node .empty ⟨(-1509), (-45939), none⟩ .empty) ⟨(-1508), (-45934), none⟩ .empty) ⟨(-1507), (-45930), none⟩ (.node .empty ⟨(-1506), (-45926), none⟩ .empty)) ⟨(-1505), (-45922), none⟩ (.node (.node .empty ⟨(-1504), (-45917), none⟩ .empty) ⟨(-1503), (-45913), none⟩ (.node .empty ⟨(-1502), (-45909), none⟩ .empty)))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-1510), (-45943), none⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-1510), (-45943), none⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-1519), (-45981), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-1519), (-45981), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node (.node .empty ⟨(-1500), (-45900), none⟩ .empty) ⟨(-1499), (-45896), none⟩ .empty) ⟨(-1498), (-45891), none⟩ (.node .empty ⟨(-1497), (-45887), none⟩ .empty)) ⟨(-1496), (-45883), none⟩ (.node (.node .empty ⟨(-1495), (-45878), none⟩ .empty) ⟨(-1494), (-45874), none⟩ (.node .empty ⟨(-1493), (-45870), none⟩ .empty)))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-1491), (-45861), none⟩ .empty) ⟨(-1490), (-45856), none⟩ .empty) ⟨(-1489), (-45852), none⟩ (.node .empty ⟨(-1488), (-45847), none⟩ .empty)) ⟨(-1487), (-45843), none⟩ (.node (.node .empty ⟨(-1486), (-45839), none⟩ .empty) ⟨(-1485), (-45834), none⟩ (.node .empty ⟨(-1484), (-45830), none⟩ .empty)))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-1492), (-45865), none⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-1492), (-45865), none⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-1482), (-45821), none⟩ .empty) ⟨(-1481), (-45816), none⟩ .empty) ⟨(-1480), (-45812), none⟩ (.node .empty ⟨(-1479), (-45807), none⟩ .empty)) ⟨(-1478), (-45803), none⟩ (.node (.node .empty ⟨(-1477), (-45798), none⟩ .empty) ⟨(-1476), (-45794), none⟩ (.node .empty ⟨(-1475), (-45789), none⟩ .empty)))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-1473), (-45780), none⟩ .empty) ⟨(-1472), (-45775), none⟩ (.node .empty ⟨(-409), (-45774), (some ⟨2844, (-20602), (-3084), (-26326)⟩)⟩ .empty)) ⟨(-376), (-45521), (some ⟨3079, (-21894), (-3362), (-25339)⟩)⟩ (.node (.node .empty ⟨(-346), (-44312), (some ⟨4129, (-28826), (-4540), (-20296)⟩)⟩ .empty) ⟨(-327), (-43256), (some ⟨5059, (-34691), (-5601), (-15976)⟩)⟩ (.node .empty ⟨(-317), (-42573), (some ⟨5674, (-38222), (-6326), (-13304)⟩)⟩ .empty)))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-1474), (-45784), none⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-1474), (-45784), none⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-1483), (-45825), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-1483), (-45825), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-1501), (-45904), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-1501), (-45904), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node (.node .empty ⟨(-303), (-41418), (some ⟨6691, (-44297), (-7512), (-8758)⟩)⟩ .empty) ⟨(-296), (-40758), (some ⟨7303, (-47532), (-8259), (-6240)⟩)⟩ .empty) ⟨(-289), (-40013), (some ⟨7987, (-51119), (-9097), (-3440)⟩)⟩ (.node .empty ⟨(-282), (-39164), (some ⟨8752, (-55093), (-10041), (-324)⟩)⟩ .empty)) ⟨(-278), (-38623), (some ⟨9725, (-54619), (-11336), 0⟩)⟩ (.node (.node .empty ⟨(-274), (-37979), (some ⟨10694, (-53327), (-12774), 0⟩)⟩ .empty) ⟨(-271), (-37435), (some ⟨11324, (-52190), (-13846), 0⟩)⟩ (.node .empty ⟨(-268), (-36827), (some ⟨11929, (-50989), (-14945), 0⟩)⟩ .empty)))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node (.node .empty ⟨(-263), (-35661), (some ⟨12809, (-48764), (-16807), 0⟩)⟩ .empty) ⟨(-261), (-35140), (some ⟨13153, (-47834), (-17581), 0⟩)⟩ .empty) ⟨(-259), (-34586), (some ⟨13465, (-46856), (-18361), 0⟩)⟩ (.node .empty ⟨(-257), (-34009), (some ⟨13744, (-45827), (-19147), 0⟩)⟩ .empty)) ⟨(-255), (-33386), (some ⟨14005, (-44762), (-19946), 0⟩)⟩ (.node (.node .empty ⟨(-253), (-32722), (some ⟨14346, (-45154), (-20592), 719⟩)⟩ .empty) ⟨(-251), (-32048), (some ⟨14708, (-45547), (-21268), 1452⟩)⟩ (.node .empty ⟨(-249), (-31340), (some ⟨15119, (-46819), (-21862), 2637⟩)⟩ .empty)))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-265), (-36148), (some ⟨12515, (-49725), (-16074), 0⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-265), (-36148), (some ⟨12515, (-49725), (-16074), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-245), (-29847), (some ⟨15702, (-47855), (-23203), 4406⟩)⟩ .empty) ⟨(-243), (-29058), (some ⟨16153, (-49227), (-23868), 5707⟩)⟩ .empty) ⟨(-241), (-28230), (some ⟨16463, (-49778), (-24599), 6665⟩)⟩ (.node .empty ⟨(-239), (-27390), (some ⟨16784, (-50351), (-25356), 7659⟩)⟩ .empty)) ⟨(-237), (-26507), (some ⟨17277, (-51832), (-26102), 9090⟩)⟩ (.node (.node .empty ⟨(-235), (-25590), (some ⟨17614, (-52432), (-26915), 10151⟩)⟩ .empty) ⟨(-233), (-24637), (some ⟨17961, (-53055), (-27757), 11251⟩)⟩ (.node .empty ⟨(-231), (-23648), (some ⟨18504, (-54659), (-28596), 12830⟩)⟩ .empty)))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-227), (-21549), (some ⟨19351, (-55872), (-30512), 15123⟩)⟩ .empty) ⟨(-225), (-20433), (some ⟨19952, (-57608), (-31460), 16866⟩)⟩ (.node .empty ⟨(-223), (-19274), (some ⟨20352, (-58321), (-32474), 18174⟩)⟩ .empty)) ⟨(-221), (-18069), (some ⟨20764, (-59063), (-33526), 19533⟩)⟩ (.node (.node .empty ⟨(-219), (-16806), (some ⟨21290, (-59672), (-34692), 20817⟩)⟩ .empty) ⟨(-217), (-15502), (some ⟨21721, (-60441), (-35827), 22268⟩)⟩ (.node .empty ⟨(-215), (-14145), (some ⟨22428, (-62409), (-36994), 24327⟩)⟩ .empty)))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-229), (-22619), (some ⟨18973, (-55194), (-29572), 13903⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-229), (-22619), (some ⟨18973, (-55194), (-29572), 13903⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-247), (-30603), (some ⟨15406, (-47327), (-22521), 3506⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-247), (-30603), (some ⟨15406, (-47327), (-22521), 3506⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node (.node .empty ⟨(-211), (-11240), (some ⟨23357, (-64065), (-39498), 27513⟩)⟩ .empty) ⟨(-209), (-9701), (some ⟨23834, (-64909), (-40826), 29187⟩)⟩ .empty) ⟨(-207), (-8090), (some ⟨24329, (-65790), (-42206), 30930⟩)⟩ (.node .empty ⟨(-205), (-6408), (some ⟨24502, (-65338), (-43635), 32083⟩)⟩ .empty)) ⟨(-203), (-4654), (some ⟨25463, (-67435), (-45218), 34471⟩)⟩ (.node (.node .empty ⟨(-201), (-2818), (some ⟨25630, (-66954), (-46755), 35720⟩)⟩ .empty) ⟨(-199), (-906), (some ⟨26151, (-67852), (-48372), 37701⟩)⟩ (.node .empty ⟨(-197), 1093, (some ⟨26810, (-68634), (-50136), 39637⟩)⟩ .empty)))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-193), 5371, (some ⟨27924, (-70545), (-53723), 43997⟩)⟩ .empty) ⟨(-191), 7662, (some ⟨28058, (-69963), (-55578), 45519⟩)⟩ .empty) ⟨(-189), 10050, (some ⟨28626, (-70917), (-57563), 47887⟩)⟩ (.node .empty ⟨(-187), 12555, (some ⟨29217, (-71918), (-59636), 50363⟩)⟩ .empty)) ⟨(-185), 15175, (some ⟨29434, (-71088), (-61797), 51942⟩)⟩ (.node (.node .empty ⟨(-183), 17920, (some ⟨29510, (-70385), (-63957), 53719⟩)⟩ .empty) ⟨(-181), 20796, (some ⟨29670, (-69472), (-66271), 55424⟩)⟩ (.node .empty ⟨(-179), 23808, (some ⟨30245, (-70388), (-68709), 58222⟩)⟩ .empty)))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-195), 3188, (some ⟨27357, (-69568), (-51891), 41770⟩)⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-195), 3188, (some ⟨27357, (-69568), (-51891), 41770⟩)⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-175), 30271, (some ⟨30238, (-68706), (-73652), 62291⟩)⟩ .empty) ⟨(-173), 33738, (some ⟨30291, (-67625), (-76336), 64311⟩)⟩ .empty) ⟨(-171), 37374, (some ⟨30206, (-66662), (-79056), 66548⟩)⟩ (.node .empty ⟨(-169), 41187, (some ⟨30183, (-65480), (-81948), 68744⟩)⟩ .empty)) ⟨(-167), 45189, (some ⟨30026, (-64411), (-84889), 71165⟩)⟩ (.node (.node .empty ⟨(-165), 49384, (some ⟨29134, (-61469), (-87745), 72681⟩)⟩ .empty) ⟨(-163), 53785, (some ⟨28961, (-60115), (-90976), 75169⟩)⟩ (.node .empty ⟨(-161), 58405, (some ⟨27987, (-56861), (-94091), 76732⟩)⟩ .empty)))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-155), 73676, (some ⟨24519, (-47077), (-104069), 82266⟩)⟩ .empty) ⟨(-152), 82181, (some ⟨22103, (-41202), (-109333), 84965⟩)⟩ (.node .empty ⟨(-149), 91322, (some ⟨19539, (-35391), (-114926), 88070⟩)⟩ .empty)) ⟨(-146), 101147, (some ⟨15301, (-26585), (-120244), 89698⟩)⟩ (.node (.node .empty ⟨(-143), 111709, (some ⟨11120, (-18565), (-125997), 92185⟩)⟩ .empty) ⟨(-140), 123068, (some ⟨6550, (-10437), (-132041), 95008⟩)⟩ (.node .empty ⟨(-137), 135307, (some ⟨1956, (-2958), (-138590), 98709⟩)⟩ .empty)))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-158), 65765, (some ⟨26656, (-53034), (-99032), 79975⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-158), 65765, (some ⟨26656, (-53034), (-99032), 79975⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-177), 26966, (some ⟨30257, (-69571), (-71133), 60219⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-177), 26966, (some ⟨30257, (-69571), (-71133), 60219⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-213), (-12726), (some ⟨22607, (-62008), (-38231), 25315⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-213), (-12726), (some ⟨22607, (-62008), (-38231), 25315⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-310), (-42035), (some ⟨6170, (-40852), (-6928), (-11263)⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-310), (-42035), (some ⟨6170, (-40852), (-6928), (-11263)⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node (.node .empty ⟨(-133), 153237, (some ⟨0, 0, (-150425), 109455⟩)⟩ .empty) ⟨(-131), 163030, (some ⟨0, 0, (-157420), 116450⟩)⟩ .empty) ⟨(-129), 173441, (some ⟨0, 0, (-164856), 123886⟩)⟩ (.node .empty ⟨(-127), 184518, (some ⟨0, 0, (-172768), 131798⟩)⟩ .empty)) ⟨(-125), 196314, (some ⟨0, 0, (-181194), 140224⟩)⟩ (.node (.node .empty ⟨(-123), 208891, (some ⟨0, 0, (-190177), 149207⟩)⟩ .empty) ⟨(-122), 215492, (some ⟨0, 0, (-194892), 153922⟩)⟩ (.node .empty ⟨(-121), 222313, (some ⟨0, 0, (-199764), 158794⟩)⟩ .empty)))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node (.node .empty ⟨(-119), 236652, (some ⟨0, 0, (-210007), 169037⟩)⟩ .empty) ⟨(-118), 244190, (some ⟨0, 0, (-215391), 174421⟩)⟩ .empty) ⟨(-117), 251989, (some ⟨0, 0, (-220961), 179991⟩)⟩ (.node .empty ⟨(-116), 260058, (some ⟨0, 0, (-226725), 185755⟩)⟩ .empty)) ⟨(-115), 268411, (some ⟨0, 0, (-232691), 191721⟩)⟩ (.node (.node .empty ⟨(-114), 274998, (some ⟨(-271076), 160637, (-40970), 0⟩)⟩ .empty) ⟨(-113), 279339, (some ⟨(-275633), 162336, (-40970), 0⟩)⟩ (.node .empty ⟨(-112), 283716, (some ⟨(-280227), 164035, (-40970), 0⟩)⟩ .empty)))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-120), 229362, (some ⟨0, 0, (-204800), 163830⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-120), 229362, (some ⟨0, 0, (-204800), 163830⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node (.node .empty ⟨(-110), 292586, (some ⟨(-289996), 165712, (-40970), 0⟩)⟩ .empty) ⟨(-109), 297079, (some ⟨(-294675), 167389, (-40970), 0⟩)⟩ .empty) ⟨(-108), 301610, (some ⟨(-299596), 168194, (-40970), 0⟩)⟩ (.node .empty ⟨(-107), 306179, (some ⟨(-304335), 169862, (-40970), 0⟩)⟩ .empty)) ⟨(-106), 311329, none⟩ (.node (.node .empty ⟨(-105), 315087, none⟩ .empty) ⟨(-104), 318888, none⟩ (.node .empty ⟨(-103), 322731, none⟩ .empty)))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node (.node .empty ⟨(-101), 330545, none⟩ .empty) ⟨(-100), 334517, none⟩ .empty) ⟨(-99), 338532, none⟩ (.node .empty ⟨(-98), 342590, none⟩ .empty)) ⟨(-97), 346692, none⟩ (.node (.node .empty ⟨(-96), 350836, none⟩ .empty) ⟨(-95), 355025, none⟩ (.node .empty ⟨(-94), 359257, none⟩ .empty)))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-102), 326616, none⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-102), 326616, none⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-111), 288131, (some ⟨(-285107), 164881, (-40970), 0⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-111), 288131, (some ⟨(-285107), 164881, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node (.node .empty ⟨(-92), 367850, none⟩ .empty) ⟨(-91), 372212, none⟩ .empty) ⟨(-90), 376616, none⟩ (.node .empty ⟨(-89), 381063, none⟩ .empty)) ⟨(-88), 385553, none⟩ (.node (.node .empty ⟨(-87), 390086, none⟩ .empty) ⟨(-86), 394660, none⟩ (.node .empty ⟨(-85), 399276, none⟩ .empty)))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-83), 408632, none⟩ .empty) ⟨(-82), 413371, none⟩ .empty) ⟨(-81), 418150, none⟩ (.node .empty ⟨(-80), 422968, none⟩ .empty)) ⟨(-79), 427824, none⟩ (.node (.node .empty ⟨(-78), 432719, none⟩ .empty) ⟨(-77), 437651, none⟩ (.node .empty ⟨(-76), 442619, none⟩ .empty)))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-84), 403934, none⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-84), 403934, none⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-74), 452661, none⟩ .empty) ⟨(-73), 457732, none⟩ .empty) ⟨(-72), 462836, none⟩ (.node .empty ⟨(-71), 466004, (some ⟨(-487636), 13610, 40970, 0⟩)⟩ .empty)) ⟨(-70), 469421, (some ⟨(-487654), 9644, 40970, 0⟩)⟩ (.node (.node .empty ⟨(-69), 472812, (some ⟨(-486384), 3960, 40970, 0⟩)⟩ .empty) ⟨(-68), 476175, (some ⟨(-486085), 0, 40970, 0⟩)⟩ (.node .empty ⟨(-67), 479562, (some ⟨(-488488), 0, 40970, 0⟩)⟩ .empty)))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨(-65), 485541, (some ⟨(-470734), (-117684), 60353, 29191⟩)⟩ .empty) ⟨(-64), 487854, (some ⟨(-472740), (-118185), 60610, 29489⟩)⟩ (.node .empty ⟨(-63), 489867, (some ⟨(-460156), (-187446), 69329, 50014⟩)⟩ .empty)) ⟨(-62), 491598, (some ⟨(-460058), (-187917), 68968, 49733⟩)⟩ (.node (.node .empty ⟨(-61), 493353, (some ⟨(-461436), (-188997), 69251, 50168⟩)⟩ .empty) ⟨(-60), 495057, (some ⟨(-457467), (-205805), 70112, 55556⟩)⟩ (.node .empty ⟨(-59), 496661, (some ⟨(-453486), (-221057), 70576, 60586⟩)⟩ .empty)))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨(-66), 482961, (some ⟨(-487583), (-3879), 40647, 1⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨(-66), 482961, (some ⟨(-487583), (-3879), 40647, 1⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-75), 447622, none⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-75), 447622, none⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-93), 363532, none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-93), 363532, none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node (.node .empty ⟨(-57), 499578, (some ⟨(-447199), (-248304), 71286, 70446⟩)⟩ .empty) ⟨(-56), 500930, (some ⟨(-444942), (-260772), 71663, 75397⟩)⟩ .empty) ⟨(-54), 503452, (some ⟨(-438951), (-282477), 71225, 83848⟩)⟩ (.node .empty ⟨(-52), 505787, (some ⟨(-433275), (-301085), 70317, 91373⟩)⟩ .empty)) ⟨(-49), 509016, (some ⟨(-425701), (-326387), 68678, 102312⟩)⟩ (.node (.node .empty ⟨(-46), 512010, (some ⟨(-416817), (-346780), 65787, 111063⟩)⟩ .empty) ⟨(-42), 515766, (some ⟨(-408236), (-372388), 62713, 123303⟩)⟩ (.node .empty ⟨(-37), 520239, (some ⟨(-396904), (-398767), 57878, 136166⟩)⟩ .empty)))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node (.node .empty ⟨(-24), 531814, (some ⟨(-368699), (-457372), 43854, 166719⟩)⟩ .empty) ⟨(-17), 538543, (some ⟨(-351076), (-484071), 34557, 180975⟩)⟩ .empty) ⟨(-10), 545977, (some ⟨(-334982), (-513082), 25657, 196996⟩)⟩ (.node .empty ⟨(-3), 554413, (some ⟨(-313619), (-540345), 14068, 212145⟩)⟩ .empty)) ⟨3, 562715, (some ⟨(-295819), (-565472), 4534, 225806⟩)⟩ (.node (.node .empty ⟨8, 570585, (some ⟨(-285368), (-585013), 0, 234224⟩)⟩ .empty) ⟨13, 579915, (some ⟨(-282046), (-606950), 0, 241600⟩)⟩ (.node .empty ⟨17, 588565, (some ⟨(-279359), (-626339), 0, 248141⟩)⟩ .empty)))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨(-31), 525515, (some ⟨(-382628), (-425684), 51136, 149639⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨(-31), 525515, (some ⟨(-382628), (-425684), 51136, 149639⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node (.node .empty ⟨24, 606462, (some ⟨(-272902), (-654506), 0, 254610⟩)⟩ .empty) ⟨27, 615285, (some ⟨(-269890), (-666000), 0, 256653⟩)⟩ .empty) ⟨29, 621569, (some ⟨(-267570), (-671904), 0, 256813⟩)⟩ (.node .empty ⟨31, 628185, (some ⟨(-265177), (-677364), 0, 256647⟩)⟩ .empty)) ⟨33, 635108, (some ⟨(-257631), (-676728), (-2142), 253709⟩)⟩ (.node (.node .empty ⟨35, 642130, (some ⟨(-241559), (-667468), (-7836), 247432⟩)⟩ .empty) ⟨37, 649196, (some ⟨(-224524), (-654468), (-13551), 239419⟩)⟩ (.node .empty ⟨38, 652735, (some ⟨(-216909), (-647533), (-15849), 235061⟩)⟩ .empty)))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨40, 659802, (some ⟨(-200801), (-635078), (-20931), 227773⟩)⟩ .empty) ⟨41, 663328, (some ⟨(-193631), (-628436), (-22935), 223768⟩)⟩ (.node .empty ⟨42, 666840, (some ⟨(-184152), (-619369), (-25852), 219073⟩)⟩ .empty)) ⟨43, 670334, (some ⟨(-176245), (-609445), (-27837), 213522⟩)⟩ (.node (.node .empty ⟨44, 673804, (some ⟨(-166267), (-597371), (-30623), 207465⟩)⟩ .empty) ⟨45, 677252, (some ⟨(-157932), (-584679), (-32454), 200696⟩)⟩ (.node .empty ⟨46, 680666, (some ⟨(-149911), (-572391), (-34132), 194228⟩)⟩ .empty)))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨39, 656272, (some ⟨(-208115), (-641822), (-18834), 231893⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨39, 656272, (some ⟨(-208115), (-641822), (-18834), 231893⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨21, 598344, (some ⟨(-275872), (-643162), 0, 252467⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨21, 598344, (some ⟨(-275872), (-643162), 0, 252467⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node (.node .empty ⟨48, 687372, (some ⟨(-133505), (-549863), (-37826), 183066⟩)⟩ .empty) ⟨49, 690659, (some ⟨(-123705), (-533797), (-39893), 175520⟩)⟩ .empty) ⟨50, 693888, (some ⟨(-116261), (-520345), (-41021), 168839⟩)⟩ (.node .empty ⟨51, 697061, (some ⟨(-107935), (-502177), (-41994), 160002⟩)⟩ .empty)) ⟨52, 700176, (some ⟨(-100664), (-487430), (-42821), 152902⟩)⟩ (.node (.node .empty ⟨53, 703205, (some ⟨(-91644), (-469377), (-44109), 144832⟩)⟩ .empty) ⟨54, 706164, (some ⟨(-84295), (-451647), (-44539), 136539⟩)⟩ (.node .empty ⟨55, 709045, (some ⟨(-76384), (-435583), (-45469), 129577⟩)⟩ .empty)))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node (.node .empty ⟨57, 714529, (some ⟨(-62394), (-395701), (-45247), 111513⟩)⟩ .empty) ⟨58, 717111, (some ⟨(-55816), (-375344), (-44823), 102483⟩)⟩ .empty) ⟨59, 719597, (some ⟨(-48695), (-355539), (-44749), 94223⟩)⟩ (.node .empty ⟨60, 721971, (some ⟨(-42878), (-335448), (-43931), 85532⟩)⟩ .empty)) ⟨61, 724241, (some ⟨(-36318), (-313701), (-43245), 76619⟩)⟩ (.node (.node .empty ⟨62, 726370, (some ⟨(-31108), (-292542), (-41917), 67698⟩)⟩ .empty) ⟨63, 728383, (some ⟨(-26158), (-270489), (-40300), 58528⟩)⟩ (.node .empty ⟨64, 730258, (some ⟨(-21018), (-249440), (-38934), 50219⟩)⟩ .empty)))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨56, 711826, (some ⟨(-69269), (-415869), (-45464), 120585⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨56, 711826, (some ⟨(-69269), (-415869), (-45464), 120585⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node (.node .empty ⟨66, 733617, (some ⟨(-12701), (-206554), (-35004), 33253⟩)⟩ .empty) ⟨67, 735091, (some ⟨(-9487), (-185434), (-32575), 24936⟩)⟩ .empty) ⟨68, 736427, (some ⟨(-6685), (-164622), (-29972), 16870⟩)⟩ (.node .empty ⟨69, 737671, (some ⟨(-4737), (-162082), (-30059), 16202⟩)⟩ .empty)) ⟨70, 738926, (some ⟨(-3424), (-163028), (-30398), 16671⟩)⟩ (.node (.node .empty ⟨71, 740191, (some ⟨(-1654), (-164161), (-31016), 17441⟩)⟩ .empty) ⟨72, 741469, (some ⟨(-311), (-165126), (-31364), 17922⟩)⟩ (.node .empty ⟨73, 742723, (some ⟨721, (-114609), (-21884), 1⟩)⟩ .empty)))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨75, 744466, (some ⟨4045, (-111733), (-22432), 0⟩)⟩ .empty) ⟨76, 745310, (some ⟨5501, (-110523), (-22664), 0⟩)⟩ (.node .empty ⟨77, 746137, (some ⟨7188, (-108833), (-22981), 1⟩)⟩ .empty)) ⟨78, 746946, (some ⟨8565, (-107614), (-23213), 1⟩)⟩ (.node (.node .empty ⟨79, 747740, (some ⟨9906, (-106390), (-23445), 1⟩)⟩ .empty) ⟨80, 748517, (some ⟨11213, (-105163), (-23676), 0⟩)⟩ (.node .empty ⟨81, 749277, (some ⟨12257, (-104418), (-23822), 0⟩)⟩ .empty)))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨74, 743603, (some ⟨2554, (-112939), (-22200), 0⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨74, 743603, (some ⟨2554, (-112939), (-22200), 0⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨65, 732006, (some ⟨(-16968), (-228213), (-36949), 41626⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨65, 732006, (some ⟨(-16968), (-228213), (-36949), 41626⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨47, 684047, (some ⟨(-142188), (-560489), (-35669), 188041⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨47, 684047, (some ⟨(-142188), (-560489), (-35669), 188041⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-58), 498154, (some ⟨(-451099), (-235643), 71400, 66055⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-58), 498154, (some ⟨(-451099), (-235643), 71400, 66055⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-135), 144016, (some ⟨91, (-131), (-143884), 102961⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-135), 144016, (some ⟨91, (-131), (-143884), 102961⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 10 c d
def g2llllll : Staircase := (.node (.node (.node .empty ⟨(-543), (-91563), (some ⟨2832, (-20515), (-3071), (-26388)⟩)⟩ .empty) ⟨(-458), (-90256), (some ⟨2826, (-18763), (-3381), (-27125)⟩)⟩ .empty) ⟨(-420), (-89640), (some ⟨1969, (-16933), (-3558), (-27812)⟩)⟩ (.node (.node .empty ⟨(-402), (-89014), (some ⟨1708, (-16121), (-4175), (-27611)⟩)⟩ .empty) ⟨(-391), (-88123), (some ⟨1707, (-17149), (-4870), (-26301)⟩)⟩ .empty))
private theorem g2llllll_ok : g2llllll.pass checker2 = true := by decide +kernel
def g2lllllr : Staircase := (.node (.node (.node .empty ⟨(-368), (-85363), (some ⟨1689, (-21796), (-6541), (-21902)⟩)⟩ .empty) ⟨(-358), (-83813), (some ⟨1682, (-24605), (-7502), (-19267)⟩)⟩ .empty) ⟨(-351), (-82723), (some ⟨1662, (-25157), (-8470), (-17965)⟩)⟩ (.node (.node .empty ⟨(-346), (-81730), (some ⟨1565, (-24907), (-9285), (-17273)⟩)⟩ .empty) ⟨(-342), (-80772), (some ⟨1432, (-24596), (-9980), (-16727)⟩)⟩ .empty))
private theorem g2lllllr_ok : g2lllllr.pass checker2 = true := by decide +kernel
def g2lllll : Staircase := .node g2llllll ⟨(-380), (-86928), (some ⟨1600, (-21338), (-5270), (-23367)⟩)⟩ g2lllllr
private theorem g2lllll_point : checker2 ⟨(-380), (-86928), (some ⟨1600, (-21338), (-5270), (-23367)⟩)⟩ = true := by decide +kernel
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllll_point,g2llllll_ok⟩,g2lllllr_ok⟩
def g2llllrl : Staircase := (.node (.node (.node .empty ⟨(-334), (-78658), (some ⟨1031, (-22898), (-11605), (-16068)⟩)⟩ .empty) ⟨(-331), (-77787), (some ⟨782, (-22111), (-12239), (-15834)⟩)⟩ .empty) ⟨(-328), (-76836), (some ⟨535, (-22331), (-12812), (-15066)⟩)⟩ (.node (.node .empty ⟨(-325), (-75774), (some ⟨217, (-21904), (-13456), (-14591)⟩)⟩ .empty) ⟨(-322), (-74644), (some ⟨(-95), (-22212), (-14074), (-13708)⟩)⟩ .empty))
private theorem g2llllrl_ok : g2llllrl.pass checker2 = true := by decide +kernel
def g2llllrr : Staircase := (.node (.node (.node .empty ⟨(-317), (-72615), (some ⟨(-688), (-22389), (-15199), (-12322)⟩)⟩ .empty) ⟨(-315), (-71744), (some ⟨(-893), (-23372), (-15619), (-11266)⟩)⟩ .empty) ⟨(-313), (-70829), (some ⟨(-1111), (-24333), (-16060), (-10198)⟩)⟩ (.node (.node .empty ⟨(-310), (-69429), (some ⟨(-1601), (-23248), (-16910), (-9862)⟩)⟩ .empty) ⟨(-307), (-67936), (some ⟨(-2018), (-23805), (-17706), (-8626)⟩)⟩ .empty))
private theorem g2llllrr_ok : g2llllrr.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := .node g2llllrl ⟨(-319), (-73441), (some ⟨(-418), (-22833), (-14702), (-12627)⟩)⟩ g2llllrr
private theorem g2llllr_point : checker2 ⟨(-319), (-73441), (some ⟨(-418), (-22833), (-14702), (-12627)⟩)⟩ = true := by decide +kernel
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llllr_point,g2llllrl_ok⟩,g2llllrr_ok⟩
def g2llll : Staircase := .node g2lllll ⟨(-338), (-79757), (some ⟨1304, (-24266), (-10752), (-16181)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-338), (-79757), (some ⟨1304, (-24266), (-10752), (-16181)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrll : Staircase := (.node (.node (.node .empty ⟨(-301), (-64670), (some ⟨(-2980), (-24455), (-19464), (-6229)⟩)⟩ .empty) ⟨(-298), (-62881), (some ⟨(-3423), (-25873), (-20379), (-4357)⟩)⟩ .empty) ⟨(-295), (-60994), (some ⟨(-4001), (-25985), (-21406), (-3111)⟩)⟩ (.node (.node .empty ⟨(-292), (-59000), (some ⟨(-4642), (-24929), (-22583), (-2470)⟩)⟩ .empty) ⟨(-289), (-56885), (some ⟨(-5400), (-24158), (-23743), (-1567)⟩)⟩ .empty))
private theorem g2lllrll_ok : g2lllrll.pass checker2 = true := by decide +kernel
def g2lllrlr : Staircase := (.node (.node (.node .empty ⟨(-283), (-52154), (some ⟨(-7014), (-21931), (-26354), 0⟩)⟩ .empty) ⟨(-280), (-49401), (some ⟨(-8136), (-19213), (-27745), 0⟩)⟩ .empty) ⟨(-277), (-46538), (some ⟨(-9366), (-16393), (-29184), 0⟩)⟩ (.node (.node .empty ⟨(-274), (-43653), (some ⟨(-10334), (-13689), (-30894), 0⟩)⟩ .empty) ⟨(-271), (-40571), (some ⟨(-11512), (-10772), (-32590), 0⟩)⟩ .empty))
private theorem g2lllrlr_ok : g2lllrlr.pass checker2 = true := by decide +kernel
def g2lllrl : Staircase := .node g2lllrll ⟨(-286), (-54635), (some ⟨(-6164), (-23857), (-24954), (-335)⟩)⟩ g2lllrlr
private theorem g2lllrl_point : checker2 ⟨(-286), (-54635), (some ⟨(-6164), (-23857), (-24954), (-335)⟩)⟩ = true := by decide +kernel
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrl_point,g2lllrll_ok⟩,g2lllrlr_ok⟩
def g2lllrrl : Staircase := (.node (.node (.node .empty ⟨(-265), (-33768), (some ⟨(-15134), (-4021), (-35594), 0⟩)⟩ .empty) ⟨(-262), (-30082), (some ⟨(-16900), (-592), (-37338), 0⟩)⟩ .empty) ⟨(-259), (-26169), (some ⟨(-18932), 3046, (-39063), 0⟩)⟩ (.node (.node .empty ⟨(-256), (-22082), (some ⟨(-21690), 7059, (-40503), 0⟩)⟩ .empty) ⟨(-253), (-17579), (some ⟨(-24412), 9788, (-41988), 1018⟩)⟩ .empty))
private theorem g2lllrrl_ok : g2lllrrl.pass checker2 = true := by decide +kernel
def g2lllrrr : Staircase := (.node (.node (.node .empty ⟨(-248), (-9004), (some ⟨(-27271), 10965, (-45880), 4910⟩)⟩ .empty) ⟨(-246), (-5353), (some ⟨(-29142), 12407, (-47114), 6144⟩)⟩ .empty) ⟨(-244), (-1494), (some ⟨(-30293), 12727, (-48981), 8011⟩)⟩ (.node .empty ⟨(-242), 2476, (some ⟨(-31818), 13555, (-50695), 9725⟩)⟩ .empty))
private theorem g2lllrrr_ok : g2lllrrr.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := .node g2lllrrl ⟨(-250), (-12547), (some ⟨(-26115), 10519, (-44251), 3281⟩)⟩ g2lllrrr
private theorem g2lllrr_point : checker2 ⟨(-250), (-12547), (some ⟨(-26115), 10519, (-44251), 3281⟩)⟩ = true := by decide +kernel
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrr_point,g2lllrrl_ok⟩,g2lllrrr_ok⟩
def g2lllr : Staircase := .node g2lllrl ⟨(-268), (-37285), (some ⟨(-12920), (-7645), (-34270), 0⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-268), (-37285), (some ⟨(-12920), (-7645), (-34270), 0⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-304), (-66346), (some ⟨(-2443), (-24693), (-18533), (-7160)⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-304), (-66346), (some ⟨(-2443), (-24693), (-18533), (-7160)⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrlll : Staircase := (.node (.node (.node .empty ⟨(-238), 11154, (some ⟨(-35606), 16177, (-53937), 12967⟩)⟩ .empty) ⟨(-236), 15834, (some ⟨(-36997), 16562, (-56194), 15224⟩)⟩ .empty) ⟨(-234), 20687, (some ⟨(-39376), 18494, (-57764), 16794⟩)⟩ (.node (.node .empty ⟨(-232), 25824, (some ⟨(-41025), 19113, (-60148), 19178⟩)⟩ .empty) ⟨(-231), 28483, (some ⟨(-41824), 19341, (-61435), 20465⟩)⟩ .empty))
private theorem g2llrlll_ok : g2llrlll.pass checker2 = true := by decide +kernel
def g2llrllr : Staircase := (.node (.node (.node .empty ⟨(-229), 33163, (some ⟨(-74927), 39434, (-40970), 0⟩)⟩ .empty) ⟨(-228), 35448, (some ⟨(-77233), 40293, (-40970), 0⟩)⟩ .empty) ⟨(-227), 37746, (some ⟨(-79549), 41137, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-226), 40058, (some ⟨(-81874), 41965, (-40970), 0⟩)⟩ .empty) ⟨(-225), 42368, (some ⟨(-83821), 44200, (-40970), 0⟩)⟩ .empty))
private theorem g2llrllr_ok : g2llrllr.pass checker2 = true := by decide +kernel
def g2llrll : Staircase := .node g2llrlll ⟨(-230), 31154, (some ⟨(-43671), 21399, (-61774), 20804⟩)⟩ g2llrllr
private theorem g2llrll_point : checker2 ⟨(-230), 31154, (some ⟨(-43671), 21399, (-61774), 20804⟩)⟩ = true := by decide +kernel
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrll_point,g2llrlll_ok⟩,g2llrllr_ok⟩
def g2llrlrl : Staircase := (.node (.node (.node .empty ⟨(-223), 47044, (some ⟨(-88556), 45834, (-40970), 0⟩)⟩ .empty) ⟨(-222), 49401, (some ⟨(-90934), 46628, (-40970), 0⟩)⟩ .empty) ⟨(-221), 51772, (some ⟨(-93319), 47408, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-220), 53989, (some ⟨(-116637), 59588, (-23340), (-17630)⟩)⟩ .empty) ⟨(-219), 56032, (some ⟨(-118714), 60542, (-23241), (-17729)⟩)⟩ .empty))
private theorem g2llrlrl_ok : g2llrlrl.pass checker2 = true := by decide +kernel
def g2llrlrr : Staircase := (.node (.node (.node .empty ⟨(-217), 60164, (some ⟨(-122635), 61813, (-23348), (-17622)⟩)⟩ .empty) ⟨(-216), 62275, (some ⟨(-125127), 64270, (-22762), (-18208)⟩)⟩ .empty) ⟨(-215), 64366, (some ⟨(-127273), 65289, (-22660), (-18310)⟩)⟩ (.node (.node .empty ⟨(-214), 66470, (some ⟨(-129361), 66014, (-22656), (-18314)⟩)⟩ .empty) ⟨(-213), 68572, (some ⟨(-131536), 67154, (-22539), (-18431)⟩)⟩ .empty))
private theorem g2llrlrr_ok : g2llrlrr.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := .node g2llrlrl ⟨(-218), 58101, (some ⟨(-120769), 61494, (-23172), (-17798)⟩)⟩ g2llrlrr
private theorem g2llrlr_point : checker2 ⟨(-218), 58101, (some ⟨(-120769), 61494, (-23172), (-17798)⟩)⟩ = true := by decide +kernel
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrlr_point,g2llrlrl_ok⟩,g2llrlrr_ok⟩
def g2llrl : Staircase := .node g2llrll ⟨(-224), 44700, (some ⟨(-86185), 45024, (-40970), 0⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-224), 44700, (some ⟨(-86185), 45024, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrll : Staircase := (.node (.node (.node .empty ⟨(-211), 72691, (some ⟨(-152817), 79144, (-7886), (-33084)⟩)⟩ .empty) ⟨(-210), 74565, (some ⟨(-154641), 79302, (-7957), (-33013)⟩)⟩ .empty) ⟨(-209), 76482, (some ⟨(-156759), 80885, (-7617), (-33353)⟩)⟩ (.node (.node .empty ⟨(-208), 78385, (some ⟨(-158597), 80968, (-7707), (-33263)⟩)⟩ .empty) ⟨(-207), 80304, (some ⟨(-160578), 81678, (-7612), (-33358)⟩)⟩ .empty))
private theorem g2llrrll_ok : g2llrrll.pass checker2 = true := by decide +kernel
def g2llrrlr : Staircase := (.node (.node (.node .empty ⟨(-205), 84153, (some ⟨(-164680), 83486, (-7297), (-33673)⟩)⟩ .empty) ⟨(-204), 86170, (some ⟨(-166972), 85263, (-6865), (-34105)⟩)⟩ .empty) ⟨(-203), 88152, (some ⟨(-168879), 85334, (-6950), (-34020)⟩)⟩ (.node (.node .empty ⟨(-202), 90228, (some ⟨(-171367), 87686, (-6320), (-34650)⟩)⟩ .empty) ⟨(-201), 92244, (some ⟨(-173407), 88116, (-6284), (-34686)⟩)⟩ .empty))
private theorem g2llrrlr_ok : g2llrrlr.pass checker2 = true := by decide +kernel
def g2llrrl : Staircase := .node g2llrrll ⟨(-206), 82230, (some ⟨(-162605), 82517, (-7477), (-33493)⟩)⟩ g2llrrlr
private theorem g2llrrl_point : checker2 ⟨(-206), 82230, (some ⟨(-162605), 82517, (-7477), (-33493)⟩)⟩ = true := by decide +kernel
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrl_point,g2llrrll_ok⟩,g2llrrlr_ok⟩
def g2llrrrl : Staircase := (.node (.node (.node .empty ⟨(-199), 96319, (some ⟨(-177571), 89158, (-6148), (-34822)⟩)⟩ .empty) ⟨(-198), 98359, (some ⟨(-179896), 90456, (-5819), (-35151)⟩)⟩ .empty) ⟨(-197), 100399, (some ⟨(-182182), 91528, (-5556), (-35414)⟩)⟩ (.node (.node .empty ⟨(-196), 102472, (some ⟨(-184313), 92002, (-5488), (-35482)⟩)⟩ .empty) ⟨(-195), 104461, (some ⟨(-186851), 93775, (-4970), (-36000)⟩)⟩ .empty))
private theorem g2llrrrl_ok : g2llrrrl.pass checker2 = true := by decide +kernel
def g2llrrrr : Staircase := (.node (.node (.node .empty ⟨(-193), 108581, (some ⟨(-191757), 96430, (-4202), (-36768)⟩)⟩ .empty) ⟨(-192), 110732, (some ⟨(-193837), 96468, (-4262), (-36708)⟩)⟩ .empty) ⟨(-191), 112937, (some ⟨(-196686), 98844, (-3474), (-37496)⟩)⟩ (.node .empty ⟨(-190), 115129, (some ⟨(-198980), 99405, (-3330), (-37640)⟩)⟩ .empty))
private theorem g2llrrrr_ok : g2llrrrr.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := .node g2llrrrl ⟨(-194), 106457, (some ⟨(-189339), 95263, (-4536), (-36434)⟩)⟩ g2llrrrr
private theorem g2llrrr_point : checker2 ⟨(-194), 106457, (some ⟨(-189339), 95263, (-4536), (-36434)⟩)⟩ = true := by decide +kernel
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrr_point,g2llrrrl_ok⟩,g2llrrrr_ok⟩
def g2llrr : Staircase := .node g2llrrl ⟨(-200), 94275, (some ⟨(-175604), 89099, (-6069), (-34901)⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-200), 94275, (some ⟨(-175604), 89099, (-6069), (-34901)⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-212), 70663, (some ⟨(-142154), 72294, (-15408), (-25562)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-212), 70663, (some ⟨(-142154), 72294, (-15408), (-25562)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-240), 6717, (some ⟨(-33356), 14341, (-52533), 11563⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-240), 6717, (some ⟨(-33356), 14341, (-52533), 11563⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrllll : Staircase := (.node (.node (.node .empty ⟨(-188), 119537, (some ⟨(-203835), 101185, (-2776), (-38194)⟩)⟩ .empty) ⟨(-187), 121712, (some ⟨(-206657), 103130, (-2082), (-38888)⟩)⟩ .empty) ⟨(-186), 123892, (some ⟨(-209228), 104263, (-1681), (-39289)⟩)⟩ (.node (.node .empty ⟨(-185), 126114, (some ⟨(-211920), 105672, (-1159), (-39811)⟩)⟩ .empty) ⟨(-184), 128393, (some ⟨(-214418), 106454, (-869), (-40101)⟩)⟩ .empty))
private theorem g2lrllll_ok : g2lrllll.pass checker2 = true := by decide +kernel
def g2lrlllr : Staircase := (.node (.node (.node .empty ⟨(-182), 132956, (some ⟨(-219697), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-181), 135256, (some ⟨(-221960), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-180), 137580, (some ⟨(-224224), 108646, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-179), 139927, (some ⟨(-226487), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-178), 142299, (some ⟨(-228751), 108646, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlllr_ok : g2lrlllr.pass checker2 = true := by decide +kernel
def g2lrlll : Staircase := .node g2lrllll ⟨(-183), 130671, (some ⟨(-216818), 106923, (-695), (-40275)⟩)⟩ g2lrlllr
private theorem g2lrlll_point : checker2 ⟨(-183), 130671, (some ⟨(-216818), 106923, (-695), (-40275)⟩)⟩ = true := by decide +kernel
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlll_point,g2lrllll_ok⟩,g2lrlllr_ok⟩
def g2lrllrl : Staircase := (.node (.node (.node .empty ⟨(-176), 147112, (some ⟨(-233278), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-175), 149553, (some ⟨(-235541), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-174), 152019, (some ⟨(-237805), 108646, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-173), 154507, (some ⟨(-240068), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-172), 157019, (some ⟨(-242331), 108646, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllrl_ok : g2lrllrl.pass checker2 = true := by decide +kernel
def g2lrllrr : Staircase := (.node (.node (.node .empty ⟨(-170), 162115, (some ⟨(-246858), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-169), 164699, (some ⟨(-249122), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-168), 167305, (some ⟨(-251385), 108646, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-167), 169936, (some ⟨(-253649), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-166), 172590, (some ⟨(-255912), 108646, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllrr_ok : g2lrllrr.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := .node g2lrllrl ⟨(-171), 159556, (some ⟨(-244595), 108646, 0, (-40970)⟩)⟩ g2lrllrr
private theorem g2lrllr_point : checker2 ⟨(-171), 159556, (some ⟨(-244595), 108646, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrllr_point,g2lrllrl_ok⟩,g2lrllrr_ok⟩
def g2lrll : Staircase := .node g2lrlll ⟨(-177), 144693, (some ⟨(-231014), 108646, 0, (-40970)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-177), 144693, (some ⟨(-231014), 108646, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrll : Staircase := (.node (.node (.node .empty ⟨(-164), 177969, (some ⟨(-260439), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-163), 180694, (some ⟨(-262703), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-162), 183442, (some ⟨(-264966), 108646, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-161), 186214, (some ⟨(-267230), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-160), 189009, (some ⟨(-269493), 108646, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrll_ok : g2lrlrll.pass checker2 = true := by decide +kernel
def g2lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-158), 194671, (some ⟨(-274020), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-157), 197536, (some ⟨(-276283), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-156), 200427, (some ⟨(-278547), 108646, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-155), 203340, (some ⟨(-280810), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-154), 206277, (some ⟨(-283074), 108646, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrlr_ok : g2lrlrlr.pass checker2 = true := by decide +kernel
def g2lrlrl : Staircase := .node g2lrlrll ⟨(-159), 191828, (some ⟨(-271756), 108646, 0, (-40970)⟩)⟩ g2lrlrlr
private theorem g2lrlrl_point : checker2 ⟨(-159), 191828, (some ⟨(-271756), 108646, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrl_point,g2lrlrll_ok⟩,g2lrlrlr_ok⟩
def g2lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-152), 212222, (some ⟨(-287601), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-151), 215229, (some ⟨(-289864), 108646, 0, (-40970)⟩)⟩ .empty) ⟨(-150), 218255, (some ⟨(-291785), 107916, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-149), 221307, (some ⟨(-294034), 107916, 0, (-40970)⟩)⟩ .empty) ⟨(-148), 224382, (some ⟨(-296282), 107916, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrrl_ok : g2lrlrrl.pass checker2 = true := by decide +kernel
def g2lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-146), 230588, (some ⟨(-300316), 107069, 0, (-40970)⟩)⟩ .empty) ⟨(-145), 233562, (some ⟨(-301181), 19303, 21899, (-19071)⟩)⟩ .empty) ⟨(-144), 235854, (some ⟨(-302709), 16765, 22535, (-18435)⟩)⟩ (.node .empty ⟨(-143), 238108, (some ⟨(-304914), 13653, 23624, (-17346)⟩)⟩ .empty))
private theorem g2lrlrrr_ok : g2lrlrrr.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := .node g2lrlrrl ⟨(-147), 227478, (some ⟨(-298265), 107406, 0, (-40970)⟩)⟩ g2lrlrrr
private theorem g2lrlrr_point : checker2 ⟨(-147), 227478, (some ⟨(-298265), 107406, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrr_point,g2lrlrrl_ok⟩,g2lrlrrr_ok⟩
def g2lrlr : Staircase := .node g2lrlrl ⟨(-153), 209237, (some ⟨(-285337), 108646, 0, (-40970)⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-153), 209237, (some ⟨(-285337), 108646, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-165), 175268, (some ⟨(-258176), 108646, 0, (-40970)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-165), 175268, (some ⟨(-258176), 108646, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrlll : Staircase := (.node (.node (.node .empty ⟨(-141), 242643, (some ⟨(-308162), 10994, 24389, (-16581)⟩)⟩ .empty) ⟨(-140), 244883, (some ⟨(-309586), 10192, 24553, (-16417)⟩)⟩ .empty) ⟨(-139), 247060, (some ⟨(-311616), 0, 27393, (-13577)⟩)⟩ (.node (.node .empty ⟨(-138), 249016, (some ⟨(-309865), (-46032), 36351, (-783)⟩)⟩ .empty) ⟨(-137), 250648, (some ⟨(-310962), (-48620), 36918, 0⟩)⟩ .empty))
private theorem g2lrrlll_ok : g2lrrlll.pass checker2 = true := by decide +kernel
def g2lrrllr : Staircase := (.node (.node (.node .empty ⟨(-135), 254170, (some ⟨(-309034), (-54198), 36453, 0⟩)⟩ .empty) ⟨(-134), 255864, (some ⟨(-308610), (-56118), 36293, 0⟩)⟩ .empty) ⟨(-133), 257507, (some ⟨(-309199), (-56719), 36243, 0⟩)⟩ (.node (.node .empty ⟨(-132), 259143, (some ⟨(-309783), (-57326), 36193, 1⟩)⟩ .empty) ⟨(-131), 260850, (some ⟨(-310358), (-57937), 36142, 1⟩)⟩ .empty))
private theorem g2lrrllr_ok : g2lrrllr.pass checker2 = true := by decide +kernel
def g2lrrll : Staircase := .node g2lrrlll ⟨(-136), 252466, (some ⟨(-309321), (-52387), 36604, 0⟩)⟩ g2lrrllr
private theorem g2lrrll_point : checker2 ⟨(-136), 252466, (some ⟨(-309321), (-52387), 36604, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrll_point,g2lrrlll_ok⟩,g2lrrllr_ok⟩
def g2lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-129), 264336, (some ⟨(-311478), (-59174), 36039, 1⟩)⟩ .empty) ⟨(-128), 266086, (some ⟨(-312026), (-59801), 35987, 1⟩)⟩ .empty) ⟨(-127), 267830, (some ⟨(-312562), (-60431), 35934, 0⟩)⟩ (.node (.node .empty ⟨(-126), 269623, (some ⟨(-313093), (-61070), 35881, 1⟩)⟩ .empty) ⟨(-125), 271408, (some ⟨(-313613), (-61713), 35827, 0⟩)⟩ .empty))
private theorem g2lrrlrl_ok : g2lrrlrl.pass checker2 = true := by decide +kernel
def g2lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-123), 274976, (some ⟨(-314623), (-63011), 35719, 0⟩)⟩ .empty) ⟨(-122), 276791, (some ⟨(-315115), (-63669), 35664, 0⟩)⟩ .empty) ⟨(-121), 278598, (some ⟨(-315599), (-64333), 35609, 1⟩)⟩ (.node .empty ⟨(-120), 280423, (some ⟨(-315285), (-65338), 35240, 0⟩)⟩ .empty))
private theorem g2lrrlrr_ok : g2lrrlrr.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := .node g2lrrlrl ⟨(-124), 273175, (some ⟨(-314121), (-62359), 35773, 0⟩)⟩ g2lrrlrr
private theorem g2lrrlr_point : checker2 ⟨(-124), 273175, (some ⟨(-314121), (-62359), 35773, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrlr_point,g2lrrlrl_ok⟩,g2lrrlrr_ok⟩
def g2lrrl : Staircase := .node g2lrrll ⟨(-130), 262574, (some ⟨(-310920), (-58552), 36091, 1⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-130), 262574, (some ⟨(-310920), (-58552), 36091, 1⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrll : Staircase := (.node (.node (.node .empty ⟨(-118), 284082, (some ⟨(-314338), (-67414), 34401, 0⟩)⟩ .empty) ⟨(-117), 285926, (some ⟨(-313868), (-68417), 33993, 0⟩)⟩ .empty) ⟨(-116), 287808, (some ⟨(-314425), (-69031), 33987, 0⟩)⟩ (.node (.node .empty ⟨(-115), 289663, (some ⟨(-313385), (-71143), 33424, 524⟩)⟩ .empty) ⟨(-114), 291516, (some ⟨(-312186), (-77578), 33040, 3457⟩)⟩ .empty))
private theorem g2lrrrll_ok : g2lrrrll.pass checker2 = true := by decide +kernel
def g2lrrrlr : Staircase := (.node (.node (.node .empty ⟨(-112), 295034, (some ⟨(-304329), (-104300), 30690, 16372⟩)⟩ .empty) ⟨(-111), 296730, (some ⟨(-298871), (-122072), 28982, 25279⟩)⟩ .empty) ⟨(-110), 298322, (some ⟨(-291725), (-137589), 26370, 32803⟩)⟩ (.node (.node .empty ⟨(-109), 299893, (some ⟨(-291520), (-139974), 26073, 33961⟩)⟩ .empty) ⟨(-108), 301445, (some ⟨(-285967), (-155724), 23989, 42141⟩)⟩ .empty))
private theorem g2lrrrlr_ok : g2lrrrlr.pass checker2 = true := by decide +kernel
def g2lrrrl : Staircase := .node g2lrrrll ⟨(-113), 293316, (some ⟨(-304060), (-101769), 30728, 15215⟩)⟩ g2lrrrlr
private theorem g2lrrrl_point : checker2 ⟨(-113), 293316, (some ⟨(-304060), (-101769), 30728, 15215⟩)⟩ = true := by decide +kernel
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrl_point,g2lrrrll_ok⟩,g2lrrrlr_ok⟩
def g2lrrrrl : Staircase := (.node (.node (.node .empty ⟨(-105), 305866, (some ⟨(-279538), (-176390), 20842, 53231⟩)⟩ .empty) ⟨(-103), 308803, (some ⟨(-278078), (-183306), 19646, 57136⟩)⟩ .empty) ⟨(-101), 311879, (some ⟨(-273142), (-197763), 16976, 65346⟩)⟩ (.node (.node .empty ⟨(-99), 314935, (some ⟨(-268173), (-205450), 14062, 69626⟩)⟩ .empty) ⟨(-96), 319449, (some ⟨(-263219), (-219779), 10558, 78494⟩)⟩ .empty))
private theorem g2lrrrrl_ok : g2lrrrrl.pass checker2 = true := by decide +kernel
def g2lrrrrr : Staircase := (.node (.node (.node .empty ⟨(-90), 329043, (some ⟨(-252507), (-241176), 2339, 92840⟩)⟩ .empty) ⟨(-87), 333888, (some ⟨(-251504), (-247709), 0, 98015⟩)⟩ .empty) ⟨(-84), 338049, (some ⟨(-254871), (-246687), 0, 98160⟩)⟩ (.node .empty ⟨(-81), 343148, (some ⟨(-258327), (-248662), 0, 100062⟩)⟩ .empty))
private theorem g2lrrrrr_ok : g2lrrrrr.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := .node g2lrrrrl ⟨(-93), 324122, (some ⟨(-256653), (-230736), 6046, 85519⟩)⟩ g2lrrrrr
private theorem g2lrrrr_point : checker2 ⟨(-93), 324122, (some ⟨(-256653), (-230736), 6046, 85519⟩)⟩ = true := by decide +kernel
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrr_point,g2lrrrrl_ok⟩,g2lrrrrr_ok⟩
def g2lrrr : Staircase := .node g2lrrrl ⟨(-107), 302925, (some ⟨(-280334), (-171077), 21740, 50282⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-107), 302925, (some ⟨(-280334), (-171077), 21740, 50282⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-119), 282250, (some ⟨(-314774), (-66403), 34802, 0⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-119), 282250, (some ⟨(-314774), (-66403), 34802, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-142), 240367, (some ⟨(-306448), 11964, 24057, (-16913)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-142), 240367, (some ⟨(-306448), 11964, 24057, (-16913)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-189), 117332, (some ⟨(-201354), 100163, (-3107), (-37863)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-189), 117332, (some ⟨(-201354), 100163, (-3107), (-37863)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlllll : Staircase := (.node (.node (.node .empty ⟨(-75), 355375, (some ⟨(-263891), (-244233), 0, 97204⟩)⟩ .empty) ⟨(-72), 361952, (some ⟨(-266043), (-240081), 0, 93946⟩)⟩ .empty) ⟨(-69), 368812, (some ⟨(-268529), (-241281), 0, 94221⟩)⟩ (.node (.node .empty ⟨(-66), 375928, (some ⟨(-269781), (-236163), 0, 89671⟩)⟩ .empty) ⟨(-64), 380755, (some ⟨(-270595), (-234317), 0, 87627⟩)⟩ .empty))
private theorem g2rlllll_ok : g2rlllll.pass checker2 = true := by decide +kernel
def g2rllllr : Staircase := (.node (.node (.node .empty ⟨(-60), 390629, (some ⟨(-271958), (-232735), 0, 84716⟩)⟩ .empty) ⟨(-58), 395628, (some ⟨(-272159), (-231006), 0, 82460⟩)⟩ .empty) ⟨(-56), 400709, (some ⟨(-270387), (-220291), 0, 73952⟩)⟩ (.node (.node .empty ⟨(-54), 405948, (some ⟨(-269874), (-218343), 0, 71343⟩)⟩ .empty) ⟨(-53), 408563, (some ⟨(-269547), (-217498), 0, 70110⟩)⟩ .empty))
private theorem g2rllllr_ok : g2rllllr.pass checker2 = true := by decide +kernel
def g2rllll : Staircase := .node g2rlllll ⟨(-62), 385675, (some ⟨(-271420), (-233827), 0, 86434⟩)⟩ g2rllllr
private theorem g2rllll_point : checker2 ⟨(-62), 385675, (some ⟨(-271420), (-233827), 0, 86434⟩)⟩ = true := by decide +kernel
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllll_point,g2rlllll_ok⟩,g2rllllr_ok⟩
def g2rlllrl : Staircase := (.node (.node (.node .empty ⟨(-51), 413798, (some ⟨(-268772), (-216026), 0, 67768⟩)⟩ .empty) ⟨(-50), 416405, (some ⟨(-268315), (-215402), 0, 66659⟩)⟩ .empty) ⟨(-49), 419010, (some ⟨(-267812), (-214849), 0, 65587⟩)⟩ (.node (.node .empty ⟨(-48), 421603, (some ⟨(-267264), (-214361), 0, 64552⟩)⟩ .empty) ⟨(-47), 424195, (some ⟨(-266152), (-211552), 0, 62053⟩)⟩ .empty))
private theorem g2rlllrl_ok : g2rlllrl.pass checker2 = true := by decide +kernel
def g2rlllrr : Staircase := (.node (.node (.node .empty ⟨(-45), 429340, (some ⟨(-264829), (-210927), 0, 60195⟩)⟩ .empty) ⟨(-44), 431895, (some ⟨(-264095), (-210705), 0, 59312⟩)⟩ .empty) ⟨(-43), 434441, (some ⟨(-263325), (-210528), 0, 58456⟩)⟩ (.node (.node .empty ⟨(-42), 436978, (some ⟨(-262506), (-210408), 0, 57627⟩)⟩ .empty) ⟨(-41), 439449, (some ⟨(-261112), (-208043), 0, 55453⟩)⟩ .empty))
private theorem g2rlllrr_ok : g2rlllrr.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := .node g2rlllrl ⟨(-46), 426765, (some ⟨(-265976), (-213358), 0, 62445⟩)⟩ g2rlllrr
private theorem g2rlllr_point : checker2 ⟨(-46), 426765, (some ⟨(-265976), (-213358), 0, 62445⟩)⟩ = true := by decide +kernel
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlllr_point,g2rlllrl_ok⟩,g2rlllrr_ok⟩
def g2rlll : Staircase := .node g2rllll ⟨(-52), 411188, (some ⟨(-269189), (-216717), 0, 68916⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-52), 411188, (some ⟨(-269189), (-216717), 0, 68916⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrll : Staircase := (.node (.node (.node .empty ⟨(-39), 444442, (some ⟨(-259252), (-208072), 0, 53958⟩)⟩ .empty) ⟨(-38), 446921, (some ⟨(-258256), (-208154), 0, 53244⟩)⟩ .empty) ⟨(-37), 449377, (some ⟨(-256510), (-205200), 0, 50781⟩)⟩ (.node (.node .empty ⟨(-36), 451809, (some ⟨(-255417), (-205385), 0, 50131⟩)⟩ .empty) ⟨(-35), 454238, (some ⟨(-254295), (-205595), 0, 49496⟩)⟩ .empty))
private theorem g2rllrll_ok : g2rllrll.pass checker2 = true := by decide +kernel
def g2rllrlr : Staircase := (.node (.node (.node .empty ⟨(-33), 459067, (some ⟨(-251473), (-203794), 0, 47007⟩)⟩ .empty) ⟨(-32), 461525, (some ⟨(-249880), (-202035), 0, 45326⟩)⟩ .empty) ⟨(-31), 463952, (some ⟨(-248689), (-202326), 0, 44770⟩)⟩ (.node (.node .empty ⟨(-30), 466324, (some ⟨(-246822), (-199849), 0, 42728⟩)⟩ .empty) ⟨(-29), 468693, (some ⟨(-245532), (-200225), 0, 42220⟩)⟩ .empty))
private theorem g2rllrlr_ok : g2rllrlr.pass checker2 = true := by decide +kernel
def g2rllrl : Staircase := .node g2rllrll ⟨(-34), 456615, (some ⟨(-252603), (-203562), 0, 47605⟩)⟩ g2rllrlr
private theorem g2rllrl_point : checker2 ⟨(-34), 456615, (some ⟨(-252603), (-203562), 0, 47605⟩)⟩ = true := by decide +kernel
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrl_point,g2rllrll_ok⟩,g2rllrlr_ok⟩
def g2rllrrl : Staircase := (.node (.node (.node .empty ⟨(-27), 473344, (some ⟨(-242357), (-199044), 0, 40188⟩)⟩ .empty) ⟨(-26), 475626, (some ⟨(-240916), (-199534), 0, 39735⟩)⟩ .empty) ⟨(-25), 477865, (some ⟨(-238806), (-197000), 0, 37746⟩)⟩ (.node (.node .empty ⟨(-24), 480128, (some ⟨(-236976), (-195793), 0, 36460⟩)⟩ .empty) ⟨(-23), 482359, (some ⟨(-234823), (-193048), 0, 34435⟩)⟩ .empty))
private theorem g2rllrrl_ok : g2rllrrl.pass checker2 = true := by decide +kernel
def g2rllrrr : Staircase := (.node (.node (.node .empty ⟨(-21), 487040, (some ⟨(-230208), (-185987), 0, 29753⟩)⟩ .empty) ⟨(-20), 489320, (some ⟨(-227895), (-182389), 0, 27456⟩)⟩ .empty) ⟨(-19), 491542, (some ⟨(-226000), (-180794), 0, 26139⟩)⟩ (.node .empty ⟨(-18), 493725, (some ⟨(-224149), (-179519), 0, 24989⟩)⟩ .empty))
private theorem g2rllrrr_ok : g2rllrrr.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := .node g2rllrrl ⟨(-22), 484704, (some ⟨(-232588), (-189872), 0, 32242⟩)⟩ g2rllrrr
private theorem g2rllrr_point : checker2 ⟨(-22), 484704, (some ⟨(-232588), (-189872), 0, 32242⟩)⟩ = true := by decide +kernel
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrr_point,g2rllrrl_ok⟩,g2rllrrr_ok⟩
def g2rllr : Staircase := .node g2rllrl ⟨(-28), 471036, (some ⟨(-243745), (-198591), 0, 40655⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-28), 471036, (some ⟨(-243745), (-198591), 0, 40655⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-40), 441959, (some ⟨(-260210), (-208029), 0, 54692⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-40), 441959, (some ⟨(-260210), (-208029), 0, 54692⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrlll : Staircase := (.node (.node (.node .empty ⟨(-16), 497994, (some ⟨(-220577), (-178118), 0, 23249⟩)⟩ .empty) ⟨(-15), 500085, (some ⟨(-218674), (-177059), 0, 22232⟩)⟩ .empty) ⟨(-14), 502138, (some ⟨(-217042), (-177688), 0, 21972⟩)⟩ (.node (.node .empty ⟨(-13), 503990, (some ⟨(-224284), (-170150), 9126, 10477⟩)⟩ .empty) ⟨(-12), 505868, (some ⟨(-221506), (-169428), 8568, 10076⟩)⟩ .empty))
private theorem g2rlrlll_ok : g2rlrlll.pass checker2 = true := by decide +kernel
def g2rlrllr : Staircase := (.node (.node (.node .empty ⟨(-10), 509618, (some ⟨(-216187), (-169845), 7381, 10176⟩)⟩ .empty) ⟨(-9), 511455, (some ⟨(-213446), (-169034), 6846, 9767⟩)⟩ .empty) ⟨(-8), 513306, (some ⟨(-210730), (-168231), 6320, 9372⟩)⟩ (.node (.node .empty ⟨(-7), 515106, (some ⟨(-208038), (-167435), 5804, 8991⟩)⟩ .empty) ⟨(-6), 516922, (some ⟨(-205368), (-166554), 5305, 8578⟩)⟩ .empty))
private theorem g2rlrllr_ok : g2rlrllr.pass checker2 = true := by decide +kernel
def g2rlrll : Staircase := .node g2rlrlll ⟨(-11), 507744, (some ⟨(-218953), (-170664), 7926, 10600⟩)⟩ g2rlrllr
private theorem g2rlrll_point : checker2 ⟨(-11), 507744, (some ⟨(-218953), (-170664), 7926, 10600⟩)⟩ = true := by decide +kernel
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrll_point,g2rlrlll_ok⟩,g2rlrllr_ok⟩
def g2rlrlrl : Staircase := (.node (.node (.node .empty ⟨(-4), 520466, (some ⟨(-200093), (-163766), 4432, 7295⟩)⟩ .empty) ⟨(-3), 522267, (some ⟨(-197513), (-161972), 4057, 6476⟩)⟩ .empty) ⟨(-2), 524025, (some ⟨(-194968), (-161518), 3565, 6296⟩)⟩ (.node (.node .empty ⟨(-1), 525762, (some ⟨(-192453), (-160413), 3149, 5817⟩)⟩ .empty) ⟨0, 527494, (some ⟨(-189992), (-158685), 2815, 5049⟩)⟩ .empty))
private theorem g2rlrlrl_ok : g2rlrlrl.pass checker2 = true := by decide +kernel
def g2rlrlrr : Staircase := (.node (.node (.node .empty ⟨2, 530924, (some ⟨(-185153), (-156177), 2084, 3979⟩)⟩ .empty) ⟨3, 532594, (some ⟨(-182763), (-155249), 1697, 3607⟩)⟩ .empty) ⟨4, 534267, (some ⟨(-180467), (-153533), 1424, 2865⟩)⟩ (.node (.node .empty ⟨5, 535927, (some ⟨(-178162), (-152378), 1091, 2395⟩)⟩ .empty) ⟨6, 537576, (some ⟨(-175896), (-151175), 776, 1906⟩)⟩ .empty))
private theorem g2rlrlrr_ok : g2rlrlrr.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := .node g2rlrlrl ⟨1, 529204, (some ⟨(-187562), (-157270), 2462, 4435⟩)⟩ g2rlrlrr
private theorem g2rlrlr_point : checker2 ⟨1, 529204, (some ⟨(-187562), (-157270), 2462, 4435⟩)⟩ = true := by decide +kernel
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrlr_point,g2rlrlrl_ok⟩,g2rlrlrr_ok⟩
def g2rlrl : Staircase := .node g2rlrll ⟨(-5), 518713, (some ⟨(-202715), (-165291), 4849, 7994⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-5), 518713, (some ⟨(-202715), (-165291), 4849, 7994⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrll : Staircase := (.node (.node (.node .empty ⟨8, 540814, (some ⟨(-171477), (-148684), 194, 900⟩)⟩ .empty) ⟨9, 542413, (some ⟨(-169389), (-146941), 0, 163⟩)⟩ .empty) ⟨10, 544172, (some ⟨(-167156), (-146383), (-373), 0⟩)⟩ (.node (.node .empty ⟨11, 545997, (some ⟨(-164875), (-146148), (-801), 0⟩)⟩ .empty) ⟨12, 547795, (some ⟨(-162587), (-145893), (-1230), 0⟩)⟩ .empty))
private theorem g2rlrrll_ok : g2rlrrll.pass checker2 = true := by decide +kernel
def g2rlrrlr : Staircase := (.node (.node (.node .empty ⟨14, 551357, (some ⟨(-158048), (-145331), (-2083), 0⟩)⟩ .empty) ⟨15, 553120, (some ⟨(-155799), (-145024), (-2506), 0⟩)⟩ .empty) ⟨16, 554906, (some ⟨(-153563), (-144702), (-2928), 0⟩)⟩ (.node (.node .empty ⟨17, 556699, (some ⟨(-151341), (-144364), (-3346), 0⟩)⟩ .empty) ⟨18, 558483, (some ⟨(-149167), (-143874), (-3732), (-71)⟩)⟩ .empty))
private theorem g2rlrrlr_ok : g2rlrrlr.pass checker2 = true := by decide +kernel
def g2rlrrl : Staircase := .node g2rlrrll ⟨13, 549580, (some ⟨(-160312), (-145620), (-1658), 0⟩)⟩ g2rlrrlr
private theorem g2rlrrl_point : checker2 ⟨13, 549580, (some ⟨(-160312), (-145620), (-1658), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrl_point,g2rlrrll_ok⟩,g2rlrrlr_ok⟩
def g2rlrrrl : Staircase := (.node (.node (.node .empty ⟨20, 561861, (some ⟨(-145552), (-140170), (-3862), (-1623)⟩)⟩ .empty) ⟨21, 563511, (some ⟨(-143801), (-138389), (-3919), (-2362)⟩)⟩ .empty) ⟨22, 565129, (some ⟨(-142086), (-136655), (-3970), (-3078)⟩)⟩ (.node (.node .empty ⟨23, 566791, (some ⟨(-140323), (-135254), (-4085), (-3623)⟩)⟩ .empty) ⟨24, 568484, (some ⟨(-138675), (-133599), (-4127), (-4299)⟩)⟩ .empty))
private theorem g2rlrrrl_ok : g2rlrrrl.pass checker2 = true := by decide +kernel
def g2rlrrrr : Staircase := (.node (.node (.node .empty ⟨26, 571483, (some ⟨(-135301), (-130957), (-4332), (-5308)⟩)⟩ .empty) ⟨27, 573078, (some ⟨(-133746), (-129410), (-4360), (-5933)⟩)⟩ .empty) ⟨28, 574562, (some ⟨(-132130), (-128164), (-4452), (-6402)⟩)⟩ (.node .empty ⟨29, 576168, (some ⟨(-130541), (-126939), (-4539), (-6861)⟩)⟩ .empty))
private theorem g2rlrrrr_ok : g2rlrrrr.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := .node g2rlrrrl ⟨25, 570044, (some ⟨(-137061), (-131985), (-4164), (-4955)⟩)⟩ g2rlrrrr
private theorem g2rlrrr_point : checker2 ⟨25, 570044, (some ⟨(-137061), (-131985), (-4164), (-4955)⟩)⟩ = true := by decide +kernel
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrr_point,g2rlrrrl_ok⟩,g2rlrrrr_ok⟩
def g2rlrr : Staircase := .node g2rlrrl ⟨19, 560229, (some ⟨(-147340), (-141997), (-3800), (-860)⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨19, 560229, (some ⟨(-147340), (-141997), (-3800), (-860)⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨7, 539205, (some ⟨(-173666), (-149954), 475, 1413⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨7, 539205, (some ⟨(-173666), (-149954), 475, 1413⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-17), 495880, (some ⟨(-222129), (-177532), 0, 23530⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-17), 495880, (some ⟨(-222129), (-177532), 0, 23530⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrllll : Staircase := (.node (.node (.node .empty ⟨31, 579341, (some ⟨(-127438), (-124568), (-4701), (-7743)⟩)⟩ .empty) ⟨32, 580854, (some ⟨(-125826), (-123660), (-4843), (-8041)⟩)⟩ .empty) ⟨33, 582241, (some ⟨(-124334), (-122530), (-4915), (-8456)⟩)⟩ (.node (.node .empty ⟨34, 583585, (some ⟨(-122765), (-121656), (-5049), (-8738)⟩)⟩ .empty) ⟨35, 584918, (some ⟨(-121319), (-120563), (-5114), (-9138)⟩)⟩ .empty))
private theorem g2rrllll_ok : g2rrllll.pass checker2 = true := by decide +kernel
def g2rrlllr : Staircase := (.node (.node (.node .empty ⟨37, 587783, (some ⟨(-118282), (-118891), (-5366), (-9667)⟩)⟩ .empty) ⟨38, 589201, (some ⟨(-116791), (-118075), (-5488), (-9923)⟩)⟩ .empty) ⟨39, 590530, (some ⟨(-115319), (-117273), (-5607), (-10172)⟩)⟩ (.node (.node .empty ⟨40, 591775, (some ⟨(-113864), (-116483), (-5723), (-10415)⟩)⟩ .empty) ⟨41, 593000, (some ⟨(-112427), (-115707), (-5836), (-10653)⟩)⟩ .empty))
private theorem g2rrlllr_ok : g2rrlllr.pass checker2 = true := by decide +kernel
def g2rrlll : Staircase := .node g2rrllll ⟨36, 586389, (some ⟨(-119791), (-119720), (-5242), (-9406)⟩)⟩ g2rrlllr
private theorem g2rrlll_point : checker2 ⟨36, 586389, (some ⟨(-119791), (-119720), (-5242), (-9406)⟩)⟩ = true := by decide +kernel
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlll_point,g2rrllll_ok⟩,g2rrlllr_ok⟩
def g2rrllrl : Staircase := (.node (.node (.node .empty ⟨43, 595688, (some ⟨(-109603), (-114192), (-6056), (-11111)⟩)⟩ .empty) ⟨44, 596818, (some ⟨(-115588), (-121543), (-660), (-3148)⟩)⟩ .empty) ⟨45, 597979, (some ⟨(-115292), (-123064), 0, (-1486)⟩)⟩ (.node (.node .empty ⟨46, 599111, (some ⟨(-114150), (-123720), 0, (-736)⟩)⟩ .empty) ⟨47, 600221, (some ⟨(-113040), (-124359), 0, 0⟩)⟩ .empty))
private theorem g2rrllrl_ok : g2rrllrl.pass checker2 = true := by decide +kernel
def g2rrllrr : Staircase := (.node (.node (.node .empty ⟨49, 602399, (some ⟨(-111011), (-123656), 0, 0⟩)⟩ .empty) ⟨50, 603466, (some ⟨(-110024), (-123322), 0, 0⟩)⟩ .empty) ⟨51, 604518, (some ⟨(-109055), (-123000), 0, 0⟩)⟩ (.node (.node .empty ⟨52, 605556, (some ⟨(-108104), (-122691), 0, 0⟩)⟩ .empty) ⟨53, 606581, (some ⟨(-107171), (-122393), 0, 0⟩)⟩ .empty))
private theorem g2rrllrr_ok : g2rrllrr.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := .node g2rrllrl ⟨48, 601318, (some ⟨(-112016), (-124001), 0, 0⟩)⟩ g2rrllrr
private theorem g2rrllr_point : checker2 ⟨48, 601318, (some ⟨(-112016), (-124001), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrllr_point,g2rrllrl_ok⟩,g2rrllrr_ok⟩
def g2rrll : Staircase := .node g2rrlll ⟨42, 594378, (some ⟨(-111006), (-114943), (-5948), (-10885)⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨42, 594378, (some ⟨(-111006), (-114943), (-5948), (-10885)⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrll : Staircase := (.node (.node (.node .empty ⟨55, 608608, (some ⟨(-105337), (-121822), 0, 0⟩)⟩ .empty) ⟨56, 609603, (some ⟨(-104444), (-121554), 0, 0⟩)⟩ .empty) ⟨57, 610586, (some ⟨(-103569), (-121299), 0, 0⟩)⟩ (.node (.node .empty ⟨58, 611559, (some ⟨(-102709), (-121055), 0, 0⟩)⟩ .empty) ⟨59, 612521, (some ⟨(-101864), (-120824), 0, 0⟩)⟩ .empty))
private theorem g2rrlrll_ok : g2rrlrll.pass checker2 = true := by decide +kernel
def g2rrlrlr : Staircase := (.node (.node (.node .empty ⟨63, 616276, (some ⟨(-98636), (-120015), 0, 0⟩)⟩ .empty) ⟨65, 618106, (some ⟨(-97107), (-119681), 0, 0⟩)⟩ .empty) ⟨67, 619912, (some ⟨(-95626), (-119391), 0, 0⟩)⟩ (.node (.node .empty ⟨69, 621705, (some ⟨(-94184), (-119140), 0, 0⟩)⟩ .empty) ⟨71, 623405, (some ⟨(-92791), (-119011), 0, 0⟩)⟩ .empty))
private theorem g2rrlrlr_ok : g2rrlrlr.pass checker2 = true := by decide +kernel
def g2rrlrl : Staircase := .node g2rrlrll ⟨61, 614416, (some ⟨(-100221), (-120396), 0, 0⟩)⟩ g2rrlrlr
private theorem g2rrlrl_point : checker2 ⟨61, 614416, (some ⟨(-100221), (-120396), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrl_point,g2rrlrll_ok⟩,g2rrlrlr_ok⟩
def g2rrlrrl : Staircase := (.node (.node (.node .empty ⟨75, 626507, (some ⟨(-90308), (-124920), 0, 4113⟩)⟩ .empty) ⟨77, 628359, (some ⟨(-89112), (-126483), 0, 5100⟩)⟩ .empty) ⟨79, 630220, (some ⟨(-87978), (-128739), 0, 6539⟩)⟩ (.node (.node .empty ⟨81, 632265, (some ⟨(-86915), (-131273), 0, 8114⟩)⟩ .empty) ⟨83, 634465, (some ⟨(-85959), (-134723), 0, 10274⟩)⟩ .empty))
private theorem g2rrlrrl_ok : g2rrlrrl.pass checker2 = true := by decide +kernel
def g2rrlrrr : Staircase := (.node (.node (.node .empty ⟨87, 637885, (some ⟨(-78134), (-129720), (-2537), 6843⟩)⟩ .empty) ⟨89, 639738, (some ⟨(-74379), (-127568), (-3687), 5463⟩)⟩ .empty) ⟨91, 641689, (some ⟨(-70763), (-125540), (-4749), 4211⟩)⟩ (.node .empty ⟨93, 643642, (some ⟨(-68081), (-125407), (-5434), 4121⟩)⟩ .empty))
private theorem g2rrlrrr_ok : g2rrlrrr.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := .node g2rrlrrl ⟨85, 636146, (some ⟨(-82151), (-131635), (-1210), 8098⟩)⟩ g2rrlrrr
private theorem g2rrlrr_point : checker2 ⟨85, 636146, (some ⟨(-82151), (-131635), (-1210), 8098⟩)⟩ = true := by decide +kernel
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrr_point,g2rrlrrl_ok⟩,g2rrlrrr_ok⟩
def g2rrlr : Staircase := .node g2rrlrl ⟨73, 624990, (some ⟨(-91489), (-121734), 0, 1922⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨73, 624990, (some ⟨(-91489), (-121734), 0, 1922⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨54, 607600, (some ⟨(-106245), (-122102), 0, 0⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨54, 607600, (some ⟨(-106245), (-122102), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrlll : Staircase := (.node (.node (.node .empty ⟨97, 647526, (some ⟨(-61534), (-122214), (-7184), 2321⟩)⟩ .empty) ⟨99, 649458, (some ⟨(-57474), (-118396), (-8264), 238⟩)⟩ .empty) ⟨100, 650415, (some ⟨(-55881), (-117834), (-8683), 0⟩)⟩ (.node (.node .empty ⟨101, 651373, (some ⟨(-54783), (-117813), (-8892), 0⟩)⟩ .empty) ⟨102, 652323, (some ⟨(-53029), (-117533), (-9417), 0⟩)⟩ .empty))
private theorem g2rrrlll_ok : g2rrrlll.pass checker2 = true := by decide +kernel
def g2rrrllr : Staircase := (.node (.node (.node .empty ⟨104, 654220, (some ⟨(-50509), (-117330), (-9990), 0⟩)⟩ .empty) ⟨105, 655165, (some ⟨(-49066), (-117142), (-10365), 0⟩)⟩ .empty) ⟨106, 656108, (some ⟨(-47403), (-116842), (-10849), 0⟩)⟩ (.node (.node .empty ⟨107, 657048, (some ⟨(-45914), (-116606), (-11249), 0⟩)⟩ .empty) ⟨108, 657987, (some ⟨(-44495), (-116393), (-11614), 0⟩)⟩ .empty))
private theorem g2rrrllr_ok : g2rrrllr.pass checker2 = true := by decide +kernel
def g2rrrll : Staircase := .node g2rrrlll ⟨103, 653275, (some ⟨(-51934), (-117502), (-9624), 0⟩)⟩ g2rrrllr
private theorem g2rrrll_point : checker2 ⟨103, 653275, (some ⟨(-51934), (-117502), (-9624), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrll_point,g2rrrlll_ok⟩,g2rrrllr_ok⟩
def g2rrrlrl : Staircase := (.node (.node (.node .empty ⟨110, 659853, (some ⟨(-41664), (-115934), (-12342), 0⟩)⟩ .empty) ⟨111, 660781, (some ⟨(-40252), (-115688), (-12706), 0⟩)⟩ .empty) ⟨112, 661705, (some ⟨(-38846), (-115434), (-13068), 0⟩)⟩ (.node (.node .empty ⟨113, 662627, (some ⟨(-37770), (-115355), (-13262), 0⟩)⟩ .empty) ⟨114, 663544, (some ⟨(-36042), (-114895), (-13790), 0⟩)⟩ .empty))
private theorem g2rrrlrl_ok : g2rrrlrl.pass checker2 = true := by decide +kernel
def g2rrrlrr : Staircase := (.node (.node (.node .empty ⟨116, 665368, (some ⟨(-33580), (-114515), (-14340), 0⟩)⟩ .empty) ⟨117, 666274, (some ⟨(-32194), (-114217), (-14696), 0⟩)⟩ .empty) ⟨118, 667176, (some ⟨(-30811), (-113906), (-15053), 0⟩)⟩ (.node .empty ⟨119, 668074, (some ⟨(-29436), (-113588), (-15407), 0⟩)⟩ .empty))
private theorem g2rrrlrr_ok : g2rrrlrr.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := .node g2rrrlrl ⟨115, 664458, (some ⟨(-34973), (-114806), (-13981), 0⟩)⟩ g2rrrlrr
private theorem g2rrrlr_point : checker2 ⟨115, 664458, (some ⟨(-34973), (-114806), (-13981), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrlr_point,g2rrrlrl_ok⟩,g2rrrlrr_ok⟩
def g2rrrl : Staircase := .node g2rrrll ⟨109, 658921, (some ⟨(-43077), (-116167), (-11979), 0⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨109, 658921, (some ⟨(-43077), (-116167), (-11979), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrll : Staircase := (.node (.node (.node .empty ⟨121, 669858, (some ⟨(-26699), (-112921), (-16113), 0⟩)⟩ .empty) ⟨122, 670744, (some ⟨(-25340), (-112571), (-16465), 0⟩)⟩ .empty) ⟨123, 671624, (some ⟨(-23988), (-112214), (-16814), 0⟩)⟩ (.node (.node .empty ⟨125, 673374, (some ⟨(-21303), (-111470), (-17510), 0⟩)⟩ .empty) ⟨127, 675103, (some ⟨(-18647), (-110687), (-18200), 0⟩)⟩ .empty))
private theorem g2rrrrll_ok : g2rrrrll.pass checker2 = true := by decide +kernel
def g2rrrrlr : Staircase := (.node (.node (.node .empty ⟨131, 678505, (some ⟨(-13730), (-109285), (-19388), 0⟩)⟩ .empty) ⟨133, 680178, (some ⟨(-11167), (-108403), (-20060), 0⟩)⟩ .empty) ⟨135, 681818, (some ⟨(-8727), (-103613), (-20275), (-2144)⟩)⟩ (.node (.node .empty ⟨137, 683404, (some ⟨(-6725), (-99918), (-20323), (-3853)⟩)⟩ .empty) ⟨139, 684975, (some ⟨(-4684), (-100253), (-20818), (-3345)⟩)⟩ .empty))
private theorem g2rrrrlr_ok : g2rrrrlr.pass checker2 = true := by decide +kernel
def g2rrrrl : Staircase := .node g2rrrrll ⟨129, 676813, (some ⟨(-16327), (-110132), (-18710), 0⟩)⟩ g2rrrrlr
private theorem g2rrrrl_point : checker2 ⟨129, 676813, (some ⟨(-16327), (-110132), (-18710), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrl_point,g2rrrrll_ok⟩,g2rrrrlr_ok⟩
def g2rrrrrl : Staircase := (.node (.node (.node .empty ⟨143, 688108, (some ⟨(-847), (-100844), (-21633), (-2512)⟩)⟩ .empty) ⟨145, 689671, (some ⟨942, (-101100), (-21947), (-2192)⟩)⟩ .empty) ⟨147, 691230, (some ⟨3001, (-101495), (-22477), (-1639)⟩)⟩ (.node (.node .empty ⟨149, 692785, (some ⟨4790, (-101777), (-22799), (-1307)⟩)⟩ .empty) ⟨151, 694256, (some ⟨5342, (-94199), (-21234), (-4147)⟩)⟩ .empty))
private theorem g2rrrrrl_ok : g2rrrrrl.pass checker2 = true := by decide +kernel
def g2rrrrrr : Staircase := (.node (.node (.node .empty ⟨155, 697060, (some ⟨8325, (-93024), (-21414), (-4225)⟩)⟩ .empty) ⟨157, 698615, (some ⟨5315, (-64579), (-14798), (-15519)⟩)⟩ .empty) ⟨159, 699676, (some ⟨6076, (-62573), (-14473), (-16194)⟩)⟩ (.node .empty ⟨161, 700651, (some ⟨6824, (-60769), (-14191), (-16793)⟩)⟩ .empty))
private theorem g2rrrrrr_ok : g2rrrrrr.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := .node g2rrrrrl ⟨153, 695671, (some ⟨6846, (-93598), (-21322), (-4190)⟩)⟩ g2rrrrrr
private theorem g2rrrrr_point : checker2 ⟨153, 695671, (some ⟨6846, (-93598), (-21322), (-4190)⟩)⟩ = true := by decide +kernel
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrr_point,g2rrrrrl_ok⟩,g2rrrrrr_ok⟩
def g2rrrr : Staircase := .node g2rrrrl ⟨141, 686542, (some ⟨(-2639), (-100601), (-21321), (-2827)⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨141, 686542, (some ⟨(-2639), (-100601), (-21321), (-2827)⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨120, 668968, (some ⟨(-28064), (-113258), (-15761), 0⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨120, 668968, (some ⟨(-28064), (-113258), (-15761), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨95, 645586, (some ⟨(-64280), (-122667), (-6506), 2543⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨95, 645586, (some ⟨(-64280), (-122667), (-6506), 2543⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨30, 577824, (some ⟨(-128976), (-125743), (-4623), (-7307)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨30, 577824, (some ⟨(-128976), (-125743), (-4623), (-7307)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-78), 349128, (some ⟨(-261343), (-247553), 0, 99559⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-78), 349128, (some ⟨(-261343), (-247553), 0, 99559⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 10 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-545), (-135649), (some ⟨2861, (-19586), (-3214), (-26808)⟩)⟩ .empty) ⟨(-444), (-131595), (some ⟨(-35), (-8632), (-4933), (-30913)⟩)⟩ (.node .empty ⟨(-398), (-122483), (some ⟨(-4134), (-4707), (-9915), (-27200)⟩)⟩ .empty)) ⟨(-377), (-113655), (some ⟨(-8696), 364, (-13425), (-25510)⟩)⟩ (.node (.node .empty ⟨(-363), (-105618), (some ⟨(-13276), 5701, (-16384), (-24586)⟩)⟩ .empty) ⟨(-353), (-98233), (some ⟨(-16720), 7288, (-19260), (-21710)⟩)⟩ (.node .empty ⟨(-345), (-91143), (some ⟨(-19710), 8346, (-22310), (-18660)⟩)⟩ .empty)))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-336), (-81821), (some ⟨(-25188), 12241, (-25140), (-15830)⟩)⟩ .empty) ⟨(-333), (-79546), (some ⟨(-33429), 17232, (-20776), (-20194)⟩)⟩ (.node .empty ⟨(-330), (-76666), (some ⟨(-37307), 18863, (-20210), (-20760)⟩)⟩ .empty)) ⟨(-327), (-73477), (some ⟨(-44938), 22886, (-16466), (-24504)⟩)⟩ (.node (.node .empty ⟨(-325), (-71564), (some ⟨(-52559), 26586, (-11709), (-29261)⟩)⟩ .empty) ⟨(-323), (-69647), (some ⟨(-54305), 26932, (-11853), (-29117)⟩)⟩ (.node .empty ⟨(-321), (-67686), (some ⟨(-56150), 27315, (-11933), (-29037)⟩)⟩ .empty)))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-340), (-86187), (some ⟨(-22686), 10485, (-23788), (-17182)⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-340), (-86187), (some ⟨(-22686), 10485, (-23788), (-17182)⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-317), (-63791), (some ⟨(-67174), 32745, (-5787), (-35183)⟩)⟩ .empty) ⟨(-315), (-61977), (some ⟨(-68801), 32886, (-5901), (-35069)⟩)⟩ (.node .empty ⟨(-313), (-60120), (some ⟨(-70599), 33969, (-5785), (-35185)⟩)⟩ .empty)) ⟨(-311), (-58241), (some ⟨(-72293), 34241, (-5870), (-35100)⟩)⟩ (.node (.node .empty ⟨(-309), (-56341), (some ⟨(-74078), 34874, (-5864), (-35106)⟩)⟩ .empty) ⟨(-307), (-54240), (some ⟨(-76087), 36384, (-5623), (-35347)⟩)⟩ (.node .empty ⟨(-305), (-52249), (some ⟨(-77861), 36613, (-5718), (-35252)⟩)⟩ .empty)))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-301), (-48118), (some ⟨(-81614), 37664, (-5750), (-35220)⟩)⟩ .empty) ⟨(-299), (-46015), (some ⟨(-83419), 37828, (-5872), (-35098)⟩)⟩ (.node .empty ⟨(-297), (-43743), (some ⟨(-85806), 39803, (-5456), (-35514)⟩)⟩ .empty)) ⟨(-295), (-41573), (some ⟨(-87673), 39933, (-5583), (-35387)⟩)⟩ (.node (.node .empty ⟨(-293), (-39266), (some ⟨(-89815), 40835, (-5473), (-35497)⟩)⟩ .empty) ⟨(-291), (-36945), (some ⟨(-91989), 41702, (-5367), (-35603)⟩)⟩ (.node .empty ⟨(-289), (-34583), (some ⟨(-94352), 42967, (-5122), (-35848)⟩)⟩ .empty)))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-303), (-50174), (some ⟨(-79828), 37550, (-5620), (-35350)⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-303), (-50174), (some ⟨(-79828), 37550, (-5620), (-35350)⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-319), (-65675), (some ⟨(-59530), 29067, (-10670), (-30300)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-319), (-65675), (some ⟨(-59530), 29067, (-10670), (-30300)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-285), (-29873), (some ⟨(-98893), 44631, (-4888), (-36082)⟩)⟩ .empty) ⟨(-283), (-27480), (some ⟨(-101076), 45109, (-4885), (-36085)⟩)⟩ (.node .empty ⟨(-281), (-25068), (some ⟨(-103442), 45937, (-4750), (-36220)⟩)⟩ .empty)) ⟨(-279), (-22647), (some ⟨(-105911), 46903, (-4554), (-36416)⟩)⟩ (.node (.node .empty ⟨(-277), (-20143), (some ⟨(-108089), 47164, (-4618), (-36352)⟩)⟩ .empty) ⟨(-275), (-17516), (some ⟨(-110955), 48778, (-4143), (-36827)⟩)⟩ (.node .empty ⟨(-273), (-14883), (some ⟨(-113528), 49670, (-3932), (-37038)⟩)⟩ .empty)))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-269), (-9605), (some ⟨(-119227), 52250, (-3113), (-37857)⟩)⟩ .empty) ⟨(-267), (-7016), (some ⟨(-122430), 54015, (-2439), (-38531)⟩)⟩ (.node .empty ⟨(-265), (-4302), (some ⟨(-124846), 54239, (-2436), (-38534)⟩)⟩ .empty)) ⟨(-263), (-1868), (some ⟨(-128743), 57015, (-1196), (-39774)⟩)⟩ (.node (.node .empty ⟨(-260), 2232, (some ⟨(-133521), 59034, (-251), (-40719)⟩)⟩ .empty) ⟨(-257), 6435, (some ⟨(-137522), 59534, 0, (-40970)⟩)⟩ (.node .empty ⟨(-254), 10791, (some ⟨(-141243), 59534, 0, (-40970)⟩)⟩ .empty)))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-271), (-12250), (some ⟨(-116700), 51654, (-3244), (-37726)⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-271), (-12250), (some ⟨(-116700), 51654, (-3244), (-37726)⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-250), 16779, (some ⟨(-146204), 59534, 0, (-40970)⟩)⟩ .empty) ⟨(-248), 19852, (some ⟨(-148685), 59534, 0, (-40970)⟩)⟩ (.node .empty ⟨(-246), 22974, (some ⟨(-151165), 59534, 0, (-40970)⟩)⟩ .empty)) ⟨(-244), 26150, (some ⟨(-153646), 59534, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-242), 29377, (some ⟨(-156127), 59534, 0, (-40970)⟩)⟩ .empty) ⟨(-240), 32655, (some ⟨(-158607), 59534, 0, (-40970)⟩)⟩ (.node .empty ⟨(-238), 35986, (some ⟨(-161088), 59534, 0, (-40970)⟩)⟩ .empty)))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-234), 42801, (some ⟨(-166049), 59534, 0, (-40970)⟩)⟩ .empty) ⟨(-232), 46287, (some ⟨(-168530), 59534, 0, (-40970)⟩)⟩ (.node .empty ⟨(-230), 49823, (some ⟨(-171010), 59534, 0, (-40970)⟩)⟩ .empty)) ⟨(-228), 53412, (some ⟨(-173491), 59534, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-226), 57051, (some ⟨(-175971), 59534, 0, (-40970)⟩)⟩ .empty) ⟨(-224), 60744, (some ⟨(-178452), 59534, 0, (-40970)⟩)⟩ (.node .empty ⟨(-223), 62570, (some ⟨(-179868), 59341, 123, (-40847)⟩)⟩ .empty)))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-236), 39367, (some ⟨(-163568), 59534, 0, (-40970)⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-236), 39367, (some ⟨(-163568), 59534, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-252), 13760, (some ⟨(-143724), 59534, 0, (-40970)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-252), 13760, (some ⟨(-143724), 59534, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-287), (-32261), (some ⟨(-96311), 43052, (-5263), (-35707)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-287), (-32261), (some ⟨(-96311), 43052, (-5263), (-35707)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-221), 66168, (some ⟨(-182890), 58705, 509, (-40461)⟩)⟩ .empty) ⟨(-220), 68028, (some ⟨(-184374), 58396, 689, (-40281)⟩)⟩ (.node .empty ⟨(-219), 69897, (some ⟨(-185835), 58099, 854, (-40116)⟩)⟩ .empty)) ⟨(-218), 71672, (some ⟨(-186904), 20280, 10466, (-30504)⟩)⟩ (.node (.node .empty ⟨(-217), 73215, (some ⟨(-188070), 18682, 10959, (-30011)⟩)⟩ .empty) ⟨(-216), 74758, (some ⟨(-188939), 17153, 11307, (-29663)⟩)⟩ (.node .empty ⟨(-215), 76307, (some ⟨(-190300), 16204, 11728, (-29242)⟩)⟩ .empty)))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-213), 79332, (some ⟨(-192106), 14739, 12058, (-28912)⟩)⟩ .empty) ⟨(-212), 80873, (some ⟨(-193070), 955, 15599, (-25371)⟩)⟩ (.node .empty ⟨(-211), 82287, (some ⟨(-193908), 660, 15670, (-25300)⟩)⟩ .empty)) ⟨(-210), 83685, (some ⟨(-194272), 534, 15492, (-25478)⟩)⟩ (.node (.node .empty ⟨(-209), 85097, (some ⟨(-195132), 224, 15577, (-25393)⟩)⟩ .empty) ⟨(-208), 86483, (some ⟨(-196198), (-204), 15775, (-25178)⟩)⟩ (.node .empty ⟨(-207), 87877, (some ⟨(-196948), (-545), 15808, (-25116)⟩)⟩ .empty)))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-214), 77826, (some ⟨(-191121), 15882, 11750, (-29220)⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-214), 77826, (some ⟨(-191121), 15882, 11750, (-29220)⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-205), 90672, (some ⟨(-196310), (-10446), 15505, (-20681)⟩)⟩ .empty) ⟨(-203), 93245, (some ⟨(-194712), (-27692), 15098, (-12201)⟩)⟩ (.node .empty ⟨(-201), 95848, (some ⟨(-194107), (-38016), 14650, (-6956)⟩)⟩ .empty)) ⟨(-199), 98490, (some ⟨(-194868), (-39210), 14382, (-6468)⟩)⟩ (.node (.node .empty ⟨(-197), 101114, (some ⟨(-195907), (-40764), 14269, (-5678)⟩)⟩ .empty) ⟨(-195), 103785, (some ⟨(-197081), (-42548), 14231, (-4702)⟩)⟩ (.node .empty ⟨(-193), 106494, (some ⟨(-198226), (-44397), 14174, (-3679)⟩)⟩ .empty)))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-189), 111656, (some ⟨(-200096), (-47930), 13822, (-1784)⟩)⟩ .empty) ⟨(-187), 114569, (some ⟨(-201145), (-49999), 13705, (-593)⟩)⟩ (.node .empty ⟨(-185), 117368, (some ⟨(-201502), (-51334), 13198, 0⟩)⟩ .empty)) ⟨(-183), 120128, (some ⟨(-201206), (-51912), 12331, 0⟩)⟩ (.node (.node .empty ⟨(-181), 122922, (some ⟨(-200843), (-52449), 11438, 0⟩)⟩ .empty) ⟨(-179), 125759, (some ⟨(-200413), (-52943), 10517, 0⟩)⟩ (.node .empty ⟨(-177), 128641, (some ⟨(-199917), (-53390), 9569, 0⟩)⟩ .empty)))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-191), 109124, (some ⟨(-199192), (-46146), 14017, (-2745)⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-191), 109124, (some ⟨(-199192), (-46146), 14017, (-2745)⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-206), 89310, (some ⟨(-197293), (-706), 15630, (-25281)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-206), 89310, (some ⟨(-197293), (-706), 15630, (-25281)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-173), 134556, (some ⟨(-198713), (-54125), 7581, 0⟩)⟩ .empty) ⟨(-171), 137595, (some ⟨(-198009), (-54406), 6543, 0⟩)⟩ (.node .empty ⟨(-169), 140687, (some ⟨(-197238), (-54621), 5476, 0⟩)⟩ .empty)) ⟨(-167), 143862, (some ⟨(-197706), (-54722), 5010, 0⟩)⟩ (.node (.node .empty ⟨(-165), 147100, (some ⟨(-198938), (-54809), 4922, 0⟩)⟩ .empty) ⟨(-163), 150359, (some ⟨(-197753), (-57458), 3491, 1778⟩)⟩ (.node .empty ⟨(-161), 153705, (some ⟨(-198481), (-58942), 3045, 2781⟩)⟩ .empty)))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-157), 160477, (some ⟨(-200300), (-58926), 2570, 2631⟩)⟩ .empty) ⟨(-155), 163919, (some ⟨(-200320), (-59758), 1808, 3199⟩)⟩ (.node .empty ⟨(-153), 167454, (some ⟨(-201512), (-59991), 1729, 3238⟩)⟩ .empty)) ⟨(-151), 170988, (some ⟨(-201490), (-60955), 928, 3916⟩)⟩ (.node (.node .empty ⟨(-149), 174625, (some ⟨(-202919), (-60840), 1065, 3599⟩)⟩ .empty) ⟨(-147), 178260, (some ⟨(-204017), (-60202), 1116, 2878⟩)⟩ (.node .empty ⟨(-145), 181943, (some ⟨(-204296), (-60305), 642, 2807⟩)⟩ .empty)))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-159), 157055, (some ⟨(-199789), (-57524), 3113, 1693⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-159), 157055, (some ⟨(-199789), (-57524), 3113, 1693⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-141), 189530, (some ⟨(-205699), (-62369), 0, 3867⟩)⟩ .empty) ⟨(-139), 193351, (some ⟨(-206548), (-61901), 0, 3182⟩)⟩ (.node .empty ⟨(-137), 197259, (some ⟨(-207373), (-61709), 0, 2656⟩)⟩ .empty)) ⟨(-135), 201100, (some ⟨(-207688), (-59907), 0, 938⟩)⟩ (.node (.node .empty ⟨(-133), 205108, (some ⟨(-208054), (-58877), 0, (-273)⟩)⟩ .empty) ⟨(-131), 209351, (some ⟨(-208268), (-57628), 0, (-1635)⟩)⟩ (.node .empty ⟨(-129), 213570, (some ⟨(-208432), (-56567), 0, (-2866)⟩)⟩ .empty)))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-125), 222080, (some ⟨(-208693), (-54831), 0, (-5035)⟩)⟩ .empty) ⟨(-123), 226366, (some ⟨(-208795), (-54118), 0, (-5999)⟩)⟩ (.node .empty ⟨(-121), 230637, (some ⟨(-208852), (-53525), 0, (-6884)⟩)⟩ .empty)) ⟨(-119), 234895, (some ⟨(-208860), (-53045), 0, (-7698)⟩)⟩ (.node (.node .empty ⟨(-117), 239156, (some ⟨(-208820), (-52666), 0, (-8447)⟩)⟩ .empty) ⟨(-115), 243405, (some ⟨(-208730), (-52378), 0, (-9141)⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-127), 217801, (some ⟨(-208568), (-55647), 0, (-3993)⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-127), 217801, (some ⟨(-208568), (-55647), 0, (-3993)⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-143), 185700, (some ⟨(-205345), (-60931), 573, 2973⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-143), 185700, (some ⟨(-205345), (-60931), 573, 2973⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-175), 131575, (some ⟨(-199349), (-53786), 8589, 0⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-175), 131575, (some ⟨(-199349), (-53786), 8589, 0⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-222), 64389, (some ⟨(-181319), 59098, 272, (-40698)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-222), 64389, (some ⟨(-181319), 59098, 272, (-40698)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-111), 251828, (some ⟨(-208393), (-52054), 0, (-10377)⟩)⟩ .empty) ⟨(-109), 256001, (some ⟨(-208128), (-52022), 0, (-10926)⟩)⟩ (.node .empty ⟨(-107), 260127, (some ⟨(-207796), (-52071), 0, (-11431)⟩)⟩ .empty)) ⟨(-105), 264241, (some ⟨(-207409), (-52182), 0, (-11901)⟩)⟩ (.node (.node .empty ⟨(-103), 268332, (some ⟨(-206958), (-52358), 0, (-12339)⟩)⟩ .empty) ⟨(-101), 272394, (some ⟨(-206443), (-52597), 0, (-12746)⟩)⟩ (.node .empty ⟨(-99), 276430, (some ⟨(-205886), (-52872), 0, (-13129)⟩)⟩ .empty)))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-95), 284471, (some ⟨(-204657), (-53512), 0, (-13837)⟩)⟩ .empty) ⟨(-93), 288472, (some ⟨(-203988), (-53872), 0, (-14164)⟩)⟩ (.node .empty ⟨(-91), 292462, (some ⟨(-203280), (-54258), 0, (-14475)⟩)⟩ .empty)) ⟨(-89), 296443, (some ⟨(-202534), (-54666), 0, (-14772)⟩)⟩ (.node (.node .empty ⟨(-87), 300405, (some ⟨(-201745), (-55102), 0, (-15053)⟩)⟩ .empty) ⟨(-85), 304352, (some ⟨(-200920), (-55555), 0, (-15321)⟩)⟩ (.node .empty ⟨(-83), 308453, (some ⟨(-200228), (-55896), 0, (-15608)⟩)⟩ .empty)))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-97), 280458, (some ⟨(-205295), (-53174), 0, (-13493)⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-97), 280458, (some ⟨(-205295), (-53174), 0, (-13493)⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-79), 316666, (some ⟨(-198815), (-56582), 0, (-16155)⟩)⟩ .empty) ⟨(-77), 320747, (some ⟨(-198042), (-56965), 0, (-16409)⟩)⟩ (.node .empty ⟨(-75), 324798, (some ⟨(-197224), (-57371), 0, (-16651)⟩)⟩ .empty)) ⟨(-73), 328837, (some ⟨(-196367), (-57796), 0, (-16883)⟩)⟩ (.node (.node .empty ⟨(-71), 332833, (some ⟨(-195460), (-58248), 0, (-17102)⟩)⟩ .empty) ⟨(-69), 336799, (some ⟨(-194506), (-58721), 0, (-17311)⟩)⟩ (.node .empty ⟨(-67), 340759, (some ⟨(-193516), (-59207), 0, (-17513)⟩)⟩ .empty)))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-63), 348589, (some ⟨(-191406), (-60232), 0, (-17890)⟩)⟩ .empty) ⟨(-61), 352418, (some ⟨(-190235), (-59340), 0, (-18581)⟩)⟩ (.node .empty ⟨(-59), 356177, (some ⟨(-189038), (-57274), 0, (-19664)⟩)⟩ .empty)) ⟨(-57), 359926, (some ⟨(-187886), (-56217), 0, (-20362)⟩)⟩ (.node (.node .empty ⟨(-55), 363514, (some ⟨(-186757), (-54614), 0, (-21221)⟩)⟩ .empty) ⟨(-53), 367292, (some ⟨(-185673), (-52824), 0, (-22110)⟩)⟩ (.node .empty ⟨(-51), 370959, (some ⟨(-184580), (-52065), 0, (-22641)⟩)⟩ .empty)))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-65), 344689, (some ⟨(-192487), (-59709), 0, (-17706)⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-65), 344689, (some ⟨(-192487), (-59709), 0, (-17706)⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-81), 312578, (some ⟨(-199543), (-56226), 0, (-15889)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-81), 312578, (some ⟨(-199543), (-56226), 0, (-15889)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-47), 378231, (some ⟨(-182210), (-52709), 0, (-22996)⟩)⟩ .empty) ⟨(-45), 381796, (some ⟨(-181113), (-51848), 0, (-23527)⟩)⟩ (.node .empty ⟨(-43), 385447, (some ⟨(-184835), (-38556), 4890, (-32299)⟩)⟩ .empty)) ⟨(-42), 387243, (some ⟨(-184496), (-37920), 5063, (-32747)⟩)⟩ (.node (.node .empty ⟨(-41), 388920, (some ⟨(-183923), (-37954), 5015, (-32792)⟩)⟩ .empty) ⟨(-40), 390650, (some ⟨(-183350), (-37990), 4967, (-32837)⟩)⟩ (.node .empty ⟨(-39), 392357, (some ⟨(-182777), (-38027), 4920, (-32881)⟩)⟩ .empty)))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-37), 395596, (some ⟨(-181243), (-40861), 5090, (-32474)⟩)⟩ .empty) ⟨(-36), 397268, (some ⟨(-180614), (-40969), 5048, (-32507)⟩)⟩ (.node .empty ⟨(-35), 398949, (some ⟨(-180004), (-40945), 4994, (-32563)⟩)⟩ .empty)) ⟨(-34), 400679, (some ⟨(-179361), (-41038), 4927, (-32575)⟩)⟩ (.node (.node .empty ⟨(-33), 402357, (some ⟨(-178718), (-41133), 4860, (-32584)⟩)⟩ .empty) ⟨(-32), 404025, (some ⟨(-178073), (-41228), 4793, (-32592)⟩)⟩ (.node .empty ⟨(-31), 405662, (some ⟨(-177371), (-41490), 4703, (-32533)⟩)⟩ .empty)))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-38), 393952, (some ⟨(-181861), (-40822), 5139, (-32429)⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-38), 393952, (some ⟨(-181861), (-40822), 5139, (-32429)⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨(-29), 408901, (some ⟨(-174046), (-47375), 3757, (-30284)⟩)⟩ .empty) ⟨(-28), 410557, (some ⟨(-173331), (-47434), 3669, (-30289)⟩)⟩ (.node .empty ⟨(-27), 412168, (some ⟨(-172599), (-47535), 3575, (-30275)⟩)⟩ .empty)) ⟨(-26), 413813, (some ⟨(-170885), (-50165), 3078, (-29218)⟩)⟩ (.node (.node .empty ⟨(-25), 415360, (some ⟨(-170166), (-50142), 2992, (-29245)⟩)⟩ .empty) ⟨(-24), 416963, (some ⟨(-169450), (-50120), 2905, (-29271)⟩)⟩ (.node .empty ⟨(-23), 418577, (some ⟨(-168105), (-51544), 2532, (-28651)⟩)⟩ .empty)))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨(-21), 421675, (some ⟨(-166583), (-51626), 2319, (-28629)⟩)⟩ .empty) ⟨(-20), 423233, (some ⟨(-165822), (-51668), 2211, (-28615)⟩)⟩ (.node .empty ⟨(-19), 424844, (some ⟨(-164462), (-52951), 1826, (-28024)⟩)⟩ .empty)) ⟨(-18), 426398, (some ⟨(-163406), (-53554), 1577, (-27734)⟩)⟩ (.node (.node .empty ⟨(-17), 427919, (some ⟨(-162506), (-53822), 1401, (-27597)⟩)⟩ .empty) ⟨(-16), 429046, (some ⟨(-163969), (-56572), 2517, (-25341)⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨(-22), 420116, (some ⟨(-167344), (-51584), 2426, (-28641)⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨(-22), 420116, (some ⟨(-167344), (-51584), 2426, (-28641)⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨(-30), 407258, (some ⟨(-174869), (-47000), 3890, (-30405)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-30), 407258, (some ⟨(-174869), (-47000), 3890, (-30405)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-49), 374670, (some ⟨(-183284), (-54159), 0, (-22263)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-49), 374670, (some ⟨(-183284), (-54159), 0, (-22263)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨(-14), 432046, (some ⟨(-162689), (-58889), 2410, (-23831)⟩)⟩ .empty) ⟨(-13), 433547, (some ⟨(-161731), (-59719), 2169, (-23337)⟩)⟩ (.node .empty ⟨(-12), 435029, (some ⟨(-160823), (-59759), 1946, (-23332)⟩)⟩ .empty)) ⟨(-11), 436603, (some ⟨(-159869), (-61271), 1695, (-22367)⟩)⟩ (.node (.node .empty ⟨(-9), 439494, (some ⟨(-164050), (-69511), 4420, (-15754)⟩)⟩ .empty) ⟨(-7), 442108, (some ⟨(-168273), (-77904), 6976, (-9120)⟩)⟩ (.node .empty ⟨(-5), 444689, (some ⟨(-167462), (-80224), 6771, (-7491)⟩)⟩ .empty)))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨(-1), 449799, (some ⟨(-163853), (-81634), 5279, (-6685)⟩)⟩ .empty) ⟨1, 452350, (some ⟨(-162178), (-82372), 4592, (-6180)⟩)⟩ (.node .empty ⟨3, 454880, (some ⟨(-160511), (-82675), 3930, (-5966)⟩)⟩ .empty)) ⟨5, 457416, (some ⟨(-158734), (-82793), 3209, (-5870)⟩)⟩ (.node (.node .empty ⟨8, 461232, (some ⟨(-155982), (-82895), 2069, (-5734)⟩)⟩ .empty) ⟨11, 465022, (some ⟨(-153489), (-82724), 1117, (-5752)⟩)⟩ (.node .empty ⟨14, 468788, (some ⟨(-151218), (-82442), 335, (-5834)⟩)⟩ .empty)))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨(-3), 447239, (some ⟨(-165767), (-80977), 6092, (-7059)⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨(-3), 447239, (some ⟨(-165767), (-80977), 6092, (-7059)⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨20, 476307, (some ⟨(-148607), (-83011), 0, (-5253)⟩)⟩ .empty) ⟨23, 480823, (some ⟨(-145809), (-75644), 0, (-11391)⟩)⟩ (.node .empty ⟨26, 485228, (some ⟨(-144883), (-82514), 0, (-7467)⟩)⟩ .empty)) ⟨28, 488161, (some ⟨(-143836), (-83719), 0, (-7231)⟩)⟩ (.node (.node .empty ⟨30, 491100, (some ⟨(-142907), (-85923), 0, (-6352)⟩)⟩ .empty) ⟨32, 494029, (some ⟨(-141623), (-85461), 0, (-7244)⟩)⟩ (.node .empty ⟨34, 497022, (some ⟨(-140697), (-87880), 0, (-6283)⟩)⟩ .empty)))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨38, 503100, (some ⟨(-135974), (-84036), (-1352), (-8907)⟩)⟩ .empty) ⟨40, 506087, (some ⟨(-134368), (-83516), (-1592), (-9550)⟩)⟩ (.node .empty ⟨42, 509065, (some ⟨(-132331), (-76630), (-1578), (-14068)⟩)⟩ .empty)) ⟨44, 512086, (some ⟨(-130540), (-76049), (-1893), (-14584)⟩)⟩ (.node (.node .empty ⟨46, 515133, (some ⟨(-131645), (-73808), 0, (-17503)⟩)⟩ .empty) ⟨48, 517962, (some ⟨(-130153), (-73476), 0, (-18082)⟩)⟩ (.node .empty ⟨50, 520776, (some ⟨(-128617), (-73255), 0, (-18592)⟩)⟩ .empty)))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨36, 500063, (some ⟨(-138597), (-87124), (-589), (-6962)⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨36, 500063, (some ⟨(-138597), (-87124), (-589), (-6962)⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨17, 472507, (some ⟨(-150650), (-85255), 349, (-3437)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨17, 472507, (some ⟨(-150650), (-85255), 349, (-3437)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨54, 526304, (some ⟨(-124673), (-66727), 0, (-22484)⟩)⟩ .empty) ⟨56, 528924, (some ⟨(-122697), (-63212), 0, (-24445)⟩)⟩ (.node .empty ⟨58, 531429, (some ⟨(-120526), (-57653), 0, (-27294)⟩)⟩ .empty)) ⟨60, 533911, (some ⟨(-118741), (-55124), 0, (-28679)⟩)⟩ (.node (.node .empty ⟨62, 536373, (some ⟨(-117123), (-54225), 0, (-29296)⟩)⟩ .empty) ⟨64, 538786, (some ⟨(-115577), (-54133), 0, (-29539)⟩)⟩ (.node .empty ⟨66, 541134, (some ⟨(-114085), (-54758), 0, (-29466)⟩)⟩ .empty)))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨70, 545679, (some ⟨(-110981), (-56078), 0, (-29311)⟩)⟩ .empty) ⟨72, 547881, (some ⟨(-109358), (-56774), 0, (-29229)⟩)⟩ (.node .empty ⟨74, 550034, (some ⟨(-107685), (-57493), 0, (-29144)⟩)⟩ .empty)) ⟨76, 552133, (some ⟨(-105962), (-58238), 0, (-29056)⟩)⟩ (.node (.node .empty ⟨78, 554180, (some ⟨(-104186), (-59008), 0, (-28964)⟩)⟩ .empty) ⟨80, 556169, (some ⟨(-102355), (-59805), 0, (-28870)⟩)⟩ (.node .empty ⟨83, 559009, (some ⟨(-99724), (-60953), 323, (-29056)⟩)⟩ .empty)))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨68, 543428, (some ⟨(-112557), (-55405), 0, (-29390)⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨68, 543428, (some ⟨(-112557), (-55405), 0, (-29390)⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨89, 564833, (some ⟨(-94116), (-60473), 0, (-28930)⟩)⟩ .empty) ⟨92, 567690, (some ⟨(-91331), (-60346), (-185), (-28824)⟩)⟩ (.node .empty ⟨96, 571364, (some ⟨(-87418), (-60755), (-549), (-28473)⟩)⟩ .empty)) ⟨100, 574898, (some ⟨(-83768), (-61643), (-704), (-27666)⟩)⟩ (.node (.node .empty ⟨105, 579097, (some ⟨(-78948), (-63428), (-1078), (-26292)⟩)⟩ .empty) ⟨111, 583944, (some ⟨(-72312), (-63969), (-2318), (-25818)⟩)⟩ (.node .empty ⟨118, 589429, (some ⟨(-64244), (-64994), (-4057), (-24742)⟩)⟩ .empty)))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨133, 600693, (some ⟨(-51995), (-60563), (-4889), (-24903)⟩)⟩ .empty) ⟨142, 606702, (some ⟨(-45584), (-57946), (-5272), (-25090)⟩)⟩ (.node .empty ⟨154, 614013, (some ⟨(-37898), (-54775), (-5714), (-25337)⟩)⟩ .empty)) ⟨168, 621341, (some ⟨(-33482), (-60127), (-4161), (-19132)⟩)⟩ (.node (.node .empty ⟨184, 629273, (some ⟨(-25286), (-63747), (-5426), (-15946)⟩)⟩ .empty) ⟨203, 637888, (some ⟨(-13715), (-61691), (-8240), (-16666)⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨125, 594891, (some ⟨(-58068), (-63278), (-4613), (-24600)⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨125, 594891, (some ⟨(-58068), (-63278), (-4613), (-24600)⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨86, 561856, (some ⟨(-96613), (-61792), 0, (-28658)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨86, 561856, (some ⟨(-96613), (-61792), 0, (-28658)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨52, 523612, (some ⟨(-127004), (-72768), 0, (-19221)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨52, 523612, (some ⟨(-127004), (-72768), 0, (-19221)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-15), 430548, (some ⟨(-163483), (-57009), 2538, (-25007)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-15), 430548, (some ⟨(-163483), (-57009), 2538, (-25007)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-113), 247623, (some ⟨(-208590), (-52174), 0, (-9782)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-113), 247623, (some ⟨(-208590), (-52174), 0, (-9782)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 10 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-301), (-51509), (some ⟨(-108462), 33987, 0, (-40970)⟩)⟩ .empty) ⟨(-253), (-826), (some ⟨(-127212), (-24544), 0, (-12944)⟩)⟩ (.node .empty ⟨(-221), 43685, (some ⟨(-144177), 3447, 0, (-30896)⟩)⟩ .empty)) ⟨(-198), 76460, (some ⟨(-153849), 5025, 0, (-32751)⟩)⟩ (.node (.node .empty ⟨(-181), 100720, (some ⟨(-161011), (-1466), 0, (-29312)⟩)⟩ .empty) ⟨(-168), 122501, (some ⟨(-165797), (-5855), 0, (-27894)⟩)⟩ (.node .empty ⟨(-158), 139483, (some ⟨(-168407), (-6499), 0, (-28759)⟩)⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-142), 166761, (some ⟨(-171394), (-9360), 0, (-29194)⟩)⟩ .empty) ⟨(-136), 176889, (some ⟨(-172334), (-10741), 400, (-29600)⟩)⟩ (.node .empty ⟨(-131), 185999, (some ⟨(-175134), (-463), 3485, (-37446)⟩)⟩ .empty)) ⟨(-126), 193782, (some ⟨(-175532), (-2762), 3683, (-37056)⟩)⟩ (.node (.node .empty ⟨(-122), 200414, (some ⟨(-175715), (-8294), 4443, (-35835)⟩)⟩ .empty) ⟨(-118), 207011, (some ⟨(-175467), (-9074), 4357, (-35856)⟩)⟩ (.node .empty ⟨(-115), 211889, (some ⟨(-175208), (-10190), 4378, (-35742)⟩)⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-149), 154867, (some ⟨(-170266), (-7390), 0, (-29356)⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-149), 154867, (some ⟨(-170266), (-7390), 0, (-29356)⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-109), 221688, (some ⟨(-174578), (-11272), 4237, (-35793)⟩)⟩ .empty) ⟨(-106), 226490, (some ⟨(-174158), (-12194), 4224, (-35729)⟩)⟩ (.node .empty ⟨(-103), 231251, (some ⟨(-173586), (-13835), 4308, (-35509)⟩)⟩ .empty)) ⟨(-101), 234509, (some ⟨(-173288), (-13956), 4228, (-35579)⟩)⟩ (.node (.node .empty ⟨(-99), 237764, (some ⟨(-172865), (-14745), 4238, (-35503)⟩)⟩ .empty) ⟨(-97), 240998, (some ⟨(-172536), (-14870), 4161, (-35569)⟩)⟩ (.node .empty ⟨(-95), 244244, (some ⟨(-172048), (-15724), 4178, (-35481)⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-91), 250689, (some ⟨(-171237), (-16325), 4073, (-35536)⟩)⟩ .empty) ⟨(-89), 253690, (some ⟨(-175715), (-21730), 7242, (-31917)⟩)⟩ (.node .empty ⟨(-87), 257026, (some ⟨(-175790), (-22828), 7521, (-31546)⟩)⟩ .empty)) ⟨(-85), 260040, (some ⟨(-176254), (-23442), 7861, (-31155)⟩)⟩ (.node (.node .empty ⟨(-83), 263019, (some ⟨(-178706), (-25168), 9263, (-29609)⟩)⟩ .empty) ⟨(-81), 265982, (some ⟨(-178435), (-25445), 9164, (-29685)⟩)⟩ (.node .empty ⟨(-79), 268948, (some ⟨(-178193), (-25749), 9090, (-29734)⟩)⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-93), 247481, (some ⟨(-171686), (-15851), 4103, (-35546)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-93), 247481, (some ⟨(-171686), (-15851), 4103, (-35546)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-112), 216832, (some ⟨(-174927), (-10474), 4267, (-35830)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-112), 216832, (some ⟨(-174927), (-10474), 4267, (-35830)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-75), 274871, (some ⟨(-178810), (-32058), 9580, (-25904)⟩)⟩ .empty) ⟨(-73), 277721, (some ⟨(-179312), (-37546), 9852, (-22385)⟩)⟩ (.node .empty ⟨(-71), 280539, (some ⟨(-178869), (-40168), 9576, (-20903)⟩)⟩ .empty)) ⟨(-69), 283343, (some ⟨(-178238), (-41809), 9196, (-20074)⟩)⟩ (.node (.node .empty ⟨(-67), 286139, (some ⟨(-177828), (-43005), 8941, (-19480)⟩)⟩ .empty) ⟨(-64), 290335, (some ⟨(-177412), (-45086), 8655, (-18318)⟩)⟩ (.node .empty ⟨(-61), 294530, (some ⟨(-176459), (-47238), 8037, (-17128)⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-55), 303329, (some ⟨(-174779), (-51051), 6880, (-14872)⟩)⟩ .empty) ⟨(-52), 308340, (some ⟨(-173339), (-52273), 5945, (-14203)⟩)⟩ (.node .empty ⟨(-49), 312687, (some ⟨(-170908), (-53876), 4297, (-13156)⟩)⟩ .empty)) ⟨(-45), 318523, (some ⟨(-167529), (-55294), 1972, (-12031)⟩)⟩ (.node (.node .empty ⟨(-41), 324503, (some ⟨(-164709), (-54030), 372, (-12869)⟩)⟩ .empty) ⟨(-37), 330618, (some ⟨(-162799), (-50929), 0, (-15507)⟩)⟩ (.node .empty ⟨(-33), 336821, (some ⟨(-161232), (-50039), 0, (-17040)⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-58), 298811, (some ⟨(-175586), (-49200), 7448, (-15995)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-58), 298811, (some ⟨(-175586), (-49200), 7448, (-15995)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-25), 349054, (some ⟨(-158312), (-48858), 699, (-20138)⟩)⟩ .empty) ⟨(-21), 355059, (some ⟨(-156410), (-48991), 679, (-20930)⟩)⟩ (.node .empty ⟨(-16), 362521, (some ⟨(-153468), (-49811), 0, (-20975)⟩)⟩ .empty)) ⟨(-11), 369888, (some ⟨(-151035), (-50132), 194, (-21961)⟩)⟩ (.node (.node .empty ⟨(-6), 377115, (some ⟨(-148542), (-50510), 539, (-23013)⟩)⟩ .empty) ⟨0, 385568, (some ⟨(-145077), (-51351), 649, (-23798)⟩)⟩ (.node .empty ⟨7, 396106, (some ⟨(-140394), (-52788), 0, (-23744)⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨24, 420903, (some ⟨(-129609), (-45746), 0, (-28788)⟩)⟩ .empty) ⟨34, 434903, (some ⟨(-123606), (-42907), 0, (-30752)⟩)⟩ (.node .empty ⟨47, 455196, (some ⟨(-115874), (-42303), 0, (-31505)⟩)⟩ .empty)) ⟨63, 475996, (some ⟨(-106766), (-40235), 0, (-32039)⟩)⟩ (.node (.node .empty ⟨85, 500405, (some ⟨(-94976), (-37630), 0, (-32719)⟩)⟩ .empty) ⟨116, 529379, (some ⟨(-76929), (-40945), (-2673), (-29870)⟩)⟩ (.node .empty ⟨158, 554477, (some ⟨(-57938), (-39171), (-371), (-32863)⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨15, 408010, (some ⟨(-135405), (-52034), 0, (-25223)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨15, 408010, (some ⟨(-135405), (-52034), 0, (-25223)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-29), 342982, (some ⟨(-159578), (-49593), 0, (-18249)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-29), 342982, (some ⟨(-159578), (-49593), 0, (-18249)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-77), 271929, (some ⟨(-177404), (-28946), 8754, (-28051)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-77), 271929, (some ⟨(-177404), (-28946), 8754, (-28051)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box020
