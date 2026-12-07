module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box023
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨10000,15000,12000,14000⟩
def d : ℤ := 48
def c : ℤ := 40970
def checker1 := pointPass box start 0 9 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-138), (-54962), (some ⟨22051, (-44568), (-25386), 0⟩)⟩ .empty) ⟨(-123), (-54955), (some ⟨21969, (-43316), (-25972), 0⟩)⟩ .empty) ⟨(-113), (-54189), (some ⟨28078, (-52342), (-34834), 11521⟩)⟩ (.node (.node .empty ⟨(-104), (-53122), (some ⟨37531, (-69963), (-46561), 29192⟩)⟩ .empty) ⟨(-95), (-51504), (some ⟨51847, (-96651), (-64321), 55955⟩)⟩ .empty))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-80), (-46303), (some ⟨94775, (-174970), (-120517), 138461⟩)⟩ .empty) ⟨(-75), (-43195), (some ⟨117178, (-214278), (-152696), 183740⟩)⟩ .empty) ⟨(-71), (-39813), (some ⟨145158, (-265444), (-189157), 237397⟩)⟩ (.node (.node .empty ⟨(-67), (-35224), (some ⟨183136, (-334891), (-238646), 310226⟩)⟩ .empty) ⟨(-63), (-28830), (some ⟨225995, (-409349), (-302206), 398549⟩)⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-87), (-49284), (some ⟨71543, (-133367), (-88756), 92776⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-87), (-49284), (some ⟨71543, (-133367), (-88756), 92776⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-57), (-13697), (some ⟨332365, (-590872), (-454180), 609675⟩)⟩ .empty) ⟨(-55), (-6240), (some ⟨389129, (-691785), (-531748), 720797⟩)⟩ .empty) ⟨(-53), 2981, (some ⟨435859, (-767718), (-611991), 825805⟩)⟩ (.node (.node .empty ⟨(-51), 14489, (some ⟨492061, (-858870), (-709749), 953280⟩)⟩ .empty) ⟨(-50), 21377, (some ⟨539234, (-941209), (-777791), 1048597⟩)⟩ .empty))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-48), 37976, (some ⟨614983, (-1063708), (-912703), 1223418⟩)⟩ .empty) ⟨(-47), 47888, (some ⟨639509, (-1096301), (-976317), 1297127⟩)⟩ .empty) ⟨(-46), 59288, (some ⟨708776, (-1215044), (-1082065), 1442059⟩)⟩ (.node .empty ⟨(-45), 72255, (some ⟨737409, (-1252890), (-1160065), 1531761⟩)⟩ .empty))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-49), 29180, (some ⟨558233, (-965551), (-828480), 1106742⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-49), 29180, (some ⟨558233, (-965551), (-828480), 1106742⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-59), (-19732), (some ⟨286425, (-509200), (-391402), 519741⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-59), (-19732), (some ⟨286425, (-509200), (-391402), 519741⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-43), 103950, (some ⟨801522, (-1338137), (-1340768), 1738870⟩)⟩ .empty) ⟨(-42), 123257, (some ⟨837623, (-1386410), (-1445834), 1858913⟩)⟩ .empty) ⟨(-41), 145406, (some ⟨812477, (-1321996), (-1499047), 1889378⟩)⟩ (.node (.node .empty ⟨(-40), 170668, (some ⟨846092, (-1365066), (-1617373), 2020899⟩)⟩ .empty) ⟨(-39), 199292, (some ⟨816585, (-1295685), (-1678864), 2058178⟩)⟩ .empty))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-37), 267363, (some ⟨692958, (-1055937), (-1744960), 2043210⟩)⟩ .empty) ⟨(-36), 306519, (some ⟨506163, (-741827), (-1627102), 1822124⟩)⟩ .empty) ⟨(-35), 348284, (some ⟨357442, (-500961), (-1542735), 1658549⟩)⟩ (.node (.node .empty ⟨(-34), 391440, (some ⟨124316, (-162379), (-1320479), 1329325⟩)⟩ .empty) ⟨(-33), 435024, (some ⟨0, 0, (-1230954), 1189984⟩)⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-38), 231497, (some ⟨725708, (-1123677), (-1677729), 1999145⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-38), 231497, (some ⟨725708, (-1123677), (-1677729), 1999145⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node .empty ⟨(-31), 507990, (some ⟨(-501260), 162571, (-40970), 0⟩)⟩ .empty) ⟨(-30), 519928, (some ⟨(-503601), 156966, (-40970), 0⟩)⟩ .empty) ⟨(-29), 529778, (some ⟨(-476535), 42079, 0, 0⟩)⟩ (.node (.node .empty ⟨(-26), 534395, (some ⟨(-295473), (-429863), 0, 164933⟩)⟩ .empty) ⟨(-23), 534934, (some ⟨(-294617), (-433176), 0, 166148⟩)⟩ .empty))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-18), 536414, (some ⟨(-286803), (-460190), (-8249), 185771⟩)⟩ .empty) ⟨(-16), 537043, (some ⟨(-278628), (-476208), (-16503), 199452⟩)⟩ .empty) ⟨(-14), 537683, (some ⟨(-272654), (-488505), (-22267), 209417⟩)⟩ (.node .empty ⟨(-12), 538344, (some ⟨(-262013), (-499410), (-31377), 219991⟩)⟩ .empty))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-20), 535774, (some ⟨(-294156), (-445256), (-1278), 173709⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-20), 535774, (some ⟨(-294156), (-445256), (-1278), 173709⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-32), 482642, (some ⟨0, 0, (-1350000), 1309030⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-32), 482642, (some ⟨0, 0, (-1350000), 1309030⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-44), 86974, (some ⟨769510, (-1296016), (-1247130), 1632225⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-44), 86974, (some ⟨769510, (-1296016), (-1247130), 1632225⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-8), 539811, (some ⟨(-246673), (-529332), (-47327), 246018⟩)⟩ .empty) ⟨(-6), 540642, (some ⟨(-237166), (-538628), (-54414), 253997⟩)⟩ .empty) ⟨(-4), 541558, (some ⟨(-227293), (-557307), (-65057), 270863⟩)⟩ (.node (.node .empty ⟨(-2), 542576, (some ⟨(-216238), (-578051), (-77179), 289887⟩)⟩ .empty) ⟨0, 543720, (some ⟨(-205848), (-598830), (-87421), 307122⟩)⟩ .empty))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨4, 546469, (some ⟨(-178772), (-641912), (-111832), 343582⟩)⟩ .empty) ⟨6, 548069, (some ⟨(-162311), (-663298), (-125672), 362088⟩)⟩ .empty) ⟨8, 549810, (some ⟨(-143275), (-697727), (-147153), 394832⟩)⟩ (.node (.node .empty ⟨10, 551709, (some ⟨(-125503), (-732194), (-164878), 423977⟩)⟩ .empty) ⟨12, 553774, (some ⟨(-104732), (-760583), (-183024), 448897⟩)⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨2, 545022, (some ⟨(-194023), (-622480), (-99078), 326737⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨2, 545022, (some ⟨(-194023), (-622480), (-99078), 326737⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨16, 558434, (some ⟨(-59797), (-834318), (-224929), 512290⟩)⟩ .empty) ⟨18, 561072, (some ⟨(-34316), (-870091), (-247355), 543626⟩)⟩ .empty) ⟨20, 563918, (some ⟨(-2240), (-912575), (-281502), 588424⟩)⟩ (.node (.node .empty ⟨23, 568648, (some ⟨42875, (-982524), (-323599), 650111⟩)⟩ .empty) ⟨26, 573990, (some ⟨93524, (-1061130), (-370865), 719438⟩)⟩ .empty))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨32, 586924, (some ⟨209858, (-1211156), (-472180), 855399⟩)⟩ .empty) ⟨35, 594746, (some ⟨277462, (-1298506), (-530968), 934665⟩)⟩ .empty) ⟨38, 603646, (some ⟨347676, (-1372015), (-587769), 1004032⟩)⟩ (.node .empty ⟨41, 613739, (some ⟨423867, (-1451650), (-649195), 1079385⟩)⟩ .empty))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨29, 580045, (some ⟨148832, (-1132386), (-419056), 783984⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨29, 580045, (some ⟨148832, (-1132386), (-419056), 783984⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨14, 556010, (some ⟨(-82571), (-791027), (-202405), 475615⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨14, 556010, (some ⟨(-82571), (-791027), (-202405), 475615⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨46, 633593, (some ⟨557489, (-1571043), (-751396), 1196794⟩)⟩ .empty) ⟨49, 647409, (some ⟨621181, (-1576899), (-786637), 1215178⟩)⟩ .empty) ⟨51, 657393, (some ⟨663395, (-1580547), (-809596), 1227527⟩)⟩ (.node (.node .empty ⟨53, 667915, (some ⟨683391, (-1526732), (-805374), 1192932⟩)⟩ .empty) ⟨55, 678839, (some ⟨701553, (-1475494), (-800427), 1160262⟩)⟩ .empty))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨58, 695545, (some ⟨683851, (-1310513), (-744764), 1037667⟩)⟩ .empty) ⟨59, 701045, (some ⟨662026, (-1227894), (-710011), 973432⟩)⟩ .empty) ⟨60, 706450, (some ⟨641609, (-1153026), (-677952), 915311⟩)⟩ (.node .empty ⟨61, 711668, (some ⟨606343, (-1052895), (-630943), 835738⟩)⟩ .empty))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨57, 689977, (some ⟨696671, (-1377889), (-770454), 1088969⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨57, 689977, (some ⟨696671, (-1377889), (-770454), 1088969⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node .empty ⟨63, 721405, (some ⟨527103, (-853796), (-532076), 676077⟩)⟩ .empty) ⟨64, 725765, (some ⟨470678, (-733134), (-467561), 577612⟩)⟩ .empty) ⟨65, 729749, (some ⟨415799, (-622648), (-406504), 487023⟩)⟩ (.node (.node .empty ⟨66, 733215, (some ⟨351633, (-504111), (-338022), 388845⟩)⟩ .empty) ⟨67, 736215, (some ⟨284041, (-388384), (-268266), 292179⟩)⟩ .empty))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨69, 740731, (some ⟨227269, (-290647), (-208697), 211434⟩)⟩ .empty) ⟨71, 743030, (some ⟨37133, (-45625), (-34139), 0⟩)⟩ .empty) ⟨74, 743989, (some ⟨37027, (-42869), (-34597), 1⟩)⟩ (.node .empty ⟨403, 745038, (some ⟨22051, (-44568), (-25386), 0⟩)⟩ .empty))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨68, 738584, (some ⟨220076, (-286331), (-204126), 206293⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨68, 738584, (some ⟨220076, (-286331), (-204126), 206293⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨62, 716672, (some ⟨567587, (-951977), (-581676), 755021⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨62, 716672, (some ⟨567587, (-951977), (-581676), 755021⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨44, 625179, (some ⟨499105, (-1510671), (-704759), 1139271⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨44, 625179, (some ⟨499105, (-1510671), (-704759), 1139271⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-10), 539052, (some ⟨(-254687), (-513772), (-38924), 232379⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-10), 539052, (some ⟨(-254687), (-513772), (-38924), 232379⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 9 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-154), (-109216), (some ⟨21929, (-44047), (-25586), 0⟩)⟩ .empty) ⟨(-141), (-108182), (some ⟨20762, (-39593), (-27467), 0⟩)⟩ .empty) ⟨(-129), (-105473), (some ⟨28508, (-53659), (-40741), 17907⟩)⟩ (.node (.node .empty ⟨(-120), (-102055), (some ⟨39158, (-74568), (-57188), 41476⟩)⟩ .empty) ⟨(-112), (-97362), (some ⟨53874, (-103370), (-80192), 74285⟩)⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-100), (-84749), (some ⟨87099, (-165171), (-142322), 157254⟩)⟩ .empty) ⟨(-94), (-71269), (some ⟨120162, (-225325), (-200666), 235407⟩)⟩ .empty) ⟨(-90), (-58428), (some ⟨137443, (-253934), (-249027), 293137⟩)⟩ (.node (.node .empty ⟨(-87), (-47294), (some ⟨163665, (-301718), (-302774), 362851⟩)⟩ .empty) ⟨(-84), (-35842), (some ⟨196718, (-361698), (-372412), 452515⟩)⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-106), (-92314), (some ⟨70395, (-135413), (-106626), 111609⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-106), (-92314), (some ⟨70395, (-135413), (-106626), 111609⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-80), (-6993), (some ⟨225261, (-407712), (-476210), 571293⟩)⟩ .empty) ⟨(-78), 11778, (some ⟨227537, (-407092), (-529703), 624265⟩)⟩ .empty) ⟨(-76), 34559, (some ⟨227706, (-403405), (-590086), 683153⟩)⟩ (.node (.node .empty ⟨(-75), 47383, (some ⟨213050, (-374791), (-610042), 693422⟩)⟩ .empty) ⟨(-74), 61465, (some ⟨225168, (-395922), (-658323), 748702⟩)⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-72), 93925, (some ⟨190594, (-333143), (-705180), 774596⟩)⟩ .empty) ⟨(-71), 112487, (some ⟨171883, (-301140), (-730632), 789492⟩)⟩ .empty) ⟨(-70), 132649, (some ⟨126719, (-226176), (-727678), 761972⟩)⟩ (.node (.node .empty ⟨(-69), 153881, (some ⟨83892, (-158594), (-727210), 739610⟩)⟩ .empty) ⟨(-68), 175946, (some ⟨25092, (-69312), (-704561), 688171⟩)⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-73), 76942, (some ⟨208352, (-364738), (-681126), 761049⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-73), 76942, (some ⟨208352, (-364738), (-681126), 761049⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-82), (-22955), (some ⟨199765, (-362390), (-412144), 492159⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-82), (-22955), (some ⟨199765, (-362390), (-412144), 492159⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-66), 226681, (some ⟨(-35223), 10979, (-738492), 697522⟩)⟩ .empty) ⟨(-65), 255882, (some ⟨(-39477), 12803, (-801841), 760871⟩)⟩ .empty) ⟨(-64), 273901, (some ⟨(-228080), 74985, (-344480), 303510⟩)⟩ (.node (.node .empty ⟨(-63), 285757, (some ⟨(-348518), 113033, (-40970), 0⟩)⟩ .empty) ⟨(-62), 294503, (some ⟨(-350552), 109263, (-40970), 0⟩)⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-60), 310809, (some ⟨(-347865), 48309, (-16877), 0⟩)⟩ .empty) ⟨(-59), 317118, (some ⟨(-336982), (-50), 0, 0⟩)⟩ .empty) ⟨(-56), 323908, (some ⟨(-219962), (-303450), 0, 104659⟩)⟩ (.node (.node .empty ⟨(-53), 324828, (some ⟨(-221407), (-308743), 0, 108006⟩)⟩ .empty) ⟨(-49), 326497, (some ⟨(-219156), (-322418), (-3585), 117881⟩)⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-61), 303162, (some ⟨(-354900), 103911, (-38800), 0⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-61), 303162, (some ⟨(-354900), 103911, (-38800), 0⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-42), 330086, (some ⟨(-199565), (-355652), (-23567), 147554⟩)⟩ .empty) ⟨(-39), 331531, (some ⟨(-191724), (-371473), (-32900), 162260⟩)⟩ .empty) ⟨(-37), 332828, (some ⟨(-187113), (-380931), (-38130), 170635⟩)⟩ (.node (.node .empty ⟨(-35), 334178, (some ⟨(-178121), (-391354), (-47918), 182407⟩)⟩ .empty) ⟨(-33), 335937, (some ⟨(-172355), (-403205), (-54894), 193390⟩)⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-29), 339449, (some ⟨(-157611), (-424956), (-70044), 213900⟩)⟩ .empty) ⟨(-27), 341591, (some ⟨(-146469), (-444210), (-84785), 234760⟩)⟩ .empty) ⟨(-25), 343967, (some ⟨(-137346), (-462470), (-95415), 251428⟩)⟩ (.node (.node .empty ⟨(-23), 346946, (some ⟨(-125971), (-480465), (-107510), 268426⟩)⟩ .empty) ⟨(-21), 349823, (some ⟨(-112996), (-495078), (-119732), 282955⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-31), 337624, (some ⟨(-166381), (-415862), (-61932), 204730⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-31), 337624, (some ⟨(-166381), (-415862), (-61932), 204730⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-46), 327864, (some ⟨(-211748), (-338175), (-11456), 131166⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-46), 327864, (some ⟨(-211748), (-338175), (-11456), 131166⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-67), 201405, (some ⟨(-31523), 9457, (-681297), 640327⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-67), 201405, (some ⟨(-31523), 9457, (-681297), 640327⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-15), 360039, (some ⟨(-72383), (-571641), (-165269), 352760⟩)⟩ .empty) ⟨(-12), 367296, (some ⟨(-47345), (-605885), (-190430), 385798⟩)⟩ .empty) ⟨(-9), 374354, (some ⟨(-20099), (-640186), (-217097), 419481⟩)⟩ (.node (.node .empty ⟨(-5), 385005, (some ⟨21204, (-699123), (-259544), 476501⟩)⟩ .empty) ⟨(-1), 398530, (some ⟨69198, (-768318), (-309407), 543826⟩)⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨7, 431729, (some ⟨184405, (-913761), (-424523), 690387⟩)⟩ .empty) ⟨11, 450885, (some ⟨239985, (-949185), (-474244), 737904⟩)⟩ .empty) ⟨14, 472179, (some ⟨284997, (-984963), (-515446), 781263⟩)⟩ (.node (.node .empty ⟨17, 487247, (some ⟨346768, (-1031386), (-593809), 863963⟩)⟩ .empty) ⟨20, 508646, (some ⟨367365, (-994679), (-602764), 848597⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨3, 413878, (some ⟨121023, (-823228), (-358860), 601816⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨3, 413878, (some ⟨121023, (-823228), (-358860), 601816⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨24, 539082, (some ⟨378398, (-924204), (-594208), 803762⟩)⟩ .empty) ⟨26, 551120, (some ⟨353567, (-831532), (-553495), 728150⟩)⟩ .empty) ⟨28, 564921, (some ⟨316666, (-726530), (-498759), 637192⟩)⟩ (.node (.node .empty ⟨29, 572386, (some ⟨288498, (-659754), (-460630), 577741⟩)⟩ .empty) ⟨30, 579692, (some ⟨262429, (-601106), (-424790), 523764⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨32, 591142, (some ⟨231806, (-531983), (-374515), 452300⟩)⟩ .empty) ⟨33, 597421, (some ⟨194397, (-461685), (-324482), 382730⟩)⟩ .empty) ⟨34, 601654, (some ⟨165703, (-408945), (-285038), 329083⟩)⟩ (.node (.node .empty ⟨35, 606542, (some ⟨151546, (-383593), (-258377), 295595⟩)⟩ .empty) ⟨36, 610480, (some ⟨108970, (-308870), (-209141), 227730⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨31, 585214, (some ⟨249147, (-569956), (-401789), 490988⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨31, 585214, (some ⟨249147, (-569956), (-401789), 490988⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨22, 523720, (some ⟨373925, (-958823), (-599875), 826791⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨22, 523720, (some ⟨373925, (-958823), (-599875), 826791⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨38, 616494, (some ⟨3282, (-155000), (-73445), 58240⟩)⟩ .empty) ⟨39, 618713, (some ⟨9046, (-158537), (-76996), 62261⟩)⟩ .empty) ⟨41, 622359, (some ⟨(-43091), (-86939), (-25582), 0⟩)⟩ (.node (.node .empty ⟨43, 625330, (some ⟨(-40027), (-85836), (-25830), 0⟩)⟩ .empty) ⟨45, 628060, (some ⟨(-37951), (-83359), (-26286), 0⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨53, 633365, (some ⟨(-76812), (-111338), 0, 11692⟩)⟩ .empty) ⟨59, 634378, (some ⟨(-68114), (-120277), (-6781), 19875⟩)⟩ .empty) ⟨64, 635237, (some ⟨(-61745), (-131072), (-12672), 29324⟩)⟩ (.node (.node .empty ⟨68, 636127, (some ⟨(-54819), (-137690), (-18155), 35732⟩)⟩ .empty) ⟨72, 637197, (some ⟨(-48058), (-147522), (-23912), 44278⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨48, 631277, (some ⟨(-30216), (-86834), (-25868), 0⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨48, 631277, (some ⟨(-30216), (-86834), (-25868), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨80, 640016, (some ⟨(-29277), (-168529), (-39506), 64207⟩)⟩ .empty) ⟨84, 641811, (some ⟨(-17588), (-179131), (-48296), 74359⟩)⟩ .empty) ⟨88, 643935, (some ⟨(-3979), (-191810), (-59899), 87957⟩)⟩ (.node (.node .empty ⟨92, 646256, (some ⟨9939, (-205081), (-70659), 100907⟩)⟩ .empty) ⟨96, 648967, (some ⟨25098, (-219240), (-82270), 114823⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨107, 658440, (some ⟨69832, (-247571), (-112953), 146022⟩)⟩ .empty) ⟨114, 665437, (some ⟨95080, (-249028), (-126119), 153249⟩)⟩ .empty) ⟨124, 675532, (some ⟨111065, (-211650), (-122933), 131046⟩)⟩ (.node .empty ⟨320, 690076, (some ⟨22051, (-44568), (-25386), 0⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨101, 652707, (some ⟨45542, (-235859), (-97273), 131772⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨101, 652707, (some ⟨45542, (-235859), (-97273), 131772⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨76, 638482, (some ⟨(-39997), (-158614), (-30645), 53985⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨76, 638482, (some ⟨(-39997), (-158614), (-30645), 53985⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨37, 613947, (some ⟨61353, (-230820), (-156609), 157106⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨37, 613947, (some ⟨61353, (-230820), (-156609), 157106⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-18), 354208, (some ⟨(-94102), (-532032), (-141207), 316450⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-18), 354208, (some ⟨(-94102), (-532032), (-141207), 316450⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 9 c d
def g3lll : Staircase := (.node (.node (.node .empty ⟨(-198), (-164178), (some ⟨22051, (-44568), (-25386), 0⟩)⟩ .empty) ⟨(-172), (-160860), (some ⟨21053, (-41330), (-26672), 0⟩)⟩ (.node .empty ⟨(-156), (-156921), (some ⟨20843, (-39787), (-33835), 6347⟩)⟩ .empty)) ⟨(-144), (-150371), (some ⟨31519, (-62485), (-54682), 35034⟩)⟩ (.node (.node .empty ⟨(-132), (-132394), (some ⟨45997, (-92207), (-93473), 84030⟩)⟩ .empty) ⟨(-121), (-106748), (some ⟨67307, (-134633), (-165089), 169896⟩)⟩ (.node .empty ⟨(-113), (-73853), (some ⟨83169, (-168483), (-259406), 275849⟩)⟩ .empty)))
private theorem g3lll_ok : g3lll.pass checker3 = true := by decide +kernel
def g3llr : Staircase := (.node (.node (.node .empty ⟨(-103), 14551, (some ⟨7169, (-51350), (-381012), 359722⟩)⟩ .empty) ⟨(-100), 57253, (some ⟨(-39765), 12235, (-414975), 374005⟩)⟩ (.node .empty ⟨(-98), 92766, (some ⟨(-48669), 15892, (-480607), 439637⟩)⟩ .empty)) ⟨(-97), 99072, (some ⟨(-111643), 36705, (-351306), 310336⟩)⟩ (.node (.node .empty ⟨(-96), 106317, (some ⟨(-213003), 70028, (-102226), 61256⟩)⟩ .empty) ⟨(-95), 113454, (some ⟨(-240732), 78075, (-40970), 0⟩)⟩ .empty))
private theorem g3llr_ok : g3llr.pass checker3 = true := by decide +kernel
def g3ll : Staircase := .node g3lll ⟨(-107), (-29863), (some ⟨61150, (-134565), (-342075), 347593⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-107), (-29863), (some ⟨61150, (-134565), (-342075), 347593⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrl : Staircase := (.node (.node (.node .empty ⟨(-93), 126332, (some ⟨(-245215), 69152, (-38386), 0⟩)⟩ .empty) ⟨(-92), 132620, (some ⟨(-249281), 64432, (-35936), 0⟩)⟩ (.node .empty ⟨(-91), 138401, (some ⟨(-247359), 36532, (-24733), 0⟩)⟩ .empty)) ⟨(-90), 143296, (some ⟨(-242935), 1256, (-10819), 0⟩)⟩ (.node (.node .empty ⟨(-88), 152395, (some ⟨(-226888), (-49712), 0, 5228⟩)⟩ .empty) ⟨(-81), 156791, (some ⟨(-167599), (-222270), 0, 68050⟩)⟩ (.node .empty ⟨(-74), 160313, (some ⟨(-154974), (-248959), (-14663), 91631⟩)⟩ .empty)))
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := (.node (.node (.node .empty ⟨(-55), 179592, (some ⟨(-108738), (-325437), (-75832), 174136⟩)⟩ .empty) ⟨(-46), 199348, (some ⟨(-72796), (-388636), (-121642), 238106⟩)⟩ (.node .empty ⟨(-38), 224476, (some ⟨(-26502), (-456527), (-178131), 310907⟩)⟩ .empty)) ⟨(-30), 256960, (some ⟨33024, (-532399), (-249992), 397958⟩)⟩ (.node (.node .empty ⟨(-23), 290352, (some ⟨97208, (-611123), (-328249), 491369⟩)⟩ .empty) ⟨(-18), 317737, (some ⟨136151, (-632085), (-373714), 532266⟩)⟩ .empty))
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by decide +kernel
def g3lr : Staircase := .node g3lrl ⟨(-64), 167522, (some ⟨(-134976), (-282389), (-40717), 127108⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-64), 167522, (some ⟨(-134976), (-282389), (-40717), 127108⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-94), 119960, (some ⟨(-242550), 75600, (-40970), 0⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-94), 119960, (some ⟨(-242550), 75600, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rll : Staircase := (.node (.node (.node .empty ⟨(-10), 370753, (some ⟨179477, (-608877), (-433550), 565761⟩)⟩ .empty) ⟨(-7), 391218, (some ⟨162110, (-543144), (-407259), 512993⟩)⟩ (.node .empty ⟨(-5), 405469, (some ⟨139824, (-485961), (-374748), 460139⟩)⟩ .empty)) ⟨(-3), 416814, (some ⟨102415, (-407197), (-322615), 382695⟩)⟩ (.node (.node .empty ⟨(-1), 429769, (some ⟨78072, (-359877), (-284611), 329943⟩)⟩ .empty) ⟨1, 442105, (some ⟨58870, (-328137), (-245824), 281544⟩)⟩ (.node .empty ⟨3, 451786, (some ⟨20746, (-261849), (-189897), 207308⟩)⟩ .empty)))
private theorem g3rll_ok : g3rll.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := (.node (.node (.node .empty ⟨7, 466328, (some ⟨(-65866), (-126999), (-63659), 48106⟩)⟩ .empty) ⟨9, 471522, (some ⟨(-94612), (-83076), (-25026), 0⟩)⟩ (.node .empty ⟨11, 476654, (some ⟨(-90988), (-83169), (-25213), 1⟩)⟩ .empty)) ⟨13, 481651, (some ⟨(-88658), (-81493), (-25541), 1⟩)⟩ (.node (.node .empty ⟨15, 486380, (some ⟨(-84645), (-82617), (-25437), 0⟩)⟩ .empty) ⟨17, 490625, (some ⟨(-81048), (-82972), (-25453), 1⟩)⟩ .empty))
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by decide +kernel
def g3rl : Staircase := .node g3rll ⟨5, 459074, (some ⟨(-37242), (-175756), (-101609), 97623⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨5, 459074, (some ⟨(-37242), (-175756), (-101609), 97623⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrl : Staircase := (.node (.node (.node .empty ⟨31, 499003, (some ⟨(-106576), (-163834), (-6445), 40734⟩)⟩ .empty) ⟨36, 501597, (some ⟨(-99505), (-174475), (-13250), 50686⟩)⟩ (.node .empty ⟨40, 503569, (some ⟨(-88490), (-184380), (-23941), 62577⟩)⟩ .empty)) ⟨44, 505948, (some ⟨(-76006), (-202835), (-35778), 79556⟩)⟩ (.node (.node .empty ⟨47, 508553, (some ⟨(-64809), (-213609), (-45522), 90759⟩)⟩ .empty) ⟨50, 511309, (some ⟨(-53912), (-228240), (-55722), 104701⟩)⟩ .empty))
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := (.node (.node (.node .empty ⟨57, 518645, (some ⟨(-25007), (-255744), (-79884), 132716⟩)⟩ .empty) ⟨61, 524624, (some ⟨(-6556), (-272800), (-95081), 150273⟩)⟩ (.node .empty ⟨66, 533322, (some ⟨18315, (-293950), (-115151), 172738⟩)⟩ .empty)) ⟨73, 547374, (some ⟨54357, (-316548), (-142244), 199612⟩)⟩ (.node (.node .empty ⟨83, 571383, (some ⟨105428, (-328696), (-182682), 231985⟩)⟩ .empty) ⟨129, 620626, (some ⟨(-7536), (-59408), (-15968), 0⟩)⟩ .empty))
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by decide +kernel
def g3rr : Staircase := .node g3rrl ⟨53, 514126, (some ⟨(-42032), (-238836), (-65485), 115613⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨53, 514126, (some ⟨(-42032), (-238836), (-65485), 115613⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨24, 496461, (some ⟨(-114908), (-154317), 0, 32477⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨24, 496461, (some ⟨(-114908), (-154317), 0, 32477⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-14), 346688, (some ⟨169366, (-635705), (-424130), 573692⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-14), 346688, (some ⟨169366, (-635705), (-424130), 573692⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 9 c d
def g4ll : Staircase := (.node (.node (.node .empty ⟨(-145), (-110614), (some ⟨29844, (-75412), (-159583), 145197⟩)⟩ .empty) ⟨(-107), 41008, (some ⟨(-120577), (-168832), (-6592), 47625⟩)⟩ .empty) ⟨(-81), 75159, (some ⟨(-78196), (-247973), (-74294), 138573⟩)⟩ (.node (.node .empty ⟨(-63), 135816, (some ⟨(-10204), (-345572), (-175494), 260963⟩)⟩ .empty) ⟨(-51), 183936, (some ⟨45036, (-392857), (-261306), 346949⟩)⟩ .empty))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node .empty ⟨(-39), 248369, (some ⟨40520, (-316765), (-279381), 325433⟩)⟩ .empty) ⟨(-35), 264276, (some ⟨2006, (-247696), (-224200), 247510⟩)⟩ .empty) ⟨(-32), 281786, (some ⟨(-19042), (-216984), (-187548), 201273⟩)⟩ (.node (.node .empty ⟨(-30), 290926, (some ⟨(-32931), (-198515), (-159604), 167833⟩)⟩ .empty) ⟨(-28), 299248, (some ⟨(-63269), (-155704), (-107770), 104520⟩)⟩ .empty))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-44), 224479, (some ⟨67591, (-389844), (-309123), 383816⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-44), 224479, (some ⟨67591, (-389844), (-309123), 383816⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node .empty ⟨(-24), 312101, (some ⟨(-121292), (-66265), (-25267), 0⟩)⟩ .empty) ⟨(-22), 318248, (some ⟨(-118961), (-66097), (-25637), 0⟩)⟩ .empty) ⟨(-20), 324352, (some ⟨(-117372), (-64330), (-26350), 0⟩)⟩ (.node (.node .empty ⟨(-17), 333259, (some ⟨(-112762), (-66249), (-26383), 0⟩)⟩ .empty) ⟨(-14), 342430, (some ⟨(-108671), (-66709), (-26727), 0⟩)⟩ .empty))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node .empty ⟨14, 373293, (some ⟨(-95276), (-196698), (-34983), 77190⟩)⟩ .empty) ⟨35, 426958, (some ⟨(-3828), (-290764), (-120900), 178429⟩)⟩ .empty) ⟨60, 511782, (some ⟨78572, (-268161), (-176495), 200735⟩)⟩ (.node .empty ⟨80, 530719, (some ⟨(-23970), (-57777), (-30841), 0⟩)⟩ .empty))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨(-5), 353104, (some ⟨(-129157), (-162767), 0, 37093⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-5), 353104, (some ⟨(-129157), (-162767), 0, 37093⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-26), 305646, (some ⟨(-99677), (-97107), (-59350), 41278⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-26), 305646, (some ⟨(-99677), (-97107), (-59350), 41278⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box023
