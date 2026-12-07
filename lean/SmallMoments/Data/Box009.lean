module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box009
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨3750,5000,10500,11000⟩
def d : ℤ := 144
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1lllll : Staircase := (.node (.node (.node (.node .empty ⟨(-438), (-43099), (some ⟨10940, (-58346), (-11198), 0⟩)⟩ .empty) ⟨(-418), (-43071), (some ⟨11696, (-57480), (-12152), 0⟩)⟩ .empty) ⟨(-409), (-42936), (some ⟨12956, (-58763), (-13718), 1688⟩)⟩ (.node .empty ⟨(-404), (-42822), (some ⟨13546, (-61438), (-14342), 3629⟩)⟩ .empty)) ⟨(-399), (-42735), (some ⟨14173, (-64280), (-15006), 5692⟩)⟩ (.node (.node .empty ⟨(-395), (-42648), (some ⟨14702, (-66682), (-15567), 7436⟩)⟩ .empty) ⟨(-391), (-42555), (some ⟨15259, (-69207), (-16156), 9269⟩)⟩ (.node .empty ⟨(-388), (-42486), (some ⟨15695, (-71186), (-16618), 10706⟩)⟩ .empty)))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-380), (-42280), (some ⟨16945, (-76852), (-17941), 14819⟩)⟩ .empty) ⟨(-377), (-42184), (some ⟨17448, (-79134), (-18473), 16475⟩)⟩ (.node .empty ⟨(-372), (-42052), (some ⟨18332, (-83145), (-19410), 19387⟩)⟩ .empty)) ⟨(-368), (-41927), (some ⟨19084, (-86554), (-20206), 21861⟩)⟩ (.node (.node .empty ⟨(-365), (-41831), (some ⟨19675, (-89235), (-20832), 23808⟩)⟩ .empty) ⟨(-361), (-41695), (some ⟨20502, (-92989), (-21708), 26533⟩)⟩ (.node .empty ⟨(-356), (-41514), (some ⟨21563, (-97032), (-22947), 29726⟩)⟩ .empty)))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-384), (-42375), (some ⟨16304, (-73946), (-17262), 12709⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-384), (-42375), (some ⟨16304, (-73946), (-17262), 12709⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node (.node .empty ⟨(-344), (-41022), (some ⟨24545, (-110454), (-26121), 39505⟩)⟩ .empty) ⟨(-337), (-40693), (some ⟨26486, (-118266), (-28329), 45512⟩)⟩ .empty) ⟨(-327), (-40156), (some ⟨29737, (-132779), (-31805), 56125⟩)⟩ (.node .empty ⟨(-319), (-39661), (some ⟨32738, (-146182), (-35016), 65926⟩)⟩ .empty)) ⟨(-313), (-39243), (some ⟨35265, (-157466), (-37719), 74177⟩)⟩ (.node (.node .empty ⟨(-307), (-38779), (some ⟨37947, (-168135), (-40796), 82436⟩)⟩ .empty) ⟨(-300), (-38178), (some ⟨41590, (-184277), (-44713), 94285⟩)⟩ (.node .empty ⟨(-295), (-37698), (some ⟨44336, (-194947), (-47909), 102649⟩)⟩ .empty)))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-288), (-36948), (some ⟨48851, (-214800), (-52788), 117275⟩)⟩ .empty) ⟨(-285), (-36595), (some ⟨50979, (-224154), (-55087), 124166⟩)⟩ (.node .empty ⟨(-283), (-36348), (some ⟨52468, (-230701), (-56696), 128990⟩)⟩ .empty)) ⟨(-281), (-36089), (some ⟨54017, (-237512), (-58369), 134007⟩)⟩ (.node (.node .empty ⟨(-279), (-35822), (some ⟨55629, (-244600), (-60111), 139229⟩)⟩ .empty) ⟨(-277), (-35543), (some ⟨57307, (-251980), (-61925), 144665⟩)⟩ (.node .empty ⟨(-275), (-35253), (some ⟨58806, (-256606), (-63875), 148789⟩)⟩ .empty)))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-291), (-37282), (some ⟨46843, (-205969), (-50618), 110769⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-291), (-37282), (some ⟨46843, (-205969), (-50618), 110769⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-350), (-41276), (some ⟨22989, (-103449), (-24464), 34401⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-350), (-41276), (some ⟨22989, (-103449), (-24464), 34401⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node (.node .empty ⟨(-273), (-34950), (some ⟨60615, (-264503), (-65841), 154628⟩)⟩ .empty) ⟨(-272), (-34790), (some ⟨61549, (-268576), (-66854), 157640⟩)⟩ .empty) ⟨(-271), (-34636), (some ⟨62502, (-272735), (-67890), 160716⟩)⟩ (.node .empty ⟨(-269), (-34308), (some ⟨64469, (-281320), (-70027), 167065⟩)⟩ .empty)) ⟨(-267), (-33965), (some ⟨66627, (-286396), (-72573), 171528⟩)⟩ (.node (.node .empty ⟨(-266), (-33789), (some ⟨67686, (-290948), (-73726), 174906⟩)⟩ .empty) ⟨(-265), (-33608), (some ⟨68768, (-295600), (-74905), 178357⟩)⟩ (.node .empty ⟨(-264), (-33423), (some ⟨69874, (-300354), (-76109), 181885⟩)⟩ .empty)))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-261), (-32845), (some ⟨73341, (-315259), (-79886), 192944⟩)⟩ .empty) ⟨(-259), (-32437), (some ⟨75785, (-325763), (-82548), 200737⟩)⟩ (.node .empty ⟨(-258), (-32229), (some ⟨77049, (-331195), (-83925), 204768⟩)⟩ .empty)) ⟨(-257), (-32014), (some ⟨78341, (-336751), (-85333), 208891⟩)⟩ (.node (.node .empty ⟨(-256), (-31794), (some ⟨79664, (-342436), (-86773), 213109⟩)⟩ .empty) ⟨(-254), (-31338), (some ⟨82402, (-354207), (-89756), 221843⟩)⟩ (.node .empty ⟨(-253), (-31101), (some ⟨83373, (-355718), (-91292), 223982⟩)⟩ .empty)))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-263), (-33236), (some ⟨71004, (-305213), (-77341), 185490⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-263), (-33236), (some ⟨71004, (-305213), (-77341), 185490⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-251), (-30611), (some ⟨86286, (-368147), (-94481), 233239⟩)⟩ .empty) ⟨(-250), (-30361), (some ⟨87795, (-374585), (-96134), 238035⟩)⟩ .empty) ⟨(-249), (-30102), (some ⟨89340, (-381179), (-97826), 242946⟩)⟩ (.node .empty ⟨(-248), (-29835), (some ⟨90923, (-387933), (-99559), 247976⟩)⟩ .empty)) ⟨(-247), (-29563), (some ⟨92545, (-394852), (-101335), 253129⟩)⟩ (.node (.node .empty ⟨(-246), (-29284), (some ⟨93672, (-396726), (-103106), 255666⟩)⟩ .empty) ⟨(-245), (-29000), (some ⟨95360, (-403876), (-104964), 261012⟩)⟩ (.node .empty ⟨(-243), (-28412), (some ⟨98863, (-418714), (-108821), 272106⟩)⟩ .empty)))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-239), (-27140), (some ⟨106419, (-450715), (-117138), 296034⟩)⟩ .empty) ⟨(-237), (-26453), (some ⟨110496, (-467984), (-121626), 308946⟩)⟩ (.node .empty ⟨(-235), (-25731), (some ⟨114052, (-479512), (-126210), 318972⟩)⟩ .empty)) ⟨(-232), (-24574), (some ⟨120869, (-508173), (-133753), 340486⟩)⟩ (.node (.node .empty ⟨(-229), (-23326), (some ⟨127388, (-531706), (-141715), 359717⟩)⟩ .empty) ⟨(-225), (-21492), (some ⟨138131, (-576548), (-153666), 393510⟩)⟩ (.node .empty ⟨(-220), (-18892), (some ⟨152233, (-630828), (-170268), 436310⟩)⟩ .empty)))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-241), (-27793), (some ⟨102545, (-434310), (-112874), 283768⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-241), (-27793), (some ⟨102545, (-434310), (-112874), 283768⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-252), (-30860), (some ⟨84812, (-361860), (-92868), 228556⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-252), (-30860), (some ⟨84812, (-361860), (-92868), 228556⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-274), (-35104), (some ⟨59701, (-260514), (-64848), 151679⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-274), (-35104), (some ⟨59701, (-260514), (-64848), 151679⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node (.node .empty ⟨(-211), (-13150), (some ⟨182679, (-746255), (-206541), 528193⟩)⟩ .empty) ⟨(-207), (-10053), (some ⟨198699, (-805991), (-225873), 576248⟩)⟩ .empty) ⟨(-203), (-6532), (some ⟨216659, (-872686), (-247651), 630079⟩)⟩ (.node .empty ⟨(-199), (-2526), (some ⟨236925, (-947699), (-272304), 690767⟩)⟩ .empty)) ⟨(-195), 2062, (some ⟨259828, (-1032132), (-300299), 759302⟩)⟩ (.node (.node .empty ⟨(-191), 7326, (some ⟨285898, (-1127925), (-332268), 837248⟩)⟩ .empty) ⟨(-187), 13400, (some ⟨312099, (-1214656), (-366830), 912870⟩)⟩ (.node .empty ⟨(-183), 20443, (some ⟨341576, (-1311650), (-406081), 998002⟩)⟩ .empty)))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-177), 33240, (some ⟨398269, (-1509230), (-478982), 1165094⟩)⟩ .empty) ⟨(-174), 40860, (some ⟨425744, (-1592394), (-518049), 1243020⟩)⟩ (.node .empty ⟨(-171), 49462, (some ⟨455736, (-1682716), (-561150), 1328292⟩)⟩ .empty)) ⟨(-168), 59190, (some ⟨488550, (-1781043), (-608816), 1421829⟩)⟩ (.node (.node .empty ⟨(-165), 70214, (some ⟨524542, (-1888352), (-661661), 1524696⟩)⟩ .empty) ⟨(-162), 82711, (some ⟨555288, (-1962223), (-713571), 1609740⟩)⟩ (.node .empty ⟨(-159), 96889, (some ⟨588282, (-2041266), (-770365), 1701967⟩)⟩ .empty)))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-180), 26471, (some ⟨368410, (-1405309), (-440527), 1077107⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-180), 26471, (some ⟨368410, (-1405309), (-440527), 1077107⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-153), 131198, (some ⟨638791, (-2114618), (-881440), 1841583⟩)⟩ .empty) ⟨(-150), 151777, (some ⟨644321, (-2050457), (-924480), 1846509⟩)⟩ .empty) ⟨(-148), 166893, (some ⟨657141, (-2057138), (-963205), 1886046⟩)⟩ (.node .empty ⟨(-146), 183165, (some ⟨645711, (-1967900), (-981632), 1858959⟩)⟩ .empty)) ⟨(-144), 200618, (some ⟨633239, (-1880131), (-999949), 1832777⟩)⟩ (.node (.node .empty ⟨(-142), 219218, (some ⟨608314, (-1751943), (-1007340), 1776634⟩)⟩ .empty) ⟨(-140), 238899, (some ⟨571932, (-1591479), (-1004014), 1694900⟩)⟩ (.node .empty ⟨(-139), 249112, (some ⟨548553, (-1497487), (-997212), 1642619⟩)⟩ .empty)))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-137), 270164, (some ⟨485032, (-1258461), (-965693), 1495019⟩)⟩ .empty) ⟨(-136), 280948, (some ⟨445421, (-1125275), (-941616), 1408058⟩)⟩ (.node .empty ⟨(-135), 291854, (some ⟨408101, (-1004556), (-919269), 1329019⟩)⟩ .empty)) ⟨(-134), 302844, (some ⟨365229, (-872905), (-890459), 1238850⟩)⟩ (.node (.node .empty ⟨(-133), 313865, (some ⟨318705, (-737240), (-856905), 1142574⟩)⟩ .empty) ⟨(-132), 324867, (some ⟨270282, (-603420), (-820263), 1044609⟩)⟩ (.node .empty ⟨(-131), 335793, (some ⟨211242, (-450649), (-770650), 925799⟩)⟩ .empty)))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-138), 259544, (some ⟨516877, (-1371974), (-981427), 1564762⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-138), 259544, (some ⟨516877, (-1371974), (-981427), 1564762⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-156), 112973, (some ⟨613164, (-2077545), (-823937), 1769677⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-156), 112973, (some ⟨613164, (-2077545), (-823937), 1769677⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node (.node .empty ⟨(-129), 357182, (some ⟨100861, (-193654), (-674885), 715848⟩)⟩ .empty) ⟨(-128), 367540, (some ⟨47681, (-85559), (-626665), 621154⟩)⟩ .empty) ⟨(-127), 377666, (some ⟨5417, (-8940), (-589725), 552361⟩)⟩ (.node .empty ⟨(-126), 387820, (some ⟨0, 0, (-597085), 556115⟩)⟩ .empty)) ⟨(-125), 398293, (some ⟨0, 0, (-611530), 570560⟩)⟩ (.node (.node .empty ⟨(-124), 409106, (some ⟨0, 0, (-626444), 585474⟩)⟩ .empty) ⟨(-123), 417648, (some ⟨(-427719), 182764, (-40970), 0⟩)⟩ (.node .empty ⟨(-122), 421345, (some ⟨(-430760), 182440, (-40970), 0⟩)⟩ .empty)))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-120), 429114, none⟩ .empty) ⟨(-119), 432347, none⟩ (.node .empty ⟨(-118), 435598, none⟩ .empty)) ⟨(-117), 438865, none⟩ (.node (.node .empty ⟨(-116), 441335, (some ⟨(-467276), 111563, 0, 0⟩)⟩ .empty) ⟨(-115), 444402, (some ⟨(-469474), 110971, 0, 0⟩)⟩ (.node .empty ⟨(-114), 447474, (some ⟨(-470817), 108585, 0, 0⟩)⟩ .empty)))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-121), 425897, none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-121), 425897, none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-112), 453287, (some ⟨(-490686), (-122672), 76266, 45519⟩)⟩ .empty) ⟨(-111), 453995, (some ⟨(-477617), (-356124), 98663, 141624⟩)⟩ (.node .empty ⟨(-110), 454218, (some ⟨(-467027), (-430843), 94320, 182603⟩)⟩ .empty)) ⟨(-108), 454403, (some ⟨(-456457), (-488483), 86631, 218067⟩)⟩ (.node (.node .empty ⟨(-106), 454491, (some ⟨(-451137), (-513791), 82023, 234734⟩)⟩ .empty) ⟨(-101), 454609, (some ⟨(-444074), (-544784), 75380, 256033⟩)⟩ (.node .empty ⟨(-94), 454712, (some ⟨(-438582), (-567556), 69926, 272195⟩)⟩ .empty)))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-78), 454911, (some ⟨(-428039), (-602077), 59844, 296756⟩)⟩ .empty) ⟨(-71), 455003, (some ⟨(-423974), (-618111), 55648, 308434⟩)⟩ (.node .empty ⟨(-67), 455058, (some ⟨(-421956), (-626474), 53631, 314374⟩)⟩ .empty)) ⟨(-61), 455145, (some ⟨(-417800), (-642358), 49246, 326144⟩)⟩ (.node (.node .empty ⟨(-54), 455256, (some ⟨(-413591), (-659552), 44996, 338447⟩)⟩ .empty) ⟨(-49), 455342, (some ⟨(-410306), (-672972), 41679, 348049⟩)⟩ (.node .empty ⟨(-42), 455473, (some ⟨(-404695), (-694872), 35831, 364104⟩)⟩ .empty)))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-85), 454824, (some ⟨(-431729), (-587224), 63599, 286056⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-85), 454824, (some ⟨(-431729), (-587224), 63599, 286056⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-113), 450550, (some ⟨(-472522), 107092, 0, 0⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-113), 450550, (some ⟨(-472522), 107092, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-130), 346585, (some ⟨156571, (-318673), (-724266), 820428⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-130), 346585, (some ⟨156571, (-318673), (-724266), 820428⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-215), (-15895), (some ⟨168374, (-692740), (-189333), 485244⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-215), (-15895), (some ⟨168374, (-692740), (-189333), 485244⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node (.node .empty ⟨(-16), 456124, (some ⟨(-378562), (-799157), 8996, 439659⟩)⟩ .empty) ⟨(-7), 456467, (some ⟨(-369695), (-849445), 0, 474486⟩)⟩ .empty) ⟨(-2), 456882, (some ⟨(-368432), (-877836), 0, 490605⟩)⟩ (.node .empty ⟨1, 457257, (some ⟨(-368015), (-898695), 0, 503048⟩)⟩ .empty)) ⟨4, 457747, (some ⟨(-367554), (-921255), 0, 516448⟩)⟩ (.node (.node .empty ⟨6, 458138, (some ⟨(-367561), (-938996), 0, 527481⟩)⟩ .empty) ⟨8, 458594, (some ⟨(-367556), (-957654), 0, 539065⟩)⟩ (.node .empty ⟨10, 459110, (some ⟨(-367539), (-977240), 0, 551192⟩)⟩ .empty)))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨12, 459690, (some ⟨(-366519), (-992090), 0, 558812⟩)⟩ .empty) ⟨13, 460010, (some ⟨(-366374), (-1001907), 0, 564655⟩)⟩ (.node .empty ⟨14, 460344, (some ⟨(-366201), (-1011808), 0, 570497⟩)⟩ .empty)) ⟨15, 460694, (some ⟨(-364745), (-1023353), (-1542), 578385⟩)⟩ (.node (.node .empty ⟨16, 461051, (some ⟨(-362747), (-1033725), (-3394), 585305⟩)⟩ .empty) ⟨17, 461415, (some ⟨(-358959), (-1039266), (-6226), 588344⟩)⟩ (.node .empty ⟨18, 461786, (some ⟨(-356875), (-1049986), (-8154), 595492⟩)⟩ .empty)))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨11, 459391, (some ⟨(-367030), (-984578), 0, 554956⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨11, 459391, (some ⟨(-367030), (-984578), 0, 554956⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node (.node .empty ⟨20, 462551, (some ⟨(-352576), (-1072093), (-12129), 610231⟩)⟩ .empty) ⟨21, 462945, (some ⟨(-350361), (-1083488), (-14178), 617828⟩)⟩ .empty) ⟨22, 463347, (some ⟨(-348100), (-1095115), (-16269), 625580⟩)⟩ (.node .empty ⟨23, 463758, (some ⟨(-345793), (-1106980), (-18403), 633491⟩)⟩ .empty)) ⟨24, 464177, (some ⟨(-343439), (-1119087), (-20580), 641563⟩)⟩ (.node (.node .empty ⟨25, 464604, (some ⟨(-339292), (-1125700), (-23695), 645292⟩)⟩ .empty) ⟨26, 465039, (some ⟨(-336840), (-1138201), (-25958), 653621⟩)⟩ (.node .empty ⟨27, 465481, (some ⟨(-332864), (-1152883), (-30144), 664707⟩)⟩ .empty)))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨29, 466391, (some ⟨(-325919), (-1173075), (-35831), 677513⟩)⟩ .empty) ⟨30, 466859, (some ⟨(-323231), (-1186536), (-38316), 686505⟩)⟩ (.node .empty ⟨31, 467336, (some ⟨(-320489), (-1200271), (-40852), 695680⟩)⟩ .empty)) ⟨32, 467823, (some ⟨(-317690), (-1214287), (-43439), 705042⟩)⟩ (.node (.node .empty ⟨33, 468320, (some ⟨(-314835), (-1228590), (-46079), 714596⟩)⟩ .empty) ⟨34, 468828, (some ⟨(-311921), (-1243186), (-48774), 724346⟩)⟩ (.node .empty ⟨35, 469344, (some ⟨(-308946), (-1258083), (-51524), 734297⟩)⟩ .empty)))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨28, 465932, (some ⟨(-330283), (-1165923), (-32536), 673422⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨28, 465932, (some ⟨(-330283), (-1165923), (-32536), 673422⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨19, 462165, (some ⟨(-354747), (-1060928), (-10121), 602787⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨19, 462165, (some ⟨(-354747), (-1060928), (-10121), 602787⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node (.node .empty ⟨37, 470408, (some ⟨(-301101), (-1281711), (-57977), 749361⟩)⟩ .empty) ⟨38, 470955, (some ⟨(-297939), (-1297411), (-60893), 759842⟩)⟩ .empty) ⟨39, 471513, (some ⟨(-293014), (-1306101), (-64624), 764920⟩)⟩ (.node .empty ⟨40, 472081, (some ⟨(-289721), (-1322313), (-67654), 775736⟩)⟩ .empty)) ⟨41, 472660, (some ⟨(-286359), (-1338864), (-70748), 786779⟩)⟩ (.node (.node .empty ⟨42, 473252, (some ⟨(-281010), (-1358058), (-76378), 801330⟩)⟩ .empty) ⟨43, 473855, (some ⟨(-277469), (-1375344), (-79651), 812900⟩)⟩ (.node .empty ⟨44, 474471, (some ⟨(-273852), (-1392997), (-82994), 824714⟩)⟩ .empty)))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨46, 475739, (some ⟨(-264739), (-1421050), (-90542), 842742⟩)⟩ .empty) ⟨47, 476392, (some ⟨(-260890), (-1439681), (-94091), 855204⟩)⟩ (.node .empty ⟨48, 477057, (some ⟨(-255331), (-1450022), (-98328), 861368⟩)⟩ .empty)) ⟨49, 477735, (some ⟨(-251319), (-1469280), (-102019), 874242⟩)⟩ (.node (.node .empty ⟨50, 478428, (some ⟨(-247220), (-1488956), (-105790), 887395⟩)⟩ .empty) ⟨51, 479137, (some ⟨(-243032), (-1509061), (-109644), 900836⟩)⟩ (.node .empty ⟨52, 479860, (some ⟨(-238751), (-1529609), (-113582), 914572⟩)⟩ .empty)))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨45, 475099, (some ⟨(-268507), (-1402809), (-87067), 830541⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨45, 475099, (some ⟨(-268507), (-1402809), (-87067), 830541⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node (.node .empty ⟨54, 481349, (some ⟨(-228336), (-1562293), (-122221), 935642⟩)⟩ .empty) ⟨55, 482116, (some ⟨(-222226), (-1574091), (-126882), 942745⟩)⟩ .empty) ⟨56, 482897, (some ⟨(-217568), (-1596083), (-131147), 957430⟩)⟩ (.node .empty ⟨57, 483696, (some ⟨(-212805), (-1618570), (-135508), 972446⟩)⟩ .empty)) ⟨58, 484514, (some ⟨(-207934), (-1641566), (-139968), 987802⟩)⟩ (.node (.node .empty ⟨59, 485350, (some ⟨(-202952), (-1665088), (-144530), 1003508⟩)⟩ .empty) ⟨60, 486201, (some ⟨(-196382), (-1678162), (-149549), 1011437⟩)⟩ (.node .empty ⟨61, 487071, (some ⟨(-191180), (-1702523), (-154301), 1027695⟩)⟩ .empty)))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨63, 488863, (some ⟨(-178990), (-1741269), (-164411), 1052734⟩)⟩ .empty) ⟨64, 489791, (some ⟨(-173429), (-1767099), (-169479), 1069963⟩)⟩ (.node .empty ⟨65, 490741, (some ⟨(-167737), (-1793541), (-174667), 1087601⟩)⟩ .empty)) ⟨66, 491707, (some ⟨(-160557), (-1808217), (-180152), 1096563⟩)⟩ (.node (.node .empty ⟨67, 492697, (some ⟨(-153286), (-1823044), (-185698), 1105621⟩)⟩ .empty) ⟨68, 493704, (some ⟨(-147211), (-1850814), (-191209), 1124125⟩)⟩ (.node .empty ⟨69, 494736, (some ⟨(-140990), (-1879255), (-196853), 1143075⟩)⟩ .empty)))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨62, 487957, (some ⟨(-184423), (-1716031), (-159459), 1035899⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨62, 487957, (some ⟨(-184423), (-1716031), (-159459), 1035899⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨53, 480596, (some ⟨(-232801), (-1541039), (-118123), 921441⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨53, 480596, (some ⟨(-232801), (-1541039), (-118123), 921441⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨36, 469872, (some ⟨(-304199), (-1266330), (-55120), 739093⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨36, 469872, (some ⟨(-304199), (-1266330), (-55120), 739093⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node (.node .empty ⟨72, 497978, (some ⟨(-120200), (-1954780), (-214586), 1192543⟩)⟩ .empty) ⟨74, 500255, (some ⟨(-105229), (-2002904), (-226985), 1223725⟩)⟩ .empty) ⟨76, 502643, (some ⟨(-89682), (-2052916), (-239849), 1256148⟩)⟩ (.node .empty ⟨78, 505136, (some ⟨(-73520), (-2104844), (-253210), 1289817⟩)⟩ .empty)) ⟨80, 507752, (some ⟨(-56717), (-2158860), (-267088), 1324857⟩)⟩ (.node (.node .empty ⟨82, 510484, (some ⟨(-39231), (-2215000), (-281517), 1361279⟩)⟩ .empty) ⟨85, 514835, (some ⟨(-11327), (-2294474), (-303892), 1412283⟩)⟩ (.node .empty ⟨87, 517908, (some ⟨7445, (-2375164), (-320617), 1465833⟩)⟩ .empty)))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨91, 524507, (some ⟨53583, (-2491738), (-359469), 1544827⟩)⟩ .empty) ⟨94, 529886, (some ⟨87071, (-2586915), (-386329), 1606290⟩)⟩ (.node .empty ⟨97, 535667, (some ⟨122599, (-2687727), (-414764), 1671435⟩)⟩ .empty)) ⟨100, 541880, (some ⟨159840, (-2770017), (-442921), 1723339⟩)⟩ (.node (.node .empty ⟨103, 548562, (some ⟨199683, (-2881918), (-474598), 1795716⟩)⟩ .empty) ⟨106, 555751, (some ⟨240974, (-2973340), (-505626), 1853596⟩)⟩ (.node .empty ⟨109, 563472, (some ⟨284349, (-3069049), (-538084), 1914281⟩)⟩ .empty)))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨89, 521128, (some ⟨28099, (-2420449), (-336298), 1494068⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨89, 521128, (some ⟨28099, (-2420449), (-336298), 1494068⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node (.node .empty ⟨115, 580666, (some ⟨375644, (-3243139), (-603956), 2023360⟩)⟩ .empty) ⟨118, 590187, (some ⟨420301, (-3286900), (-632692), 2048283⟩)⟩ .empty) ⟨121, 600355, (some ⟨468951, (-3364259), (-666096), 2096225⟩)⟩ (.node .empty ⟨123, 607493, (some ⟨497817, (-3372297), (-682667), 2098724⟩)⟩ .empty)) ⟨125, 614917, (some ⟨526721, (-3380217), (-699063), 2101325⟩)⟩ (.node (.node .empty ⟨127, 622621, (some ⟨562506, (-3393464), (-724476), 2114616⟩)⟩ .empty) ⟨129, 630592, (some ⟨587309, (-3367660), (-735312), 2094952⟩)⟩ (.node .empty ⟨131, 638810, (some ⟨611667, (-3341978), (-745668), 2075663⟩)⟩ .empty)))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨135, 655882, (some ⟨649579, (-3228121), (-753933), 1996294⟩)⟩ .empty) ⟨136, 660253, (some ⟨653858, (-3170125), (-750185), 1957065⟩)⟩ (.node .empty ⟨137, 664657, (some ⟨657894, (-3113740), (-746347), 1919064⟩)⟩ .empty)) ⟨138, 669083, (some ⟨661696, (-3058906), (-742429), 1882239⟩)⟩ (.node (.node .empty ⟨139, 673524, (some ⟨665277, (-3005564), (-738439), 1846542⟩)⟩ .empty) ⟨140, 677973, (some ⟨663972, (-2926882), (-729209), 1794270⟩)⟩ (.node .empty ⟨141, 682416, (some ⟨662525, (-2851346), (-720090), 1744261⟩)⟩ .empty)))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨133, 647251, (some ⟨631003, (-3284322), (-750092), 2035295⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨133, 647251, (some ⟨631003, (-3284322), (-750092), 2035295⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨112, 571769, (some ⟨328079, (-3139398), (-568734), 1957377⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨112, 571769, (some ⟨328079, (-3139398), (-568734), 1957377⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node (.node .empty ⟨143, 691256, (some ⟨654832, (-2685847), (-697439), 1635325⟩)⟩ .empty) ⟨144, 695628, (some ⟨644477, (-2575727), (-679598), 1563256⟩)⟩ .empty) ⟨145, 699954, (some ⟨638583, (-2493089), (-666863), 1509364⟩)⟩ (.node .empty ⟨146, 704215, (some ⟨624713, (-2375779), (-646068), 1433104⟩)⟩ .empty)) ⟨147, 708402, (some ⟨611450, (-2266933), (-626331), 1362611⟩)⟩ (.node (.node .empty ⟨148, 712505, (some ⟨598755, (-2165733), (-607578), 1297308⟩)⟩ .empty) ⟨149, 716495, (some ⟨579673, (-2040979), (-582691), 1217033⟩)⟩ (.node .empty ⟨150, 720369, (some ⟨555384, (-1899946), (-553023), 1126596⟩)⟩ .empty)))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨152, 727697, (some ⟨509595, (-1649219), (-498093), 966830⟩)⟩ .empty) ⟨153, 731120, (some ⟨480681, (-1509403), (-465465), 878217⟩)⟩ (.node .empty ⟨154, 734352, (some ⟨452479, (-1379122), (-434113), 796027⟩)⟩ .empty)) ⟨155, 737390, (some ⟨419387, (-1237657), (-398606), 707138⟩)⟩ (.node (.node .empty ⟨156, 740216, (some ⟨387036, (-1105993), (-364436), 624832⟩)⟩ .empty) ⟨157, 742815, (some ⟨351642, (-970975), (-327990), 540837⟩)⟩ (.node .empty ⟨158, 745175, (some ⟨314328, (-837097), (-290392), 458013⟩)⟩ .empty)))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨151, 724110, (some ⟨533001, (-1773644), (-525815), 1045960⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨151, 724110, (some ⟨533001, (-1773644), (-525815), 1045960⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨160, 749136, (some ⟨238141, (-587042), (-215766), 304800⟩)⟩ .empty) ⟨161, 750723, (some ⟨200317, (-473801), (-179705), 236188⟩)⟩ (.node .empty ⟨162, 752051, (some ⟨162169, (-366886), (-144014), 171956⟩)⟩ .empty)) ⟨163, 753095, (some ⟨124901, (-269397), (-109773), 113970⟩)⟩ (.node (.node .empty ⟨164, 753921, (some ⟨108036, (-226127), (-94097), 88565⟩)⟩ .empty) ⟨165, 754720, (some ⟨110147, (-227333), (-95519), 90144⟩)⟩ (.node .empty ⟨166, 755118, (some ⟨34661, (-70555), (-29933), 1⟩)⟩ .empty)))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨168, 755609, (some ⟨35124, (-69593), (-30103), 1⟩)⟩ .empty) ⟨169, 755850, (some ⟨35398, (-69466), (-30130), 1⟩)⟩ (.node .empty ⟨170, 756088, (some ⟨35560, (-68635), (-30272), 1⟩)⟩ .empty)) ⟨171, 756324, (some ⟨35827, (-68509), (-30298), 0⟩)⟩ (.node (.node .empty ⟨172, 756556, (some ⟨35970, (-67680), (-30439), 0⟩)⟩ .empty) ⟨173, 756786, (some ⟨36230, (-67556), (-30465), 0⟩)⟩ (.node .empty ⟨1187, 756901, (some ⟨10940, (-58346), (-11198), 0⟩)⟩ .empty)))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨167, 755364, (some ⟨34941, (-70426), (-29960), 0⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨167, 755364, (some ⟨34941, (-70426), (-29960), 0⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨159, 747285, (some ⟨276519, (-709193), (-253005), 379382⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨159, 747285, (some ⟨276519, (-709193), (-253005), 379382⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨142, 686850, (some ⟨656453, (-2754512), (-706200), 1680451⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨142, 686850, (some ⟨656453, (-2754512), (-706200), 1680451⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨70, 495794, (some ⟨(-134616), (-1908391), (-202635), 1162489⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨70, 495794, (some ⟨(-134616), (-1908391), (-202635), 1162489⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-30), 455736, (some ⟨(-393835), (-737637), 24575, 395310⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-30), 455736, (some ⟨(-393835), (-737637), 24575, 395310⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2llllll : Staircase := (.node (.node (.node .empty ⟨(-619), (-86198), (some ⟨10940, (-58346), (-11198), 0⟩)⟩ .empty) ⟨(-558), (-86171), (some ⟨10940, (-58346), (-11198), 0⟩)⟩ .empty) ⟨(-531), (-86044), (some ⟨11187, (-57376), (-11792), 0⟩)⟩ (.node (.node .empty ⟨(-518), (-85904), (some ⟨10911, (-57661), (-11570), 0⟩)⟩ .empty) ⟨(-505), (-85699), (some ⟨11088, (-56566), (-12217), 0⟩)⟩ .empty))
private theorem g2llllll_ok : g2llllll.pass checker2 = true := by decide +kernel
def g2lllllr : Staircase := (.node (.node (.node .empty ⟨(-472), (-84848), (some ⟨12238, (-55131), (-14577), 740⟩)⟩ .empty) ⟨(-462), (-84314), (some ⟨13488, (-61322), (-16225), 5462⟩)⟩ .empty) ⟨(-445), (-83111), (some ⟨16061, (-73609), (-19693), 15011⟩)⟩ (.node .empty ⟨(-433), (-82250), (some ⟨18339, (-84572), (-22749), 23497⟩)⟩ .empty))
private theorem g2lllllr_ok : g2lllllr.pass checker2 = true := by decide +kernel
def g2lllll : Staircase := .node g2llllll ⟨(-485), (-85336), (some ⟨10673, (-56650), (-12075), 0⟩)⟩ g2lllllr
private theorem g2lllll_point : checker2 ⟨(-485), (-85336), (some ⟨10673, (-56650), (-12075), 0⟩)⟩ = true := by decide +kernel
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllll_point,g2llllll_ok⟩,g2lllllr_ok⟩
def g2llllrl : Staircase := (.node (.node (.node .empty ⟨(-403), (-79084), (some ⟨26198, (-119655), (-33873), 51870⟩)⟩ .empty) ⟨(-389), (-76925), (some ⟨31956, (-145388), (-41636), 72106⟩)⟩ .empty) ⟨(-377), (-74446), (some ⟨37739, (-169746), (-50136), 92482⟩)⟩ (.node (.node .empty ⟨(-365), (-71096), (some ⟨44991, (-199771), (-60996), 117953⟩)⟩ .empty) ⟨(-352), (-66357), (some ⟨55625, (-245506), (-76547), 155850⟩)⟩ .empty))
private theorem g2llllrl_ok : g2llllrl.pass checker2 = true := by decide +kernel
def g2llllrr : Staircase := (.node (.node (.node .empty ⟨(-334), (-55138), (some ⟨74486, (-317373), (-107111), 221059⟩)⟩ .empty) ⟨(-327), (-49721), (some ⟨83579, (-349977), (-122820), 252369⟩)⟩ .empty) ⟨(-320), (-43925), (some ⟨94062, (-387023), (-141411), 288653⟩)⟩ (.node .empty ⟨(-314), (-37169), (some ⟨104076, (-421265), (-159962), 323487⟩)⟩ .empty))
private theorem g2llllrr_ok : g2llllrr.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := .node g2llllrl ⟨(-342), (-60897), (some ⟨65305, (-283001), (-91961), 189374⟩)⟩ g2llllrr
private theorem g2llllr_point : checker2 ⟨(-342), (-60897), (some ⟨65305, (-283001), (-91961), 189374⟩)⟩ = true := by decide +kernel
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llllr_point,g2llllrl_ok⟩,g2llllrr_ok⟩
def g2llll : Staircase := .node g2lllll ⟨(-417), (-80572), (some ⟨22101, (-101998), (-27934), 37281⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-417), (-80572), (some ⟨22101, (-101998), (-27934), 37281⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrll : Staircase := (.node (.node (.node .empty ⟨(-304), (-23126), (some ⟨120174, (-466033), (-195719), 379876⟩)⟩ .empty) ⟨(-299), (-14380), (some ⟨127958, (-483700), (-216271), 408258⟩)⟩ .empty) ⟨(-294), (-4090), (some ⟨136150, (-502113), (-239274), 439404⟩)⟩ (.node (.node .empty ⟨(-290), 5235, (some ⟨140174, (-503904), (-257391), 457610⟩)⟩ .empty) ⟨(-286), 15692, (some ⟨143280, (-501815), (-276343), 474758⟩)⟩ .empty))
private theorem g2lllrll_ok : g2lllrll.pass checker2 = true := by decide +kernel
def g2lllrlr : Staircase := (.node (.node (.node .empty ⟨(-279), 36891, (some ⟨141949, (-469042), (-307491), 487987⟩)⟩ .empty) ⟨(-276), 47134, (some ⟨134920, (-433540), (-316556), 479483⟩)⟩ .empty) ⟨(-273), 58206, (some ⟨126984, (-397885), (-325463), 470936⟩)⟩ (.node .empty ⟨(-270), 69828, (some ⟨113146, (-344988), (-329301), 449327⟩)⟩ .empty))
private theorem g2lllrlr_ok : g2lllrlr.pass checker2 = true := by decide +kernel
def g2lllrl : Staircase := .node g2lllrll ⟨(-282), 27335, (some ⟨144648, (-489678), (-295331), 486340⟩)⟩ g2lllrlr
private theorem g2lllrl_point : checker2 ⟨(-282), 27335, (some ⟨144648, (-489678), (-295331), 486340⟩)⟩ = true := by decide +kernel
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrl_point,g2lllrll_ok⟩,g2lllrlr_ok⟩
def g2lllrrl : Staircase := (.node (.node (.node .empty ⟨(-266), 86633, (some ⟨92023, (-271820), (-332268), 417227⟩)⟩ .empty) ⟨(-264), 95283, (some ⟨74388, (-218597), (-326577), 386796⟩)⟩ .empty) ⟨(-262), 104335, (some ⟨59145, (-175837), (-323307), 363882⟩)⟩ (.node .empty ⟨(-260), 113561, (some ⟨40997, (-128497), (-316679), 335780⟩)⟩ .empty))
private theorem g2lllrrl_ok : g2lllrrl.pass checker2 = true := by decide +kernel
def g2lllrrr : Staircase := (.node (.node (.node .empty ⟨(-256), 133659, (some ⟨28247, (-99206), (-329963), 336105⟩)⟩ .empty) ⟨(-254), 144037, (some ⟨(-4271), (-26290), (-307087), 281094⟩)⟩ .empty) ⟨(-252), 153921, (some ⟨(-22636), 9147, (-299653), 258683⟩)⟩ (.node .empty ⟨(-251), 159429, (some ⟨(-23043), 9267, (-306471), 265501⟩)⟩ .empty))
private theorem g2lllrrr_ok : g2lllrrr.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := .node g2lllrrl ⟨(-258), 123433, (some ⟨34760, (-113886), (-323263), 335873⟩)⟩ g2lllrrr
private theorem g2lllrr_point : checker2 ⟨(-258), 123433, (some ⟨34760, (-113886), (-323263), 335873⟩)⟩ = true := by decide +kernel
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrr_point,g2lllrrl_ok⟩,g2lllrrr_ok⟩
def g2lllr : Staircase := .node g2lllrl ⟨(-268), 78239, (some ⟨107018, (-320745), (-335069), 443033⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-268), 78239, (some ⟨107018, (-320745), (-335069), 443033⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-309), (-30649), (some ⟨112699, (-448560), (-177250), 353615⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-309), (-30649), (some ⟨112699, (-448560), (-177250), 353615⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrlll : Staircase := (.node (.node (.node .empty ⟨(-249), 170867, (some ⟨(-23893), 9518, (-320723), 279753⟩)⟩ .empty) ⟨(-248), 174510, (some ⟨(-82393), 34478, (-246645), 205675⟩)⟩ .empty) ⟨(-247), 178547, (some ⟨(-233531), 98680, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-246), 180911, (some ⟨(-235611), 98982, (-40970), 0⟩)⟩ .empty) ⟨(-245), 183289, (some ⟨(-237674), 99238, (-40970), 0⟩)⟩ .empty))
private theorem g2llrlll_ok : g2llrlll.pass checker2 = true := by decide +kernel
def g2llrllr : Staircase := (.node (.node (.node .empty ⟨(-243), 188592, (some ⟨(-247584), 82890, (-30283), 0⟩)⟩ .empty) ⟨(-242), 190802, (some ⟨(-249516), 83079, (-30241), 0⟩)⟩ .empty) ⟨(-241), 193012, (some ⟨(-251885), 83354, (-29849), 0⟩)⟩ (.node .empty ⟨(-240), 194762, (some ⟨(-260859), 64128, (-17184), 0⟩)⟩ .empty))
private theorem g2llrllr_ok : g2llrllr.pass checker2 = true := by decide +kernel
def g2llrll : Staircase := .node g2llrlll ⟨(-244), 185673, (some ⟨(-239747), 99527, (-40970), 0⟩)⟩ g2llrllr
private theorem g2llrll_point : checker2 ⟨(-244), 185673, (some ⟨(-239747), 99527, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrll_point,g2llrlll_ok⟩,g2llrllr_ok⟩
def g2llrlrl : Staircase := (.node (.node (.node .empty ⟨(-238), 198601, (some ⟨(-271616), 45233, (-4225), 0⟩)⟩ .empty) ⟨(-237), 200420, (some ⟨(-273621), 45140, (-3747), 0⟩)⟩ .empty) ⟨(-236), 202232, (some ⟨(-275695), 45008, (-3198), 0⟩)⟩ (.node .empty ⟨(-235), 204041, (some ⟨(-277037), 44624, (-3206), 0⟩)⟩ .empty))
private theorem g2llrlrl_ok : g2llrlrl.pass checker2 = true := by decide +kernel
def g2llrlrr : Staircase := (.node (.node (.node .empty ⟨(-233), 207445, (some ⟨(-282744), 42100, 0, 0⟩)⟩ .empty) ⟨(-232), 209172, (some ⟨(-283784), 40982, 0, 0⟩)⟩ .empty) ⟨(-231), 210819, (some ⟨(-283721), 37291, 0, 0⟩)⟩ (.node .empty ⟨(-230), 212616, (some ⟨(-284896), 36704, 0, 0⟩)⟩ .empty))
private theorem g2llrlrr_ok : g2llrlrr.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := .node g2llrlrl ⟨(-234), 205841, (some ⟨(-280651), 44962, (-1463), 0⟩)⟩ g2llrlrr
private theorem g2llrlr_point : checker2 ⟨(-234), 205841, (some ⟨(-280651), 44962, (-1463), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrlr_point,g2llrlrl_ok⟩,g2llrlrr_ok⟩
def g2llrl : Staircase := .node g2llrll ⟨(-239), 196777, (some ⟨(-269634), 45269, (-4668), 0⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-239), 196777, (some ⟨(-269634), 45269, (-4668), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrll : Staircase := (.node (.node (.node .empty ⟨(-228), 216210, (some ⟨(-287121), 35355, 0, 0⟩)⟩ .empty) ⟨(-227), 217987, (some ⟨(-287619), 33467, 0, 0⟩)⟩ .empty) ⟨(-226), 219742, (some ⟨(-290432), 24103, 4906, 0⟩)⟩ (.node (.node .empty ⟨(-225), 221182, (some ⟨(-302923), (-55271), 42148, 5784⟩)⟩ .empty) ⟨(-224), 221902, (some ⟨(-294213), (-182747), 51342, 60822⟩)⟩ .empty))
private theorem g2llrrll_ok : g2llrrll.pass checker2 = true := by decide +kernel
def g2llrrlr : Staircase := (.node (.node (.node .empty ⟨(-220), 222483, (some ⟨(-284913), (-282051), 54871, 106315⟩)⟩ .empty) ⟨(-216), 222714, (some ⟨(-280597), (-307380), 51302, 122534⟩)⟩ .empty) ⟨(-212), 222864, (some ⟨(-276729), (-325483), 47755, 134769⟩)⟩ (.node .empty ⟨(-206), 223045, (some ⟨(-273497), (-339020), 44690, 144155⟩)⟩ .empty))
private theorem g2llrrlr_ok : g2llrrlr.pass checker2 = true := by decide +kernel
def g2llrrl : Staircase := .node g2llrrll ⟨(-223), 222194, (some ⟨(-288332), (-255033), 55881, 92039⟩)⟩ g2llrrlr
private theorem g2llrrl_point : checker2 ⟨(-223), 222194, (some ⟨(-288332), (-255033), 55881, 92039⟩)⟩ = true := by decide +kernel
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrl_point,g2llrrll_ok⟩,g2llrrlr_ok⟩
def g2llrrrl : Staircase := (.node (.node (.node .empty ⟨(-194), 223375, (some ⟨(-267845), (-360169), 39156, 159294⟩)⟩ .empty) ⟨(-188), 223537, (some ⟨(-265556), (-369263), 36822, 165922⟩)⟩ .empty) ⟨(-181), 223740, (some ⟨(-262546), (-379831), 33826, 173644⟩)⟩ (.node .empty ⟨(-173), 224001, (some ⟨(-259269), (-390798), 30708, 181490⟩)⟩ .empty))
private theorem g2llrrrl_ok : g2llrrrl.pass checker2 = true := by decide +kernel
def g2llrrrr : Staircase := (.node (.node (.node .empty ⟨(-142), 225654, (some ⟨(-243056), (-448819), 14614, 223775⟩)⟩ .empty) ⟨(-129), 226320, (some ⟨(-232682), (-484663), 3935, 250602⟩)⟩ .empty) ⟨(-123), 226913, (some ⟨(-228663), (-503492), 0, 263812⟩)⟩ (.node .empty ⟨(-120), 227151, (some ⟨(-229890), (-519411), 0, 275413⟩)⟩ .empty))
private theorem g2llrrrr_ok : g2llrrrr.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := .node g2llrrrl ⟨(-161), 224504, (some ⟨(-253353), (-411038), 24821, 196345⟩)⟩ g2llrrrr
private theorem g2llrrr_point : checker2 ⟨(-161), 224504, (some ⟨(-253353), (-411038), 24821, 196345⟩)⟩ = true := by decide +kernel
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrr_point,g2llrrrl_ok⟩,g2llrrrr_ok⟩
def g2llrr : Staircase := .node g2llrrl ⟨(-200), 223212, (some ⟨(-270160), (-349551), 41621, 151534⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-200), 223212, (some ⟨(-270160), (-349551), 41621, 151534⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-229), 214412, (some ⟨(-285981), 35952, 0, 0⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-229), 214412, (some ⟨(-285981), 35952, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-250), 165078, (some ⟨(-23460), 9390, (-313494), 272524⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-250), 165078, (some ⟨(-23460), 9390, (-313494), 272524⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrllll : Staircase := (.node (.node (.node .empty ⟨(-116), 228045, (some ⟨(-231425), (-540611), 0, 290630⟩)⟩ .empty) ⟨(-114), 228746, (some ⟨(-232353), (-552170), 0, 299004⟩)⟩ .empty) ⟨(-112), 229340, (some ⟨(-230420), (-559961), (-2097), 304560⟩)⟩ (.node (.node .empty ⟨(-111), 229794, (some ⟨(-229372), (-563800), (-3195), 307263⟩)⟩ .empty) ⟨(-110), 230192, (some ⟨(-228722), (-568706), (-4072), 310826⟩)⟩ .empty))
private theorem g2lrllll_ok : g2lrllll.pass checker2 = true := by decide +kernel
def g2lrlllr : Staircase := (.node (.node (.node .empty ⟨(-108), 231029, (some ⟨(-226689), (-577369), (-6298), 316984⟩)⟩ .empty) ⟨(-107), 231454, (some ⟨(-225483), (-581519), (-7544), 319906⟩)⟩ .empty) ⟨(-106), 231889, (some ⟨(-222445), (-581238), (-9830), 319217⟩)⟩ (.node .empty ⟨(-105), 232244, (some ⟨(-221715), (-586943), (-10849), 323403⟩)⟩ .empty))
private theorem g2lrlllr_ok : g2lrlllr.pass checker2 = true := by decide +kernel
def g2lrlll : Staircase := .node g2lrllll ⟨(-109), 230547, (some ⟨(-227634), (-572882), (-5237), 313797⟩)⟩ g2lrlllr
private theorem g2lrlll_point : checker2 ⟨(-109), 230547, (some ⟨(-227634), (-572882), (-5237), 313797⟩)⟩ = true := by decide +kernel
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlll_point,g2lrllll_ok⟩,g2lrlllr_ok⟩
def g2lrllrl : Staircase := (.node (.node (.node .empty ⟨(-103), 233121, (some ⟨(-219490), (-596524), (-13283), 330196⟩)⟩ .empty) ⟨(-102), 233595, (some ⟨(-218212), (-601092), (-14603), 333392⟩)⟩ .empty) ⟨(-101), 234073, (some ⟨(-217298), (-606597), (-15701), 337301⟩)⟩ (.node (.node .empty ⟨(-100), 234565, (some ⟨(-216033), (-611654), (-17059), 340887⟩)⟩ .empty) ⟨(-99), 235062, (some ⟨(-214988), (-617289), (-18276), 344896⟩)⟩ .empty))
private theorem g2lrllrl_ok : g2lrllrl.pass checker2 = true := by decide +kernel
def g2lrllrr : Staircase := (.node (.node (.node .empty ⟨(-97), 236093, (some ⟨(-211065), (-630358), (-22833), 355330⟩)⟩ .empty) ⟨(-96), 236623, (some ⟨(-209679), (-635782), (-24313), 359177⟩)⟩ .empty) ⟨(-95), 237160, (some ⟨(-208535), (-642247), (-25702), 363867⟩)⟩ (.node .empty ⟨(-94), 237636, (some ⟨(-207103), (-648032), (-27256), 367998⟩)⟩ .empty))
private theorem g2lrllrr_ok : g2lrllrr.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := .node g2lrllrl ⟨(-98), 235575, (some ⟨(-213691), (-622555), (-19668), 348620⟩)⟩ g2lrllrr
private theorem g2lrllr_point : checker2 ⟨(-98), 235575, (some ⟨(-213691), (-622555), (-19668), 348620⟩)⟩ = true := by decide +kernel
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrllr_point,g2lrllrl_ok⟩,g2lrllrr_ok⟩
def g2lrll : Staircase := .node g2lrlll ⟨(-104), 232662, (some ⟨(-220411), (-591174), (-12169), 326355⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-104), 232662, (some ⟨(-220411), (-591174), (-12169), 326355⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrll : Staircase := (.node (.node (.node .empty ⟨(-92), 238694, (some ⟨(-202369), (-654108), (-31339), 371842⟩)⟩ .empty) ⟨(-91), 239275, (some ⟨(-200805), (-660232), (-33044), 376264⟩)⟩ .empty) ⟨(-90), 239960, (some ⟨(-199698), (-667259), (-34405), 381271⟩)⟩ (.node (.node .empty ⟨(-89), 240632, (some ⟨(-198087), (-673406), (-36127), 385653⟩)⟩ .empty) ⟨(-88), 241249, (some ⟨(-196537), (-680118), (-37837), 390453⟩)⟩ .empty))
private theorem g2lrlrll_ok : g2lrlrll.pass checker2 = true := by decide +kernel
def g2lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-86), 242628, (some ⟨(-193437), (-693982), (-41263), 400319⟩)⟩ .empty) ⟨(-85), 243421, (some ⟨(-190654), (-697309), (-43676), 402493⟩)⟩ .empty) ⟨(-84), 244037, (some ⟨(-188121), (-702276), (-45965), 405811⟩)⟩ (.node .empty ⟨(-83), 244763, (some ⟨(-186205), (-710337), (-48041), 411563⟩)⟩ .empty))
private theorem g2lrlrlr_ok : g2lrlrlr.pass checker2 = true := by decide +kernel
def g2lrlrl : Staircase := .node g2lrlrll ⟨(-87), 241888, (some ⟨(-195005), (-686917), (-39520), 395274⟩)⟩ g2lrlrlr
private theorem g2lrlrl_point : checker2 ⟨(-87), 241888, (some ⟨(-195005), (-686917), (-39520), 395274⟩)⟩ = true := by decide +kernel
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrl_point,g2lrlrll_ok⟩,g2lrlrlr_ok⟩
def g2lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-81), 246416, (some ⟨(-182469), (-727209), (-52131), 423536⟩)⟩ .empty) ⟨(-80), 247220, (some ⟨(-180453), (-735858), (-54311), 429678⟩)⟩ .empty) ⟨(-79), 248007, (some ⟨(-176730), (-736696), (-57200), 429822⟩)⟩ (.node .empty ⟨(-78), 248839, (some ⟨(-174621), (-745299), (-59442), 435908⟩)⟩ .empty))
private theorem g2lrlrrl_ok : g2lrlrrl.pass checker2 = true := by decide +kernel
def g2lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-76), 250551, (some ⟨(-170283), (-763938), (-64196), 449274⟩)⟩ .empty) ⟨(-74), 252197, (some ⟨(-164249), (-774845), (-69582), 456586⟩)⟩ .empty) ⟨(-72), 253756, (some ⟨(-159400), (-794912), (-74769), 470836⟩)⟩ (.node .empty ⟨(-70), 255379, (some ⟨(-154472), (-816365), (-80111), 486089⟩)⟩ .empty))
private theorem g2lrlrrr_ok : g2lrlrrr.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := .node g2lrlrrl ⟨(-77), 249686, (some ⟨(-172495), (-754564), (-61775), 442542⟩)⟩ g2lrlrrr
private theorem g2lrlrr_point : checker2 ⟨(-77), 249686, (some ⟨(-172495), (-754564), (-61775), 442542⟩)⟩ = true := by decide +kernel
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrr_point,g2lrlrrl_ok⟩,g2lrlrrr_ok⟩
def g2lrlr : Staircase := .node g2lrlrl ⟨(-82), 245584, (some ⟨(-184328), (-718590), (-50082), 417418⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-82), 245584, (some ⟨(-184328), (-718590), (-50082), 417418⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-93), 238124, (some ⟨(-205642), (-654058), (-28864), 372336⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-93), 238124, (some ⟨(-205642), (-654058), (-28864), 372336⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrlll : Staircase := (.node (.node (.node .empty ⟨(-66), 259012, (some ⟨(-142195), (-850179), (-92076), 509863⟩)⟩ .empty) ⟨(-64), 261084, (some ⟨(-136643), (-873591), (-98056), 526504⟩)⟩ .empty) ⟨(-62), 263247, (some ⟨(-128123), (-900540), (-107810), 548065⟩)⟩ (.node (.node .empty ⟨(-60), 265547, (some ⟨(-120649), (-914163), (-114625), 557527⟩)⟩ .empty) ⟨(-58), 268517, (some ⟨(-114297), (-940494), (-121520), 576400⟩)⟩ .empty))
private theorem g2lrrlll_ok : g2lrrlll.pass checker2 = true := by decide +kernel
def g2lrrllr : Staircase := (.node (.node (.node .empty ⟨(-53), 275295, (some ⟨(-95557), (-996168), (-140427), 616357⟩)⟩ .empty) ⟨(-50), 279465, (some ⟨(-83009), (-1026774), (-152705), 638475⟩)⟩ .empty) ⟨(-47), 284685, (some ⟨(-70791), (-1072890), (-165871), 671904⟩)⟩ (.node .empty ⟨(-44), 290165, (some ⟨(-57183), (-1106655), (-179210), 696255⟩)⟩ .empty))
private theorem g2lrrllr_ok : g2lrrllr.pass checker2 = true := by decide +kernel
def g2lrrll : Staircase := .node g2lrrlll ⟨(-56), 271311, (some ⟨(-107263), (-967237), (-129123), 595831⟩)⟩ g2lrrllr
private theorem g2lrrll_point : checker2 ⟨(-56), 271311, (some ⟨(-107263), (-967237), (-129123), 595831⟩)⟩ = true := by decide +kernel
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrll_point,g2lrrlll_ok⟩,g2lrrllr_ok⟩
def g2lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-36), 304718, (some ⟨(-17071), (-1216374), (-219876), 776636⟩)⟩ .empty) ⟨(-32), 313224, (some ⟨5302, (-1275810), (-242620), 820551⟩)⟩ .empty) ⟨(-28), 322418, (some ⟨28981, (-1320117), (-265495), 853956⟩)⟩ (.node .empty ⟨(-24), 332347, (some ⟨54812, (-1387523), (-292074), 904549⟩)⟩ .empty))
private theorem g2lrrlrl_ok : g2lrrlrl.pass checker2 = true := by decide +kernel
def g2lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-16), 355449, (some ⟨109639, (-1489252), (-346167), 983656⟩)⟩ .empty) ⟨(-12), 368411, (some ⟨138778, (-1542844), (-375060), 1025711⟩)⟩ .empty) ⟨(-8), 382785, (some ⟨167580, (-1573610), (-402698), 1052940⟩)⟩ (.node .empty ⟨(-4), 397300, (some ⟨196385, (-1605923), (-430425), 1081276⟩)⟩ .empty))
private theorem g2lrrlrr_ok : g2lrrlrr.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := .node g2lrrlrl ⟨(-20), 343430, (some ⟨81548, (-1437732), (-318383), 943326⟩)⟩ g2lrrlrr
private theorem g2lrrlr_point : checker2 ⟨(-20), 343430, (some ⟨81548, (-1437732), (-318383), 943326⟩)⟩ = true := by decide +kernel
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrlr_point,g2lrrlrl_ok⟩,g2lrrlrr_ok⟩
def g2lrrl : Staircase := .node g2lrrll ⟨(-40), 296690, (some ⟨(-37881), (-1159612), (-198721), 734919⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-40), 296690, (some ⟨(-37881), (-1159612), (-198721), 734919⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrll : Staircase := (.node (.node (.node .empty ⟨2, 419408, (some ⟨234689, (-1613230), (-465602), 1095911⟩)⟩ .empty) ⟨5, 432700, (some ⟨252143, (-1615419), (-481289), 1101446⟩)⟩ .empty) ⟨8, 446622, (some ⟨264681, (-1589819), (-491066), 1087666⟩)⟩ (.node (.node .empty ⟨10, 455818, (some ⟨270535, (-1565157), (-494671), 1072536⟩)⟩ .empty) ⟨12, 464310, (some ⟨271504, (-1515983), (-492690), 1040564⟩)⟩ .empty))
private theorem g2lrrrll_ok : g2lrrrll.pass checker2 = true := by decide +kernel
def g2lrrrlr : Staircase := (.node (.node (.node .empty ⟨16, 483123, (some ⟨268291, (-1419977), (-483062), 975243⟩)⟩ .empty) ⟨17, 487892, (some ⟨266263, (-1396684), (-479203), 958441⟩)⟩ .empty) ⟨18, 492420, (some ⟨260078, (-1352435), (-470827), 927756⟩)⟩ (.node .empty ⟨19, 497335, (some ⟨253538, (-1310084), (-462072), 897984⟩)⟩ .empty))
private theorem g2lrrrlr_ok : g2lrrrlr.pass checker2 = true := by decide +kernel
def g2lrrrl : Staircase := .node g2lrrrll ⟨14, 473283, (some ⟨270854, (-1468016), (-488960), 1008494⟩)⟩ g2lrrrlr
private theorem g2lrrrl_point : checker2 ⟨14, 473283, (some ⟨270854, (-1468016), (-488960), 1008494⟩)⟩ = true := by decide +kernel
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrl_point,g2lrrrll_ok⟩,g2lrrrlr_ok⟩
def g2lrrrrl : Staircase := (.node (.node (.node .empty ⟨21, 506047, (some ⟨235308, (-1211395), (-438953), 827951⟩)⟩ .empty) ⟨22, 510288, (some ⟨227536, (-1173484), (-428819), 799993⟩)⟩ .empty) ⟨23, 514773, (some ⟨215388, (-1120051), (-413908), 761029⟩)⟩ (.node .empty ⟨24, 518820, (some ⟨200106, (-1054596), (-395868), 714335⟩)⟩ .empty))
private theorem g2lrrrrl_ok : g2lrrrrl.pass checker2 = true := by decide +kernel
def g2lrrrrr : Staircase := (.node (.node (.node .empty ⟨26, 527174, (some ⟨169217, (-936571), (-359285), 627708⟩)⟩ .empty) ⟨27, 531204, (some ⟨151014, (-871561), (-338183), 580034⟩)⟩ .empty) ⟨28, 535185, (some ⟨130246, (-801651), (-314357), 528428⟩)⟩ (.node .empty ⟨29, 538923, (some ⟨107992, (-728913), (-289204), 475113⟩)⟩ .empty))
private theorem g2lrrrrr_ok : g2lrrrrr.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := .node g2lrrrrl ⟨25, 523164, (some ⟨184849, (-993998), (-377821), 670313⟩)⟩ g2lrrrrr
private theorem g2lrrrr_point : checker2 ⟨25, 523164, (some ⟨184849, (-993998), (-377821), 670313⟩)⟩ = true := by decide +kernel
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrr_point,g2lrrrrl_ok⟩,g2lrrrrr_ok⟩
def g2lrrr : Staircase := .node g2lrrrl ⟨20, 501846, (some ⟨246342, (-1268926), (-452535), 868402⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨20, 501846, (some ⟨246342, (-1268926), (-452535), 868402⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-1), 407216, (some ⟨218552, (-1635360), (-451999), 1106153⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-1), 407216, (some ⟨218552, (-1635360), (-451999), 1106153⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-68), 257079, (some ⟨(-149089), (-838037), (-85886), 501592⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-68), 257079, (some ⟨(-149089), (-838037), (-85886), 501592⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-118), 227614, (some ⟨(-230132), (-527353), 0, 280625⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-118), 227614, (some ⟨(-230132), (-527353), 0, 280625⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlllll : Staircase := (.node (.node (.node .empty ⟨31, 545952, (some ⟨71243, (-591416), (-250814), 384641⟩)⟩ .empty) ⟨32, 549536, (some ⟨44876, (-517052), (-221638), 329249⟩)⟩ .empty) ⟨33, 552674, (some ⟨29530, (-483296), (-202963), 299134⟩)⟩ (.node (.node .empty ⟨34, 555426, (some ⟨21706, (-475634), (-191228), 285054⟩)⟩ .empty) ⟨35, 558029, (some ⟨13806, (-468008), (-179179), 270693⟩)⟩ .empty))
private theorem g2rlllll_ok : g2rlllll.pass checker2 = true := by decide +kernel
def g2rllllr : Staircase := (.node (.node (.node .empty ⟨37, 562387, (some ⟨(-22498), (-385820), (-135379), 200024⟩)⟩ .empty) ⟨38, 564377, (some ⟨(-31987), (-374709), (-121275), 182658⟩)⟩ .empty) ⟨39, 566291, (some ⟨(-56671), (-311375), (-93930), 135360⟩)⟩ (.node .empty ⟨40, 568042, (some ⟨(-56060), (-310496), (-93117), 134004⟩)⟩ .empty))
private theorem g2rllllr_ok : g2rllllr.pass checker2 = true := by decide +kernel
def g2rllll : Staircase := .node g2rlllll ⟨36, 560411, (some ⟨1442, (-445594), (-162708), 246909⟩)⟩ g2rllllr
private theorem g2rllll_point : checker2 ⟨36, 560411, (some ⟨1442, (-445594), (-162708), 246909⟩)⟩ = true := by decide +kernel
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllll_point,g2rlllll_ok⟩,g2rllllr_ok⟩
def g2rlllrl : Staircase := (.node (.node (.node .empty ⟨42, 571035, (some ⟨(-71424), (-297346), (-68195), 105655⟩)⟩ .empty) ⟨43, 572465, (some ⟨(-69430), (-297509), (-68829), 105986⟩)⟩ .empty) ⟨44, 573893, (some ⟨(-67543), (-297600), (-69319), 106161⟩)⟩ (.node (.node .empty ⟨45, 575317, (some ⟨(-65625), (-297712), (-69853), 106388⟩)⟩ .empty) ⟨46, 576355, (some ⟨(-79802), (-251006), (-55573), 77806⟩)⟩ .empty))
private theorem g2rlllrl_ok : g2rlllrl.pass checker2 = true := by decide +kernel
def g2rlllrr : Staircase := (.node (.node (.node .empty ⟨48, 578743, (some ⟨(-98190), (-190830), (-36611), 41267⟩)⟩ .empty) ⟨49, 579768, (some ⟨(-121068), (-134401), (-13193), 2950⟩)⟩ .empty) ⟨50, 580707, (some ⟨(-121918), (-136229), (-9743), 0⟩)⟩ (.node .empty ⟨51, 581626, (some ⟨(-120688), (-135862), (-9984), 0⟩)⟩ .empty))
private theorem g2rlllrr_ok : g2rlllrr.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := .node g2rlllrl ⟨47, 577594, (some ⟨(-82189), (-239620), (-52266), 70920⟩)⟩ g2rlllrr
private theorem g2rlllr_point : checker2 ⟨47, 577594, (some ⟨(-82189), (-239620), (-52266), 70920⟩)⟩ = true := by decide +kernel
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlllr_point,g2rlllrl_ok⟩,g2rlllrr_ok⟩
def g2rlll : Staircase := .node g2rllll ⟨41, 569592, (some ⟨(-68158), (-300824), (-74716), 113237⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨41, 569592, (some ⟨(-68158), (-300824), (-74716), 113237⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrll : Staircase := (.node (.node (.node .empty ⟨53, 583397, (some ⟨(-118252), (-135116), (-10461), 0⟩)⟩ .empty) ⟨54, 584292, (some ⟨(-117048), (-134737), (-10698), 0⟩)⟩ .empty) ⟨55, 585191, (some ⟨(-115853), (-134354), (-10934), 0⟩)⟩ (.node (.node .empty ⟨56, 586101, (some ⟨(-114666), (-133968), (-11169), 0⟩)⟩ .empty) ⟨57, 586976, (some ⟨(-113488), (-133578), (-11402), 0⟩)⟩ .empty))
private theorem g2rllrll_ok : g2rllrll.pass checker2 = true := by decide +kernel
def g2rllrlr : Staircase := (.node (.node (.node .empty ⟨59, 588708, (some ⟨(-111160), (-132787), (-11864), 0⟩)⟩ .empty) ⟨60, 589559, (some ⟨(-110009), (-132386), (-12093), 0⟩)⟩ .empty) ⟨61, 590384, (some ⟨(-113681), (-130324), (-8677), 0⟩)⟩ (.node .empty ⟨62, 591149, (some ⟨(-122863), (-125826), (-1463), 0⟩)⟩ .empty))
private theorem g2rllrlr_ok : g2rllrlr.pass checker2 = true := by decide +kernel
def g2rllrl : Staircase := .node g2rllrll ⟨58, 587814, (some ⟨(-112319), (-133184), (-11633), 0⟩)⟩ g2rllrlr
private theorem g2rllrl_point : checker2 ⟨58, 587814, (some ⟨(-112319), (-133184), (-11633), 0⟩)⟩ = true := by decide +kernel
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrl_point,g2rllrll_ok⟩,g2rllrlr_ok⟩
def g2rllrrl : Staircase := (.node (.node (.node .empty ⟨64, 592550, (some ⟨(-123570), (-124222), 0, 0⟩)⟩ .empty) ⟨65, 593236, (some ⟨(-122889), (-123920), 0, 0⟩)⟩ .empty) ⟨66, 593914, (some ⟨(-122217), (-123622), 0, 0⟩)⟩ (.node .empty ⟨67, 594582, (some ⟨(-121553), (-123328), 0, 0⟩)⟩ .empty))
private theorem g2rllrrl_ok : g2rllrrl.pass checker2 = true := by decide +kernel
def g2rllrrr : Staircase := (.node (.node (.node .empty ⟨69, 595893, (some ⟨(-120252), (-122756), 0, 0⟩)⟩ .empty) ⟨70, 596527, (some ⟨(-119884), (-128547), 0, 4289⟩)⟩ .empty) ⟨71, 597129, (some ⟨(-119820), (-136203), 0, 10106⟩)⟩ (.node .empty ⟨72, 597692, (some ⟨(-120121), (-145063), 0, 17059⟩)⟩ .empty))
private theorem g2rllrrr_ok : g2rllrrr.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := .node g2rllrrl ⟨68, 595242, (some ⟨(-120898), (-123040), 0, 0⟩)⟩ g2rllrrr
private theorem g2rllrr_point : checker2 ⟨68, 595242, (some ⟨(-120898), (-123040), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrr_point,g2rllrrl_ok⟩,g2rllrrr_ok⟩
def g2rllr : Staircase := .node g2rllrl ⟨63, 591855, (some ⟨(-124260), (-124529), 0, 0⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨63, 591855, (some ⟨(-124260), (-124529), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨52, 582510, (some ⟨(-119466), (-135491), (-10223), 0⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨52, 582510, (some ⟨(-119466), (-135491), (-10223), 0⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrlll : Staircase := (.node (.node (.node .empty ⟨77, 598352, (some ⟨(-164066), (-209687), 25609, 73448⟩)⟩ .empty) ⟨89, 598495, (some ⟨(-162518), (-221905), 23631, 82519⟩)⟩ .empty) ⟨105, 598646, (some ⟨(-159182), (-235244), 20265, 92212⟩)⟩ (.node (.node .empty ⟨115, 598768, (some ⟨(-156614), (-244710), 17683, 99139⟩)⟩ .empty) ⟨127, 598944, (some ⟨(-152965), (-258242), 14054, 108958⟩)⟩ .empty))
private theorem g2rlrlll_ok : g2rlrlll.pass checker2 = true := by decide +kernel
def g2rlrllr : Staircase := (.node (.node (.node .empty ⟨162, 599811, (some ⟨(-138482), (-323706), 0, 154762⟩)⟩ .empty) ⟨171, 600491, (some ⟨(-137896), (-351714), 0, 171612⟩)⟩ .empty) ⟨177, 601379, (some ⟨(-135986), (-368209), (-414), 179952⟩)⟩ (.node .empty ⟨181, 602112, (some ⟨(-130576), (-377639), (-4417), 185488⟩)⟩ .empty))
private theorem g2rlrllr_ok : g2rlrllr.pass checker2 = true := by decide +kernel
def g2rlrll : Staircase := .node g2rlrlll ⟨147, 599401, (some ⟨(-144258), (-290542), 5394, 132367⟩)⟩ g2rlrllr
private theorem g2rlrll_point : checker2 ⟨147, 599401, (some ⟨(-144258), (-290542), 5394, 132367⟩)⟩ = true := by decide +kernel
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrll_point,g2rlrlll_ok⟩,g2rlrllr_ok⟩
def g2rlrlrl : Staircase := (.node (.node (.node .empty ⟨188, 603609, (some ⟨(-120895), (-399562), (-11978), 199642⟩)⟩ .empty) ⟨191, 604402, (some ⟨(-116647), (-409176), (-15142), 205697⟩)⟩ .empty) ⟨193, 604918, (some ⟨(-112922), (-412791), (-17690), 207549⟩)⟩ (.node .empty ⟨195, 605369, (some ⟨(-109667), (-418592), (-20016), 211089⟩)⟩ .empty))
private theorem g2rlrlrl_ok : g2rlrlrl.pass checker2 = true := by decide +kernel
def g2rlrlrr : Staircase := (.node (.node (.node .empty ⟨199, 606518, (some ⟨(-103720), (-433981), (-24442), 221044⟩)⟩ .empty) ⟨200, 606845, (some ⟨(-100827), (-435144), (-26671), 221947⟩)⟩ .empty) ⟨201, 607178, (some ⟨(-99356), (-439568), (-27796), 224871⟩)⟩ (.node .empty ⟨202, 607517, (some ⟨(-97843), (-443964), (-28946), 227766⟩)⟩ .empty))
private theorem g2rlrlrr_ok : g2rlrlrr.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := .node g2rlrlrl ⟨197, 605877, (some ⟨(-106549), (-425384), (-22285), 215384⟩)⟩ g2rlrlrr
private theorem g2rlrlr_point : checker2 ⟨197, 605877, (some ⟨(-106549), (-425384), (-22285), 215384⟩)⟩ = true := by decide +kernel
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrlr_point,g2rlrlrl_ok⟩,g2rlrlrr_ok⟩
def g2rlrl : Staircase := .node g2rlrll ⟨185, 602987, (some ⟨(-125532), (-389912), (-8263), 193189⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨185, 602987, (some ⟨(-125532), (-389912), (-8263), 193189⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrll : Staircase := (.node (.node (.node .empty ⟨204, 608215, (some ⟨(-94744), (-453238), (-31313), 233891⟩)⟩ .empty) ⟨205, 608573, (some ⟨(-93151), (-457943), (-32527), 236996⟩)⟩ .empty) ⟨206, 608938, (some ⟨(-91515), (-462620), (-33766), 240073⟩)⟩ (.node (.node .empty ⟨207, 609309, (some ⟨(-89102), (-463137), (-35291), 240013⟩)⟩ .empty) ⟨208, 609685, (some ⟨(-87445), (-468010), (-36550), 243229⟩)⟩ .empty))
private theorem g2rlrrll_ok : g2rlrrll.pass checker2 = true := by decide +kernel
def g2rlrrlr : Staircase := (.node (.node (.node .empty ⟨210, 610455, (some ⟨(-84061), (-478017), (-39123), 249839⟩)⟩ .empty) ⟨211, 610849, (some ⟨(-82351), (-483273), (-40432), 253322⟩)⟩ .empty) ⟨212, 611254, (some ⟨(-80564), (-488455), (-41786), 256739⟩)⟩ (.node .empty ⟨213, 611665, (some ⟨(-78055), (-489024), (-43357), 256714⟩)⟩ .empty))
private theorem g2rlrrlr_ok : g2rlrrlr.pass checker2 = true := by decide +kernel
def g2rlrrl : Staircase := .node g2rlrrll ⟨209, 610067, (some ⟨(-85765), (-472970), (-37827), 246504⟩)⟩ g2rlrrlr
private theorem g2rlrrl_point : checker2 ⟨209, 610067, (some ⟨(-85765), (-472970), (-37827), 246504⟩)⟩ = true := by decide +kernel
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrl_point,g2rlrrll_ok⟩,g2rlrrlr_ok⟩
def g2rlrrrl : Staircase := (.node (.node (.node .empty ⟨215, 612504, (some ⟨(-74376), (-499837), (-46149), 263855⟩)⟩ .empty) ⟨216, 612935, (some ⟨(-72487), (-505331), (-47579), 267479⟩)⟩ .empty) ⟨217, 613372, (some ⟨(-70554), (-510799), (-49034), 271079⟩)⟩ (.node .empty ⟨218, 613817, (some ⟨(-68593), (-516367), (-50510), 274746⟩)⟩ .empty))
private theorem g2rlrrrl_ok : g2rlrrrl.pass checker2 = true := by decide +kernel
def g2rlrrrr : Staircase := (.node (.node (.node .empty ⟨220, 614730, (some ⟨(-63961), (-522496), (-53636), 278376⟩)⟩ .empty) ⟨221, 615198, (some ⟨(-61941), (-528580), (-55174), 282405⟩)⟩ .empty) ⟨222, 615676, (some ⟨(-59822), (-534293), (-56752), 286152⟩)⟩ (.node .empty ⟨223, 616162, (some ⟨(-57727), (-540657), (-58349), 290369⟩)⟩ .empty))
private theorem g2rlrrrr_ok : g2rlrrrr.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := .node g2rlrrrl ⟨219, 614270, (some ⟨(-66587), (-521906), (-52012), 278386⟩)⟩ g2rlrrrr
private theorem g2rlrrr_point : checker2 ⟨219, 614270, (some ⟨(-66587), (-521906), (-52012), 278386⟩)⟩ = true := by decide +kernel
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrr_point,g2rlrrrl_ok⟩,g2rlrrrr_ok⟩
def g2rlrr : Staircase := .node g2rlrrl ⟨214, 612080, (some ⟨(-76237), (-494442), (-44740), 260296⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨214, 612080, (some ⟨(-76237), (-494442), (-44740), 260296⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨203, 607863, (some ⟨(-96315), (-448611), (-30116), 230840⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨203, 607863, (some ⟨(-96315), (-448611), (-30116), 230840⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨73, 598045, (some ⟨(-143192), (-177647), 13565, 45684⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨73, 598045, (some ⟨(-143192), (-177647), 13565, 45684⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrllll : Staircase := (.node (.node (.node .empty ⟨225, 617156, (some ⟨(-52841), (-547361), (-61640), 294388⟩)⟩ .empty) ⟨226, 617665, (some ⟨(-50618), (-553557), (-63304), 298467⟩)⟩ .empty) ⟨227, 618183, (some ⟨(-48373), (-560016), (-64994), 302729⟩)⟩ (.node (.node .empty ⟨228, 618710, (some ⟨(-46081), (-566459), (-66711), 306974⟩)⟩ .empty) ⟨229, 619245, (some ⟨(-43296), (-567093), (-68401), 307003⟩)⟩ .empty))
private theorem g2rrllll_ok : g2rrllll.pass checker2 = true := by decide +kernel
def g2rrlllr : Staircase := (.node (.node (.node .empty ⟨231, 620347, (some ⟨(-38498), (-580240), (-71975), 315649⟩)⟩ .empty) ⟨232, 620913, (some ⟨(-36030), (-586875), (-73806), 320006⟩)⟩ .empty) ⟨233, 621487, (some ⟨(-33170), (-587537), (-75526), 320059⟩)⟩ (.node .empty ⟨234, 622070, (some ⟨(-30648), (-594461), (-77403), 324616⟩)⟩ .empty))
private theorem g2rrlllr_ok : g2rrlllr.pass checker2 = true := by decide +kernel
def g2rrlll : Staircase := .node g2rrllll ⟨230, 619791, (some ⟨(-40909), (-573438), (-70168), 311165⟩)⟩ g2rrlllr
private theorem g2rrlll_point : checker2 ⟨230, 619791, (some ⟨(-40909), (-573438), (-70168), 311165⟩)⟩ = true := by decide +kernel
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlll_point,g2rrllll_ok⟩,g2rrlllr_ok⟩
def g2rrllrl : Staircase := (.node (.node (.node .empty ⟨236, 623267, (some ⟨(-25473), (-608581), (-81247), 333905⟩)⟩ .empty) ⟨237, 623880, (some ⟨(-22540), (-609247), (-82994), 333967⟩)⟩ .empty) ⟨238, 624503, (some ⟨(-19858), (-616651), (-84990), 338844⟩)⟩ (.node (.node .empty ⟨239, 625140, (some ⟨(-16894), (-617338), (-86743), 338929⟩)⟩ .empty) ⟨240, 625785, (some ⟨(-14117), (-624814), (-88797), 343844⟩)⟩ .empty))
private theorem g2rrllrl_ok : g2rrllrl.pass checker2 = true := by decide +kernel
def g2rrllrr : Staircase := (.node (.node (.node .empty ⟨242, 627111, (some ⟨(-8406), (-639382), (-92971), 353386⟩)⟩ .empty) ⟨243, 627790, (some ⟨(-4245), (-641134), (-96233), 355281⟩)⟩ .empty) ⟨244, 628479, (some ⟨(-1279), (-648923), (-98425), 360417⟩)⟩ (.node .empty ⟨245, 629181, (some ⟨1735, (-657061), (-100667), 365795⟩)⟩ .empty))
private theorem g2rrllrr_ok : g2rrllrr.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := .node g2rrllrl ⟨241, 626442, (some ⟨(-11286), (-632109), (-90871), 348625⟩)⟩ g2rrllrr
private theorem g2rrllr_point : checker2 ⟨241, 626442, (some ⟨(-11286), (-632109), (-90871), 348625⟩)⟩ = true := by decide +kernel
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrllr_point,g2rrllrl_ok⟩,g2rrllrr_ok⟩
def g2rrll : Staircase := .node g2rrlll ⟨235, 622663, (some ⟨(-28085), (-601528), (-79311), 329268⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨235, 622663, (some ⟨(-28085), (-601528), (-79311), 329268⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrll : Staircase := (.node (.node (.node .empty ⟨247, 630622, (some ⟨7957, (-665437), (-104745), 370950⟩)⟩ .empty) ⟨248, 631360, (some ⟨11091, (-666141), (-106557), 371079⟩)⟩ .empty) ⟨249, 632111, (some ⟨14303, (-674589), (-108928), 376653⟩)⟩ (.node (.node .empty ⟨250, 632875, (some ⟨17572, (-683233), (-111346), 382359⟩)⟩ .empty) ⟨251, 633649, (some ⟨20766, (-683937), (-113177), 382494⟩)⟩ .empty))
private theorem g2rrlrll_ok : g2rrlrll.pass checker2 = true := by decide +kernel
def g2rrlrlr : Staircase := (.node (.node (.node .empty ⟨253, 635238, (some ⟨27331, (-692714), (-117429), 387938⟩)⟩ .empty) ⟨254, 636050, (some ⟨30755, (-700772), (-119886), 393221⟩)⟩ .empty) ⟨255, 636878, (some ⟨34003, (-701464), (-121721), 393369⟩)⟩ (.node .empty ⟨256, 637718, (some ⟨37530, (-709937), (-124262), 398934⟩)⟩ .empty))
private theorem g2rrlrlr_ok : g2rrlrlr.pass checker2 = true := by decide +kernel
def g2rrlrl : Staircase := .node g2rrlrll ⟨252, 634438, (some ⟨24110, (-692015), (-115596), 387796⟩)⟩ g2rrlrlr
private theorem g2rrlrl_point : checker2 ⟨252, 634438, (some ⟨24110, (-692015), (-115596), 387796⟩)⟩ = true := by decide +kernel
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrl_point,g2rrlrll_ok⟩,g2rrlrlr_ok⟩
def g2rrlrrl : Staircase := (.node (.node (.node .empty ⟨258, 639442, (some ⟨44484, (-720032), (-128789), 405293⟩)⟩ .empty) ⟨259, 640323, (some ⟨47799, (-720738), (-130636), 405468⟩)⟩ .empty) ⟨260, 641220, (some ⟨51113, (-721437), (-132471), 405650⟩)⟩ (.node .empty ⟨261, 642129, (some ⟨54877, (-730220), (-135158), 411414⟩)⟩ .empty))
private theorem g2rrlrrl_ok : g2rrlrrl.pass checker2 = true := by decide +kernel
def g2rrlrrr : Staircase := (.node (.node (.node .empty ⟨263, 643989, (some ⟨62124, (-740549), (-139821), 417948⟩)⟩ .empty) ⟨264, 644939, (some ⟨65501, (-741239), (-141664), 418142⟩)⟩ .empty) ⟨265, 645907, (some ⟨69455, (-750246), (-144465), 424050⟩)⟩ (.node .empty ⟨267, 647876, (some ⟨76210, (-750833), (-148053), 423927⟩)⟩ .empty))
private theorem g2rrlrrr_ok : g2rrlrrr.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := .node g2rrlrrl ⟨262, 643053, (some ⟨58221, (-730913), (-136996), 411601⟩)⟩ g2rrlrrr
private theorem g2rrlrr_point : checker2 ⟨262, 643053, (some ⟨58221, (-730913), (-136996), 411601⟩)⟩ = true := by decide +kernel
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrr_point,g2rrlrrl_ok⟩,g2rrlrrr_ok⟩
def g2rrlr : Staircase := .node g2rrlrl ⟨257, 638572, (some ⟨40812, (-710645), (-126103), 399103⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨257, 638572, (some ⟨40812, (-710645), (-126103), 399103⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨246, 629893, (some ⟨4838, (-657748), (-102473), 365901⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨246, 629893, (some ⟨4838, (-657748), (-102473), 365901⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrlll : Staircase := (.node (.node (.node .empty ⟨271, 651998, (some ⟨89916, (-754343), (-155405), 425393⟩)⟩ .empty) ⟨273, 654143, (some ⟨96732, (-755666), (-158969), 425889⟩)⟩ .empty) ⟨275, 656442, (some ⟨104449, (-765230), (-163692), 431983⟩)⟩ (.node (.node .empty ⟨277, 658590, (some ⟨111858, (-759429), (-167994), 429265⟩)⟩ .empty) ⟨279, 660890, (some ⟨118676, (-760673), (-171457), 429830⟩)⟩ .empty))
private theorem g2rrrlll_ok : g2rrrlll.pass checker2 = true := by decide +kernel
def g2rrrllr : Staircase := (.node (.node (.node .empty ⟨283, 665630, (some ⟨129755, (-745217), (-175234), 419067⟩)⟩ .empty) ⟨285, 668060, (some ⟨135454, (-739954), (-177363), 415425⟩)⟩ .empty) ⟨287, 670526, (some ⟨141686, (-738664), (-180120), 414471⟩)⟩ (.node .empty ⟨289, 673028, (some ⟨145523, (-723054), (-180160), 404071⟩)⟩ .empty))
private theorem g2rrrllr_ok : g2rrrllr.pass checker2 = true := by decide +kernel
def g2rrrll : Staircase := .node g2rrrlll ⟨281, 663239, (some ⟨124337, (-753318), (-173473), 424664⟩)⟩ g2rrrllr
private theorem g2rrrll_point : checker2 ⟨281, 663239, (some ⟨124337, (-753318), (-173473), 424664⟩)⟩ = true := by decide +kernel
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrll_point,g2rrrlll_ok⟩,g2rrrllr_ok⟩
def g2rrrlrl : Staircase := (.node (.node (.node .empty ⟨293, 678073, (some ⟨151193, (-685534), (-178336), 379396⟩)⟩ .empty) ⟨295, 680600, (some ⟨155773, (-678388), (-179458), 374800⟩)⟩ .empty) ⟨296, 681869, (some ⟨155953, (-664212), (-177779), 365585⟩)⟩ (.node .empty ⟨297, 683132, (some ⟨154557, (-642896), (-174485), 351749⟩)⟩ .empty))
private theorem g2rrrlrl_ok : g2rrrlrl.pass checker2 = true := by decide +kernel
def g2rrrlrr : Staircase := (.node (.node (.node .empty ⟨299, 685628, (some ⟨155086, (-618904), (-171570), 336328⟩)⟩ .empty) ⟨300, 686872, (some ⟨157295, (-616606), (-172171), 334940⟩)⟩ .empty) ⟨301, 688106, (some ⟨154386, (-591081), (-167517), 318525⟩)⟩ (.node .empty ⟨302, 689323, (some ⟨151537, (-567059), (-163020), 303144⟩)⟩ .empty))
private theorem g2rrrlrr_ok : g2rrrlrr.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := .node g2rrrlrl ⟨298, 684384, (some ⟨154539, (-629262), (-172710), 342961⟩)⟩ g2rrrlrr
private theorem g2rrrlr_point : checker2 ⟨298, 684384, (some ⟨154539, (-629262), (-172710), 342961⟩)⟩ = true := by decide +kernel
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrlr_point,g2rrrlrl_ok⟩,g2rrrlrr_ok⟩
def g2rrrl : Staircase := .node g2rrrll ⟨291, 675544, (some ⟨149286, (-708626), (-180212), 394540⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨291, 675544, (some ⟨149286, (-708626), (-180212), 394540⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrll : Staircase := (.node (.node (.node .empty ⟨304, 691723, (some ⟨152585, (-550336), (-161034), 292655⟩)⟩ .empty) ⟨305, 692896, (some ⟨148522, (-523400), (-155489), 275519⟩)⟩ .empty) ⟨306, 694045, (some ⟨145705, (-502721), (-151288), 262444⟩)⟩ (.node (.node .empty ⟨307, 695178, (some ⟨146850, (-498410), (-151057), 259853⟩)⟩ .empty) ⟨308, 696293, (some ⟨140773, (-466227), (-143744), 239517⟩)⟩ .empty))
private theorem g2rrrrll_ok : g2rrrrll.pass checker2 = true := by decide +kernel
def g2rrrrlr : Staircase := (.node (.node (.node .empty ⟨310, 698670, (some ⟨138893, (-443943), (-139439), 225726⟩)⟩ .empty) ⟨311, 699747, (some ⟨134399, (-420553), (-133905), 211130⟩)⟩ .empty) ⟨312, 700688, (some ⟨127033, (-388305), (-125730), 191028⟩)⟩ (.node .empty ⟨313, 701683, (some ⟨128568, (-387556), (-126131), 190737⟩)⟩ .empty))
private theorem g2rrrrlr_ok : g2rrrrlr.pass checker2 = true := by decide +kernel
def g2rrrrl : Staircase := .node g2rrrrll ⟨309, 697606, (some ⟨137071, (-444550), (-138880), 225936⟩)⟩ g2rrrrlr
private theorem g2rrrrl_point : checker2 ⟨309, 697606, (some ⟨137071, (-444550), (-138880), 225936⟩)⟩ = true := by decide +kernel
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrl_point,g2rrrrll_ok⟩,g2rrrrlr_ok⟩
def g2rrrrrl : Staircase := (.node (.node (.node .empty ⟨315, 703604, (some ⟨115573, (-333223), (-111845), 157117⟩)⟩ .empty) ⟨316, 704355, (some ⟨106002, (-297735), (-101955), 135231⟩)⟩ .empty) ⟨317, 705000, (some ⟨101678, (-280051), (-97105), 124446⟩)⟩ (.node .empty ⟨318, 705753, (some ⟨95119, (-256078), (-90231), 109812⟩)⟩ .empty))
private theorem g2rrrrrl_ok : g2rrrrrl.pass checker2 = true := by decide +kernel
def g2rrrrrr : Staircase := (.node (.node (.node .empty ⟨320, 707063, (some ⟨83227, (-214474), (-77912), 84575⟩)⟩ .empty) ⟨322, 708184, (some ⟨56141, (-134295), (-52142), 36096⟩)⟩ .empty) ⟨325, 709369, (some ⟨46414, (-102962), (-42192), 17416⟩)⟩ (.node .empty ⟨331, 711343, (some ⟨33895, (-70908), (-29858), 0⟩)⟩ .empty))
private theorem g2rrrrrr_ok : g2rrrrrr.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := .node g2rrrrrl ⟨319, 706392, (some ⟨87231, (-229229), (-82251), 93459⟩)⟩ g2rrrrrr
private theorem g2rrrrr_point : checker2 ⟨319, 706392, (some ⟨87231, (-229229), (-82251), 93459⟩)⟩ = true := by decide +kernel
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrr_point,g2rrrrrl_ok⟩,g2rrrrrr_ok⟩
def g2rrrr : Staircase := .node g2rrrrl ⟨314, 702666, (some ⟨116482, (-341247), (-113639), 161944⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨314, 702666, (some ⟨116482, (-341247), (-113639), 161944⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨303, 690526, (some ⟨152634, (-561062), (-162600), 299414⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨303, 690526, (some ⟨152634, (-561062), (-162600), 299414⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨269, 649908, (some ⟨83096, (-752994), (-151799), 424918⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨269, 649908, (some ⟨83096, (-752994), (-151799), 424918⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨224, 616655, (some ⟨(-55031), (-541281), (-60002), 290388⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨224, 616655, (some ⟨(-55031), (-541281), (-60002), 290388⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨30, 542475, (some ⟨95295, (-661955), (-277744), 437277⟩)⟩ g2r
private theorem g2_point : checker2 ⟨30, 542475, (some ⟨95295, (-661955), (-277744), 437277⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-798), (-129297), (some ⟨10940, (-58346), (-11198), 0⟩)⟩ .empty) ⟨(-639), (-128917), (some ⟨11005, (-57718), (-11560), 0⟩)⟩ .empty) ⟨(-567), (-126575), (some ⟨10386, (-54957), (-12946), 0⟩)⟩ (.node .empty ⟨(-535), (-124041), (some ⟨11911, (-55290), (-17287), 3608⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-478), (-111448), (some ⟨23554, (-110223), (-39988), 53326⟩)⟩ .empty) ⟨(-452), (-99630), (some ⟨32735, (-147658), (-62259), 93784⟩)⟩ .empty) ⟨(-429), (-82058), (some ⟨42233, (-181778), (-93731), 141585⟩)⟩ (.node .empty ⟨(-411), (-58527), (some ⟨42198, (-171080), (-124488), 166580⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-508), (-120333), (some ⟨16054, (-74726), (-25125), 20955⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-508), (-120333), (some ⟨16054, (-74726), (-25125), 20955⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-389), (-17582), (some ⟨14782, (-77785), (-155295), 152853⟩)⟩ .empty) ⟨(-382), (-1331), (some ⟨(-3892), (-31474), (-158949), 135699⟩)⟩ .empty) ⟨(-378), 8473, (some ⟨(-22414), 9016, (-152546), 111576⟩)⟩ (.node .empty ⟨(-375), 17324, (some ⟨(-24542), 10214, (-161619), 120649⟩)⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-370), 23628, (some ⟨(-123273), 52058, (-40970), 0⟩)⟩ .empty) ⟨(-368), 26780, (some ⟨(-125940), 52145, (-40970), 0⟩)⟩ .empty) ⟨(-366), 30198, (some ⟨(-134913), 35119, (-29589), 0⟩)⟩ (.node .empty ⟨(-364), 33103, (some ⟨(-139612), 30233, (-25872), 0⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-372), 20320, (some ⟨(-75839), 32021, (-102321), 61351⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-372), 20320, (some ⟨(-75839), 32021, (-102321), 61351⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-398), (-36128), (some ⟨31032, (-126619), (-145204), 165600⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-398), (-36128), (some ⟨31032, (-126619), (-145204), 165600⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-360), 38015, (some ⟨(-152514), 8912, (-11245), 0⟩)⟩ .empty) ⟨(-358), 40168, (some ⟨(-156919), 3384, (-7142), 0⟩)⟩ .empty) ⟨(-356), 42331, (some ⟨(-159052), 3300, (-6804), 0⟩)⟩ (.node .empty ⟨(-354), 44453, (some ⟨(-162192), 2087, (-5213), 0⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-350), 48605, (some ⟨(-167551), 236, (-2992), 0⟩)⟩ .empty) ⟨(-349), 49624, (some ⟨(-168823), (-3), (-2568), 0⟩)⟩ .empty) ⟨(-348), 50622, (some ⟨(-170040), (-383), (-2144), 0⟩)⟩ (.node .empty ⟨(-347), 51600, (some ⟨(-171993), (-2777), (-404), 0⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-352), 46549, (some ⟨(-164948), 878, (-3945), 0⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-352), 46549, (some ⟨(-164948), 878, (-3945), 0⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-345), 53682, (some ⟨(-173467), (-4559), 0, 0⟩)⟩ .empty) ⟨(-344), 54678, (some ⟨(-173686), (-6059), 0, 0⟩)⟩ .empty) ⟨(-343), 55708, (some ⟨(-174258), (-6645), 0, 0⟩)⟩ (.node .empty ⟨(-342), 56685, (some ⟨(-174431), (-8085), 0, 0⟩)⟩ .empty))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-340), 58722, (some ⟨(-174990), (-10273), 0, 0⟩)⟩ .empty) ⟨(-339), 59686, (some ⟨(-177516), (-21264), 5818, 0⟩)⟩ .empty) ⟨(-338), 60916, (some ⟨(-184223), (-50570), 22428, 0⟩)⟩ (.node .empty ⟨(-336), 61279, (some ⟨(-176287), (-152434), 28583, 44382⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-341), 57706, (some ⟨(-174959), (-8682), 0, 0⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-341), 57706, (some ⟨(-174959), (-8682), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-346), 52644, (some ⟨(-172850), (-3984), 0, 0⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-346), 52644, (some ⟨(-172850), (-3984), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-362), 35752, (some ⟨(-143877), 25842, (-22596), 0⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-362), 35752, (some ⟨(-143877), 25842, (-22596), 0⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-285), 64218, (some ⟨(-160857), (-238493), 18462, 95060⟩)⟩ .empty) ⟨(-261), 65565, (some ⟨(-152642), (-264441), 10248, 114388⟩)⟩ .empty) ⟨(-230), 70939, (some ⟨(-139210), (-332498), (-9300), 171038⟩)⟩ (.node .empty ⟨(-206), 83859, (some ⟨(-119153), (-390880), (-35243), 218966⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-169), 126346, (some ⟨(-53306), (-566958), (-115924), 361109⟩)⟩ .empty) ⟨(-154), 154992, (some ⟨(-12413), (-666249), (-167529), 445461⟩)⟩ .empty) ⟨(-141), 187989, (some ⟨30963, (-753862), (-223583), 525816⟩)⟩ (.node .empty ⟨(-130), 220173, (some ⟨68795, (-803402), (-273967), 580588⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-187), 99951, (some ⟨(-91820), (-463994), (-68367), 276956⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-187), 99951, (some ⟨(-91820), (-463994), (-68367), 276956⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-114), 271959, (some ⟨100352, (-777252), (-322964), 588748⟩)⟩ .empty) ⟨(-108), 291025, (some ⟨88656, (-703331), (-313863), 538268⟩)⟩ .empty) ⟨(-103), 309348, (some ⟨59478, (-597448), (-283190), 457462⟩)⟩ (.node .empty ⟨(-99), 323630, (some ⟨19896, (-483709), (-239236), 365176⟩)⟩ .empty))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-91), 344801, (some ⟨(-77628), (-248049), (-129483), 166967⟩)⟩ .empty) ⟨(-88), 352188, (some ⟨(-101740), (-214323), (-99054), 125731⟩)⟩ .empty) ⟨(-86), 355951, (some ⟨(-120531), (-186807), (-75057), 93134⟩)⟩ (.node .empty ⟨(-84), 359959, (some ⟨(-135126), (-160159), (-56907), 66466⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-95), 334819, (some ⟨(-36565), (-342897), (-175403), 246966⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-95), 334819, (some ⟨(-36565), (-342897), (-175403), 246966⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-121), 246902, (some ⟨92761, (-804619), (-308420), 598536⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-121), 246902, (some ⟨92761, (-804619), (-308420), 598536⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-81), 364409, (some ⟨(-150870), (-116778), (-39703), 35244⟩)⟩ .empty) ⟨(-80), 365407, (some ⟨(-156827), (-99343), (-33752), 23899⟩)⟩ .empty) ⟨(-79), 366931, (some ⟨(-157296), (-98725), (-32784), 22674⟩)⟩ (.node .empty ⟨(-78), 368413, (some ⟨(-160390), (-96332), (-28163), 17441⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-76), 371255, (some ⟨(-167516), (-90996), (-17401), 5360⟩)⟩ .empty) ⟨(-75), 372558, (some ⟨(-170528), (-88742), (-12609), 0⟩)⟩ .empty) ⟨(-74), 373857, (some ⟨(-169950), (-88895), (-12695), 0⟩)⟩ (.node .empty ⟨(-73), 375159, (some ⟨(-169370), (-89049), (-12781), 0⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-77), 369900, (some ⟨(-161899), (-95035), (-25651), 14541⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-77), 369900, (some ⟨(-161899), (-95035), (-25651), 14541⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-71), 377743, (some ⟨(-168192), (-89366), (-12948), 0⟩)⟩ .empty) ⟨(-70), 379033, (some ⟨(-167598), (-90685), (-12664), 0⟩)⟩ .empty) ⟨(-69), 380295, (some ⟨(-166986), (-90279), (-12927), 0⟩)⟩ (.node .empty ⟨(-68), 381574, (some ⟨(-166383), (-89869), (-13188), 0⟩)⟩ .empty)) ⟨(-67), 382847, (some ⟨(-165777), (-90026), (-13270), 0⟩)⟩ (.node (.node .empty ⟨(-66), 384110, (some ⟨(-165170), (-89757), (-13484), 0⟩)⟩ .empty) ⟨(-65), 385396, (some ⟨(-164569), (-90350), (-13428), 0⟩)⟩ (.node .empty ⟨(-64), 386658, (some ⟨(-163989), (-90619), (-13440), 0⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-72), 376451, (some ⟨(-168792), (-89585), (-12744), 0⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-72), 376451, (some ⟨(-168792), (-89585), (-12744), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-82), 362735, (some ⟨(-150829), (-118277), (-39922), 36079⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-82), 362735, (some ⟨(-150829), (-118277), (-39922), 36079⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-326), 61952, (some ⟨(-172444), (-196163), 29883, 64926⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-326), 61952, (some ⟨(-172444), (-196163), 29883, 64926⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-62), 389171, (some ⟨(-162718), (-90754), (-13687), 0⟩)⟩ .empty) ⟨(-61), 390388, (some ⟨(-162768), (-91182), (-13090), 0⟩)⟩ .empty) ⟨(-60), 391608, (some ⟨(-162612), (-91242), (-12795), 0⟩)⟩ (.node .empty ⟨(-59), 392807, (some ⟨(-163687), (-95661), (-9971), 0⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-57), 395099, (some ⟨(-163621), (-99172), (-7944), 0⟩)⟩ .empty) ⟨(-56), 396231, (some ⟨(-163005), (-99519), (-7894), 0⟩)⟩ .empty) ⟨(-55), 397341, (some ⟨(-162455), (-99778), (-7810), 0⟩)⟩ (.node .empty ⟨(-54), 398162, (some ⟨(-163639), (-99564), (-6368), 0⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-58), 393955, (some ⟨(-164237), (-98698), (-8032), 0⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-58), 393955, (some ⟨(-164237), (-98698), (-8032), 0⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-52), 400188, (some ⟨(-171026), (-96741), 0, 0⟩)⟩ .empty) ⟨(-51), 401207, (some ⟨(-170684), (-96498), 0, 0⟩)⟩ .empty) ⟨(-50), 402219, (some ⟨(-170075), (-96919), 0, 0⟩)⟩ (.node .empty ⟨(-49), 403223, (some ⟨(-169738), (-96686), 0, 0⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-47), 405209, (some ⟨(-168539), (-97444), 0, 0⟩)⟩ .empty) ⟨(-46), 406188, (some ⟨(-168204), (-97227), 0, 0⟩)⟩ .empty) ⟨(-45), 407161, (some ⟨(-167875), (-97018), 0, 0⟩)⟩ (.node .empty ⟨(-44), 408121, (some ⟨(-166466), (-99047), 0, 0⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-48), 404221, (some ⟨(-169408), (-96459), 0, 0⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-48), 404221, (some ⟨(-169408), (-96459), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-53), 399161, (some ⟨(-171374), (-96991), 0, 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-53), 399161, (some ⟨(-171374), (-96991), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-42), 409995, (some ⟨(-168920), (-100451), 3229, 0⟩)⟩ .empty) ⟨(-41), 410941, (some ⟨(-191541), (-95962), 19766, 0⟩)⟩ .empty) ⟨(-39), 411738, (some ⟨(-209156), (-184004), 37493, 50271⟩)⟩ (.node .empty ⟨(-32), 412305, (some ⟨(-209844), (-236176), 37157, 84890⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨33, 414919, (some ⟨(-187028), (-324637), 14550, 148753⟩)⟩ .empty) ⟨48, 415605, (some ⟨(-176000), (-361068), 2778, 176787⟩)⟩ .empty) ⟨60, 418167, (some ⟨(-169000), (-416094), (-4432), 213316⟩)⟩ (.node .empty ⟨71, 423086, (some ⟨(-147254), (-447373), (-22438), 234215⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨8, 413652, (some ⟨(-196280), (-292654), 23712, 125331⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨8, 413652, (some ⟨(-196280), (-292654), 23712, 125331⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrr : Staircase := (.node (.node (.node (.node .empty ⟨92, 436456, (some ⟨(-107626), (-545781), (-56291), 301622⟩)⟩ .empty) ⟨104, 446190, (some ⟨(-76203), (-606753), (-83021), 344944⟩)⟩ .empty) ⟨115, 458446, (some ⟨(-45031), (-673829), (-109060), 391654⟩)⟩ (.node .empty ⟨124, 468962, (some ⟨(-15974), (-717037), (-132030), 421829⟩)⟩ .empty)) ⟨132, 480413, (some ⟨12022, (-763777), (-154402), 454788⟩)⟩ (.node (.node .empty ⟨138, 490310, (some ⟨33351, (-784568), (-170245), 469624⟩)⟩ .empty) ⟨143, 498920, (some ⟨51255, (-796462), (-183150), 478627⟩)⟩ (.node .empty ⟨147, 506236, (some ⟨65648, (-807165), (-193450), 486658⟩)⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨81, 428897, (some ⟨(-130227), (-492679), (-37184), 265325⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨81, 428897, (some ⟨(-130227), (-492679), (-37184), 265325⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-43), 409073, (some ⟨(-166118), (-98847), 0, 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-43), 409073, (some ⟨(-166118), (-98847), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨154, 519488, (some ⟨88769, (-810316), (-208464), 489971⟩)⟩ .empty) ⟨157, 525243, (some ⟨97252, (-802918), (-213116), 485515⟩)⟩ .empty) ⟨159, 529060, (some ⟨102143, (-794715), (-215325), 480255⟩)⟩ (.node .empty ⟨161, 532922, (some ⟨107036, (-786982), (-217606), 475476⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨165, 540445, (some ⟨112717, (-752786), (-217585), 453139⟩)⟩ .empty) ⟨166, 542579, (some ⟨115120, (-751506), (-218710), 452292⟩)⟩ .empty) ⟨167, 544722, (some ⟨117444, (-750181), (-219728), 451353⟩)⟩ (.node .empty ⟨168, 546871, (some ⟨118713, (-744136), (-219529), 447072⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨163, 536791, (some ⟨111515, (-778398), (-219439), 470049⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨163, 536791, (some ⟨111515, (-778398), (-219439), 470049⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨170, 551432, (some ⟨118021, (-712084), (-215915), 426304⟩)⟩ .empty) ⟨171, 553616, (some ⟨117399, (-697466), (-213785), 416500⟩)⟩ .empty) ⟨172, 555666, (some ⟨116888, (-684785), (-211763), 407809⟩)⟩ (.node .empty ⟨173, 557791, (some ⟨118636, (-683266), (-212168), 406499⟩)⟩ .empty))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨175, 561186, (some ⟨115260, (-646747), (-205919), 382441⟩)⟩ .empty) ⟨176, 563048, (some ⟨112011, (-624101), (-201146), 367212⟩)⟩ .empty) ⟨177, 565090, (some ⟨112812, (-620123), (-200594), 364155⟩)⟩ (.node .empty ⟨178, 566995, (some ⟨111124, (-604122), (-197605), 353668⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨174, 559668, (some ⟨117872, (-668367), (-210029), 396809⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨174, 559668, (some ⟨117872, (-668367), (-210029), 396809⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨169, 549105, (some ⟨118515, (-727847), (-217890), 436640⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨169, 549105, (some ⟨118515, (-727847), (-217890), 436640⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨180, 571246, (some ⟨102451, (-555987), (-186045), 321162⟩)⟩ .empty) ⟨181, 573242, (some ⟨103170, (-553030), (-185478), 318742⟩)⟩ .empty) ⟨182, 575326, (some ⟨96276, (-519519), (-177357), 296793⟩)⟩ (.node .empty ⟨183, 577353, (some ⟨90137, (-492425), (-169865), 278345⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨185, 581187, (some ⟨88234, (-466325), (-166846), 264089⟩)⟩ .empty) ⟨186, 583124, (some ⟨82437, (-441382), (-160096), 247779⟩)⟩ .empty) ⟨187, 584915, (some ⟨80780, (-434930), (-156938), 241973⟩)⟩ (.node .empty ⟨188, 586610, (some ⟨71961, (-400925), (-147335), 219907⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨184, 579245, (some ⟨90288, (-488070), (-168841), 275115⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨184, 579245, (some ⟨90288, (-488070), (-168841), 275115⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrr : Staircase := (.node (.node (.node (.node .empty ⟨191, 591449, (some ⟨57069, (-348623), (-128954), 182726⟩)⟩ .empty) ⟨193, 594794, (some ⟨42710, (-301948), (-112677), 150602⟩)⟩ .empty) ⟨196, 597967, (some ⟨21557, (-240654), (-88531), 106815⟩)⟩ (.node .empty ⟨203, 605869, (some ⟨(-18850), (-128035), (-43981), 29394⟩)⟩ .empty)) ⟨217, 614788, (some ⟨(-28992), (-90896), (-25217), 1⟩)⟩ (.node (.node .empty ⟨288, 626906, (some ⟨(-59539), (-93222), 6606, 12338⟩)⟩ .empty) ⟨367, 630294, (some ⟨(-35135), (-160513), (-11768), 54994⟩)⟩ (.node .empty ⟨430, 646337, (some ⟨24736, (-222220), (-47932), 93481⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨189, 588280, (some ⟨71176, (-397320), (-145164), 216179⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨189, 588280, (some ⟨71176, (-397320), (-145164), 216179⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨179, 569088, (some ⟨106348, (-577669), (-191344), 335860⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨179, 569088, (some ⟨106348, (-577669), (-191344), 335860⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨151, 513936, (some ⟨80145, (-819815), (-203736), 495865⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨151, 513936, (some ⟨80145, (-819815), (-203736), 495865⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-63), 387918, (some ⟨(-163483), (-91118), (-13310), 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-63), 387918, (some ⟨(-163483), (-91118), (-13310), 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-409), (-33073), (some ⟨(-98670), (-149008), 9958, 45225⟩)⟩ .empty) ⟨(-322), (-1408), (some ⟨(-71575), (-231721), (-32620), 123944⟩)⟩ .empty) ⟨(-275), 57669, (some ⟨(-16387), (-355885), (-117401), 245063⟩)⟩ (.node .empty ⟨(-248), 109486, (some ⟨23878, (-409758), (-192202), 323059⟩)⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-219), 161256, (some ⟨(-76637), (-162726), (-106149), 123272⟩)⟩ .empty) ⟨(-210), 173829, (some ⟨(-123346), (-90372), (-53041), 45568⟩)⟩ .empty) ⟨(-203), 181714, (some ⟨(-150213), (-42800), (-22635), 0⟩)⟩ (.node .empty ⟨(-198), 188536, (some ⟨(-151103), (-52769), (-19513), 0⟩)⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-231), 143533, (some ⟨8881, (-343337), (-196859), 286762⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-231), 143533, (some ⟨8881, (-343337), (-196859), 286762⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-189), 198747, (some ⟨(-151744), (-54466), (-18413), 0⟩)⟩ .empty) ⟨(-186), 201985, (some ⟨(-161245), (-51300), (-11271), 0⟩)⟩ .empty) ⟨(-183), 205549, (some ⟨(-161631), (-52722), (-10693), 0⟩)⟩ (.node .empty ⟨(-180), 208995, (some ⟨(-163575), (-54881), (-8490), 0⟩)⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-176), 213374, (some ⟨(-165525), (-59081), (-5553), 0⟩)⟩ .empty) ⟨(-174), 215386, (some ⟨(-167875), (-62249), (-2500), 0⟩)⟩ .empty) ⟨(-172), 217311, (some ⟨(-169319), (-64948), (-344), 0⟩)⟩ (.node .empty ⟨(-170), 219257, (some ⟨(-169406), (-65712), 0, 0⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-178), 211201, (some ⟨(-165164), (-58472), (-6005), 0⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-178), 211201, (some ⟨(-165164), (-58472), (-6005), 0⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-193), 194969, (some ⟨(-150679), (-54766), (-19292), 0⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-193), 194969, (some ⟨(-150679), (-54766), (-19292), 0⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-166), 223107, (some ⟨(-169021), (-66537), 0, 0⟩)⟩ .empty) ⟨(-164), 224980, (some ⟨(-168851), (-66858), 0, 0⟩)⟩ .empty) ⟨(-162), 226828, (some ⟨(-168672), (-67185), 0, 0⟩)⟩ (.node .empty ⟨(-160), 228695, (some ⟨(-168352), (-67801), 0, 0⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-156), 232406, (some ⟨(-169088), (-69580), 1352, 0⟩)⟩ .empty) ⟨(-152), 235108, (some ⟨(-192253), (-155818), 29433, 39511⟩)⟩ .empty) ⟨(-106), 238473, (some ⟨(-184092), (-266171), 22787, 109755⟩)⟩ (.node .empty ⟨(-53), 257898, (some ⟨(-146467), (-357650), (-18331), 184632⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-158), 230497, (some ⟨(-168150), (-68143), 0, 0⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-158), 230497, (some ⟨(-168150), (-68143), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rr : Staircase := (.node (.node (.node (.node .empty ⟨19, 362316, (some ⟨12286, (-640385), (-169752), 401368⟩)⟩ .empty) ⟨40, 406751, (some ⟨52718, (-609317), (-200873), 388401⟩)⟩ .empty) ⟨57, 430946, (some ⟨23491, (-407296), (-158685), 247783⟩)⟩ (.node .empty ⟨73, 455302, (some ⟨(-53720), (-179862), (-67278), 74564⟩)⟩ .empty)) ⟨92, 479882, (some ⟨(-88731), (-79802), (-22868), 0⟩)⟩ (.node (.node .empty ⟨123, 499676, (some ⟨(-95746), (-90596), (-2054), 0⟩)⟩ .empty) ⟨214, 512796, (some ⟨(-100546), (-201700), 2579, 79961⟩)⟩ (.node .empty ⟨255, 527935, (some ⟨(-56952), (-281675), (-31713), 132086⟩)⟩ .empty)))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨(-11), 307514, (some ⟨(-67480), (-534697), (-95864), 316389⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-11), 307514, (some ⟨(-67480), (-534697), (-95864), 316389⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-168), 221188, (some ⟨(-169236), (-66081), 0, 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-168), 221188, (some ⟨(-169236), (-66081), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box009
