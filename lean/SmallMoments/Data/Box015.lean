module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box015
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨6250,7500,11000,12000⟩
def d : ℤ := 144
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-398), (-46742), (some ⟨16720, (-53504), (-17772), 0⟩)⟩ .empty) ⟨(-395), (-46729), (some ⟨16968, (-52574), (-18372), 0⟩)⟩ .empty) ⟨(-393), (-46713), (some ⟨17362, (-51984), (-18923), 0⟩)⟩ (.node (.node .empty ⟨(-389), (-46623), (some ⟨17868, (-51205), (-19871), 300⟩)⟩ .empty) ⟨(-385), (-46542), (some ⟨18532, (-53107), (-20610), 1834⟩)⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-376), (-46312), (some ⟨20153, (-57751), (-22412), 5576⟩)⟩ .empty) ⟨(-372), (-46202), (some ⟨20934, (-59991), (-23281), 7382⟩)⟩ .empty) ⟨(-369), (-46116), (some ⟨21548, (-61748), (-23963), 8798⟩)⟩ (.node (.node .empty ⟨(-365), (-45984), (some ⟨22283, (-63539), (-24932), 10497⟩)⟩ .empty) ⟨(-361), (-45865), (some ⟨23179, (-66096), (-25936), 12568⟩)⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-381), (-46438), (some ⟨19230, (-55106), (-21385), 3445⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-381), (-46438), (some ⟨19230, (-55106), (-21385), 3445⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-352), (-45548), (some ⟨25382, (-72377), (-28400), 17656⟩)⟩ .empty) ⟨(-345), (-45278), (some ⟨27296, (-77833), (-30541), 22075⟩)⟩ .empty) ⟨(-337), (-44928), (some ⟨29729, (-84771), (-33263), 27695⟩)⟩ (.node (.node .empty ⟨(-331), (-44648), (some ⟨31750, (-90534), (-35525), 32363⟩)⟩ .empty) ⟨(-326), (-44386), (some ⟨33578, (-95748), (-37571), 36586⟩)⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-315), (-43741), (some ⟨37893, (-107518), (-42663), 46562⟩)⟩ .empty) ⟨(-309), (-43338), (some ⟨40450, (-114212), (-45825), 52484⟩)⟩ .empty) ⟨(-302), (-42814), (some ⟨44081, (-124465), (-49938), 60873⟩)⟩ (.node .empty ⟨(-295), (-42225), (some ⟨48169, (-136007), (-54569), 70317⟩)⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-321), (-44107), (some ⟨35331, (-100249), (-39779), 40644⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-321), (-44107), (some ⟨35331, (-100249), (-39779), 40644⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-357), (-45732), (some ⟨24125, (-68793), (-26994), 14753⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-357), (-45732), (some ⟨24125, (-68793), (-26994), 14753⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-278), (-40451), (some ⟨60051, (-168728), (-68460), 97802⟩)⟩ .empty) ⟨(-269), (-39259), (some ⟨67757, (-189456), (-77730), 115654⟩)⟩ .empty) ⟨(-260), (-37836), (some ⟨77495, (-216686), (-88902), 138165⟩)⟩ (.node (.node .empty ⟨(-251), (-36122), (some ⟨88497, (-246251), (-102173), 163675⟩)⟩ .empty) ⟨(-242), (-34040), (some ⟨101765, (-281811), (-118239), 194455⟩)⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-225), (-28689), (some ⟨135225, (-370903), (-159155), 272198⟩)⟩ .empty) ⟨(-220), (-26632), (some ⟨148798, (-408132), (-175130), 303631⟩)⟩ .empty) ⟨(-215), (-24293), (some ⟨161446, (-436589), (-192156), 331706⟩)⟩ (.node (.node .empty ⟨(-211), (-22180), (some ⟨175157, (-473669), (-208476), 363357⟩)⟩ .empty) ⟨(-208), (-20431), (some ⟨186513, (-504377), (-221991), 389570⟩)⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-233), (-31478), (some ⟨117907, (-324947), (-137882), 231939⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-233), (-31478), (some ⟨117907, (-324947), (-137882), 231939⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-202), (-16455), (some ⟨207631, (-556262), (-250422), 439125⟩)⟩ .empty) ⟨(-199), (-14185), (some ⟨222041, (-594868), (-267802), 472445⟩)⟩ .empty) ⟨(-197), (-12552), (some ⟨229643, (-612381), (-278840), 490533⟩)⟩ (.node (.node .empty ⟨(-194), (-9910), (some ⟨243255, (-645696), (-297355), 522602⟩)⟩ .empty) ⟨(-191), (-7006), (some ⟨261258, (-693482), (-319361), 564311⟩)⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-187), (-2666), (some ⟨280850, (-738681), (-348016), 611164⟩)⟩ .empty) ⟨(-185), (-276), (some ⟨295292, (-776663), (-365911), 644696⟩)⟩ .empty) ⟨(-183), 2288, (some ⟨306599, (-802733), (-382559), 671840⟩)⟩ (.node .empty ⟨(-181), 5028, (some ⟨318560, (-830281), (-400229), 700599⟩)⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-189), (-4906), (some ⟨270792, (-715488), (-333281), 587092⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-189), (-4906), (some ⟨270792, (-715488), (-333281), 587092⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-205), (-18527), (some ⟨196670, (-529355), (-235639), 413389⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-205), (-18527), (some ⟨196670, (-529355), (-235639), 413389⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-287), (-41457), (some ⟨53497, (-151052), (-60606), 82627⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-287), (-41457), (some ⟨53497, (-151052), (-60606), 82627⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-177), 11119, (some ⟨349339, (-906394), (-441987), 773379⟩)⟩ .empty) ⟨(-175), 14502, (some ⟨364786, (-938021), (-463920), 806949⟩)⟩ .empty) ⟨(-173), 18140, (some ⟨385638, (-991640), (-490439), 855418⟩)⟩ (.node (.node .empty ⟨(-171), 22061, (some ⟨402042, (-1029220), (-514951), 895012⟩)⟩ .empty) ⟨(-169), 26278, (some ⟨419504, (-1069177), (-541137), 937229⟩)⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-165), 35748, (some ⟨457650, (-1156170), (-598907), 1029880⟩)⟩ .empty) ⟨(-163), 41065, (some ⟨470827, (-1179114), (-625217), 1064862⟩)⟩ .empty) ⟨(-161), 46812, (some ⟨500813, (-1254210), (-665036), 1135291⟩)⟩ (.node (.node .empty ⟨(-159), 53033, (some ⟨515734, (-1280443), (-695076), 1175270⟩)⟩ .empty) ⟨(-157), 59783, (some ⟨540404, (-1335925), (-733833), 1236216⟩)⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-167), 30836, (some ⟨437961, (-1111292), (-569036), 982017⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-167), 30836, (some ⟨437961, (-1111292), (-569036), 982017⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-153), 75035, (some ⟨584526, (-1426640), (-812026), 1350047⟩)⟩ .empty) ⟨(-151), 83654, (some ⟨602871, (-1459049), (-850586), 1400902⟩)⟩ .empty) ⟨(-149), 93018, (some ⟨621949, (-1492677), (-891413), 1454479⟩)⟩ (.node (.node .empty ⟨(-147), 103191, (some ⟨641800, (-1527590), (-934673), 1510969⟩)⟩ .empty) ⟨(-145), 114244, (some ⟨662468, (-1563858), (-980547), 1570578⟩)⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-141), 139244, (some ⟨678513, (-1563294), (-1056017), 1643062⟩)⟩ .empty) ⟨(-139), 153345, (some ⟨686131, (-1562089), (-1096095), 1681277⟩)⟩ .empty) ⟨(-137), 168582, (some ⟨679297, (-1522461), (-1124657), 1692163⟩)⟩ (.node .empty ⟨(-135), 185015, (some ⟨671726, (-1482419), (-1153999), 1703758⟩)⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-143), 126239, (some ⟨670510, (-1563606), (-1017430), 1605978⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-143), 126239, (some ⟨670510, (-1563606), (-1017430), 1605978⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-155), 67099, (some ⟨556913, (-1365020), (-767796), 1281210⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-155), 67099, (some ⟨556913, (-1365020), (-767796), 1281210⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-133), 202671, (some ⟨650758, (-1403892), (-1171074), 1685965⟩)⟩ .empty) ⟨(-132), 211966, (some ⟨646259, (-1383822), (-1186281), 1692415⟩)⟩ .empty) ⟨(-131), 221568, (some ⟨627609, (-1329055), (-1187736), 1671050⟩)⟩ (.node (.node .empty ⟨(-130), 231469, (some ⟨609229, (-1276066), (-1189536), 1650828⟩)⟩ .empty) ⟨(-129), 241668, (some ⟨577857, (-1193003), (-1178037), 1605238⟩)⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-127), 262905, (some ⟨529689, (-1066786), (-1169554), 1545038⟩)⟩ .empty) ⟨(-126), 273911, (some ⟨490042, (-966657), (-1147818), 1481792⟩)⟩ .empty) ⟨(-125), 285144, (some ⟨462118, (-899258), (-1138891), 1445674⟩)⟩ (.node .empty ⟨(-124), 296583, (some ⟨414766, (-791077), (-1108072), 1371638⟩)⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-128), 252152, (some ⟨559764, (-1143347), (-1180101), 1586811⟩)⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-128), 252152, (some ⟨559764, (-1143347), (-1180101), 1586811⟩)⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-122), 319932, (some ⟨329764, (-604917), (-1054432), 1244220⟩)⟩ .empty) ⟨(-121), 331767, (some ⟨276586, (-494762), (-1013532), 1160146⟩)⟩ .empty) ⟨(-120), 343651, (some ⟨229036, (-399771), (-977818), 1087487⟩)⟩ (.node (.node .empty ⟨(-119), 355532, (some ⟨175530, (-296498), (-933035), 1002640⟩)⟩ .empty) ⟨(-118), 367365, (some ⟨120617, (-196258), (-884557), 915911⟩)⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-116), 390752, (some ⟨19118, (-28309), (-791544), 760704⟩)⟩ .empty) ⟨(-115), 402403, (some ⟨0, 0, (-785333), 744363⟩)⟩ .empty) ⟨(-114), 414391, (some ⟨0, 0, (-806182), 765212⟩)⟩ (.node .empty ⟨(-113), 426807, (some ⟨0, 0, (-827775), 786805⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-117), 379109, (some ⟨65909, (-102882), (-834109), 830608⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-117), 379109, (some ⟨65909, (-102882), (-834109), 830608⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-123), 308192, (some ⟨370739, (-693331), (-1079976), 1304702⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-123), 308192, (some ⟨370739, (-693331), (-1079976), 1304702⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-134), 193691, (some ⟨669100, (-1459854), (-1169617), 1707946⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-134), 193691, (some ⟨669100, (-1459854), (-1169617), 1707946⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-179), 7962, (some ⟨335805, (-875227), (-421895), 740742⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-179), 7962, (some ⟨335805, (-875227), (-421895), 740742⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-111), 452677, (some ⟨(-462407), 178039, (-40970), 0⟩)⟩ .empty) ⟨(-110), 456531, (some ⟨(-465168), 177677, (-40970), 0⟩)⟩ .empty) ⟨(-109), 460396, (some ⟨(-467907), 177312, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-108), 464271, (some ⟨(-470281), 176355, (-40970), 0⟩)⟩ .empty) ⟨(-107), 468157, (some ⟨(-472615), 175403, (-40970), 0⟩)⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-105), 475249, (some ⟨(-482409), 91579, 0, 0⟩)⟩ .empty) ⟨(-104), 478338, (some ⟨(-483105), 89213, 0, 0⟩)⟩ .empty) ⟨(-103), 481423, (some ⟨(-484311), 87704, 0, 0⟩)⟩ (.node (.node .empty ⟨(-102), 484507, (some ⟨(-484880), 85343, 0, 0⟩)⟩ .empty) ⟨(-101), 487586, (some ⟨(-485379), 82987, 0, 0⟩)⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-106), 472051, (some ⟨(-475268), 175035, (-40970), 0⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-106), 472051, (some ⟨(-475268), 175035, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-84), 491383, (some ⟨(-356841), (-544528), 16116, 251245⟩)⟩ .empty) ⟨(-73), 491388, (some ⟨(-350810), (-560611), 9542, 264279⟩)⟩ .empty) ⟨(-64), 491392, (some ⟨(-345199), (-575574), 3425, 276404⟩)⟩ (.node (.node .empty ⟨(-55), 491413, (some ⟨(-342203), (-590007), 0, 286934⟩)⟩ .empty) ⟨(-47), 491564, (some ⟨(-341544), (-600429), 0, 292584⟩)⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-35), 492218, (some ⟨(-341292), (-624987), 0, 306857⟩)⟩ .empty) ⟨(-31), 492595, (some ⟨(-341069), (-634684), 0, 312345⟩)⟩ .empty) ⟨(-27), 493079, (some ⟨(-340779), (-645263), 0, 318266⟩)⟩ (.node .empty ⟨(-23), 493680, (some ⟨(-339995), (-657518), (-553), 325474⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-40), 491867, (some ⟨(-341686), (-614686), 0, 301140⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-40), 491867, (some ⟨(-341686), (-614686), 0, 301140⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-100), 490662, (some ⟨(-485186), 79799, 0, 0⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-100), 490662, (some ⟨(-485186), 79799, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨(-16), 494904, (some ⟨(-330831), (-685685), (-9464), 346117⟩)⟩ .empty) ⟨(-13), 495478, (some ⟨(-325155), (-696422), (-14328), 354028⟩)⟩ .empty) ⟨(-10), 496084, (some ⟨(-321161), (-709420), (-18011), 363153⟩)⟩ (.node (.node .empty ⟨(-7), 496730, (some ⟨(-315679), (-720450), (-22388), 370721⟩)⟩ .empty) ⟨(-4), 497414, (some ⟨(-310348), (-736273), (-27670), 382535⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨2, 498926, (some ⟨(-299377), (-769995), (-38244), 407096⟩)⟩ .empty) ⟨5, 499757, (some ⟨(-292549), (-784794), (-43864), 417399⟩)⟩ .empty) ⟨9, 500946, (some ⟨(-282328), (-808373), (-53110), 434843⟩)⟩ (.node (.node .empty ⟨13, 502230, (some ⟨(-273540), (-836036), (-61294), 454487⟩)⟩ .empty) ⟨17, 503610, (some ⟨(-261820), (-863503), (-72017), 474923⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-1), 498144, (some ⟨(-304642), (-753147), (-33348), 395177⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-1), 498144, (some ⟨(-304642), (-753147), (-33348), 395177⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨25, 506670, (some ⟨(-238329), (-921459), (-92316), 515922⟩)⟩ .empty) ⟨30, 508804, (some ⟨(-222384), (-962845), (-106311), 545260⟩)⟩ .empty) ⟨35, 511124, (some ⟨(-203683), (-1009405), (-123674), 579854⟩)⟩ (.node (.node .empty ⟨40, 513640, (some ⟨(-184910), (-1058214), (-140263), 614622⟩)⟩ .empty) ⟨45, 516374, (some ⟨(-163710), (-1105577), (-158113), 648208⟩)⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨57, 523936, (some ⟨(-104709), (-1242134), (-210003), 747612⟩)⟩ .empty) ⟨63, 528334, (some ⟨(-71838), (-1319684), (-238265), 803027⟩)⟩ .empty) ⟨69, 533213, (some ⟨(-35288), (-1397010), (-268599), 858169⟩)⟩ (.node .empty ⟨76, 539592, (some ⟨11592, (-1501010), (-308035), 932464⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨51, 519964, (some ⟨(-134659), (-1171614), (-184249), 697242⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨51, 519964, (some ⟨(-134659), (-1171614), (-184249), 697242⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨21, 505087, (some ⟨(-250434), (-891512), (-81850), 494732⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨21, 505087, (some ⟨(-250434), (-891512), (-81850), 494732⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-19), 494360, (some ⟨(-335011), (-673015), (-5352), 336737⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-19), 494360, (some ⟨(-335011), (-673015), (-5352), 336737⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨90, 555026, (some ⟨125466, (-1728429), (-403586), 1098922⟩)⟩ .empty) ⟨97, 564358, (some ⟨189162, (-1835405), (-452858), 1175725⟩)⟩ .empty) ⟨104, 574979, (some ⟨259025, (-1952583), (-506670), 1260063⟩)⟩ (.node (.node .empty ⟨110, 585238, (some ⟨324721, (-2064328), (-557317), 1340652⟩)⟩ .empty) ⟨116, 596670, (some ⟨396300, (-2156701), (-612717), 1413283⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨127, 620960, (some ⟨518364, (-2260480), (-691407), 1490807⟩)⟩ .empty) ⟨132, 633462, (some ⟨572042, (-2286840), (-722580), 1511806⟩)⟩ .empty) ⟨136, 644095, (some ⟨604825, (-2258448), (-734364), 1493749⟩)⟩ (.node (.node .empty ⟨140, 655226, (some ⟨636595, (-2230368), (-745261), 1476290⟩)⟩ .empty) ⟨143, 663850, (some ⟨653668, (-2184532), (-745791), 1445879⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨122, 609369, (some ⟨465385, (-2234175), (-660191), 1470283⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨122, 609369, (some ⟨465385, (-2234175), (-660191), 1470283⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨149, 681536, (some ⟨664871, (-2021517), (-722776), 1335340⟩)⟩ .empty) ⟨151, 687480, (some ⟨658738, (-1938906), (-705134), 1278794⟩)⟩ .empty) ⟨153, 693397, (some ⟨652596, (-1861418), (-688146), 1225979⟩)⟩ (.node (.node .empty ⟨155, 699254, (some ⟨639233, (-1764726), (-664101), 1159782⟩)⟩ .empty) ⟨157, 705011, (some ⟨623018, (-1664786), (-637857), 1091428⟩)⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨161, 716055, (some ⟨572310, (-1428056), (-569165), 929268⟩)⟩ .empty) ⟨163, 721246, (some ⟨540780, (-1302619), (-530114), 843427⟩)⟩ .empty) ⟨165, 726153, (some ⟨500947, (-1162058), (-483945), 747168⟩)⟩ (.node .empty ⟨167, 730725, (some ⟨458415, (-1023179), (-436426), 652211⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨159, 710631, (some ⟨601272, (-1553790), (-606722), 1015441⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨159, 710631, (some ⟨601272, (-1553790), (-606722), 1015441⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨146, 672640, (some ⟨661726, (-2108389), (-736576), 1394269⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨146, 672640, (some ⟨661726, (-2108389), (-736576), 1394269⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨169, 734913, (some ⟨410567, (-879745), (-385107), 554221⟩)⟩ .empty) ⟨170, 736848, (some ⟨385491, (-808754), (-358881), 505780⟩)⟩ .empty) ⟨171, 738669, (some ⟨362128, (-740925), (-336097), 462210⟩)⟩ (.node (.node .empty ⟨172, 740379, (some ⟨333845, (-667538), (-307453), 411942⟩)⟩ .empty) ⟨173, 741952, (some ⟨307149, (-600337), (-280695), 365997⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨175, 744727, (some ⟨250181, (-465505), (-225017), 273911⟩)⟩ .empty) ⟨176, 745921, (some ⟨222012, (-402572), (-198063), 231017⟩)⟩ .empty) ⟨177, 746972, (some ⟨193432, (-341325), (-171133), 189325⟩)⟩ (.node .empty ⟨178, 747888, (some ⟨165513, (-283908), (-145194), 150305⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨174, 743410, (some ⟨278748, (-531814), (-252733), 319170⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨174, 743410, (some ⟨278748, (-531814), (-252733), 319170⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨180, 749442, (some ⟨149313, (-248416), (-129306), 126628⟩)⟩ .empty) ⟨181, 750211, (some ⟨151194, (-249583), (-130253), 127731⟩)⟩ .empty) ⟨183, 751058, (some ⟨37046, (-60036), (-31736), 1⟩)⟩ (.node (.node .empty ⟨185, 751422, (some ⟨37247, (-59110), (-31894), 0⟩)⟩ .empty) ⟨187, 751778, (some ⟨37424, (-58189), (-32051), 0⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨191, 752465, (some ⟨37967, (-57062), (-32251), 1⟩)⟩ .empty) ⟨193, 752797, (some ⟨38087, (-56153), (-32405), 1⟩)⟩ .empty) ⟨194, 752959, (some ⟨38137, (-55700), (-32481), 0⟩)⟩ (.node .empty ⟨1247, 753258, (some ⟨16720, (-53504), (-17772), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨189, 752127, (some ⟨37702, (-57622), (-32152), 1⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨189, 752127, (some ⟨37702, (-57622), (-32152), 1⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨179, 748679, (some ⟨147444, (-247258), (-128365), 125533⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨179, 748679, (some ⟨147444, (-247258), (-128365), 125533⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨168, 732870, (some ⟨435084, (-951774), (-411161), 603415⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨168, 732870, (some ⟨435084, (-951774), (-411161), 603415⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨83, 546820, (some ⟨63944, (-1607310), (-350805), 1008341⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨83, 546820, (some ⟨63944, (-1607310), (-350805), 1008341⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-112), 439670, (some ⟨0, 0, (-850146), 809176⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-112), 439670, (some ⟨0, 0, (-850146), 809176⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-517), (-93484), (some ⟨16720, (-53504), (-17772), 0⟩)⟩ .empty) ⟨(-503), (-93467), (some ⟨16780, (-52611), (-18221), 0⟩)⟩ (.node .empty ⟨(-494), (-93320), (some ⟨16740, (-51969), (-18528), 0⟩)⟩ .empty)) ⟨(-484), (-93141), (some ⟨16549, (-52353), (-18305), 0⟩)⟩ (.node (.node .empty ⟨(-477), (-93019), (some ⟨16494, (-51489), (-18718), 0⟩)⟩ .empty) ⟨(-468), (-92827), (some ⟨16336, (-51219), (-18822), 0⟩)⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-446), (-91921), (some ⟨16994, (-48251), (-21302), 470⟩)⟩ .empty) ⟨(-439), (-91586), (some ⟨18356, (-52780), (-22957), 4055⟩)⟩ (.node .empty ⟨(-434), (-91268), (some ⟨19202, (-55190), (-24253), 6358⟩)⟩ .empty)) ⟨(-429), (-90931), (some ⟨20118, (-57827), (-25646), 8853⟩)⟩ (.node (.node .empty ⟨(-423), (-90389), (some ⟨21810, (-63775), (-27478), 13236⟩)⟩ .empty) ⟨(-415), (-89675), (some ⟨23547, (-68667), (-30178), 17976⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-455), (-92384), (some ⟨16150, (-50951), (-18969), 0⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-455), (-92384), (some ⟨16150, (-50951), (-18969), 0⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-398), (-87706), (some ⟨28205, (-82193), (-37193), 30654⟩)⟩ .empty) ⟨(-387), (-85937), (some ⟨32193, (-94136), (-42948), 41431⟩)⟩ (.node .empty ⟨(-376), (-84000), (some ⟨36642, (-106826), (-49870), 53653⟩)⟩ .empty)) ⟨(-365), (-81658), (some ⟨42484, (-124140), (-58453), 69506⟩)⟩ (.node (.node .empty ⟨(-354), (-78672), (some ⟨49814, (-145950), (-69159), 89373⟩)⟩ .empty) ⟨(-343), (-74807), (some ⟨57560, (-167139), (-82120), 111130⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-325), (-66912), (some ⟨75710, (-216749), (-111595), 161002⟩)⟩ .empty) ⟨(-319), (-64156), (some ⟨81903, (-232250), (-123656), 179394⟩)⟩ .empty) ⟨(-314), (-60701), (some ⟨89366, (-253131), (-135876), 200292⟩)⟩ (.node (.node .empty ⟨(-310), (-58034), (some ⟨93892, (-263783), (-145696), 214416⟩)⟩ .empty) ⟨(-307), (-55764), (some ⟨98893, (-277390), (-154405), 228756⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-333), (-70809), (some ⟨66046, (-190114), (-96709), 135240⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-333), (-70809), (some ⟨66046, (-190114), (-96709), 135240⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-407), (-88796), (some ⟨25397, (-73680), (-33221), 23097⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-407), (-88796), (some ⟨25397, (-73680), (-33221), 23097⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-301), (-50690), (some ⟨107827, (-299694), (-172683), 256140⟩)⟩ .empty) ⟨(-298), (-47552), (some ⟨114067, (-316697), (-183648), 274143⟩)⟩ (.node .empty ⟨(-295), (-44181), (some ⟨117668, (-323982), (-193630), 286983⟩)⟩ .empty)) ⟨(-293), (-41793), (some ⟨122058, (-335657), (-201834), 300002⟩)⟩ (.node (.node .empty ⟨(-291), (-39333), (some ⟨123448, (-336805), (-208457), 306935⟩)⟩ .empty) ⟨(-289), (-36478), (some ⟨128308, (-349780), (-217568), 321401⟩)⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-285), (-30574), (some ⟨135324, (-364035), (-234989), 344103⟩)⟩ .empty) ⟨(-283), (-27407), (some ⟨140627, (-377883), (-245466), 360262⟩)⟩ (.node .empty ⟨(-281), (-24141), (some ⟨141965, (-378525), (-253622), 368497⟩)⟩ .empty)) ⟨(-279), (-20895), (some ⟨147627, (-393231), (-265148), 386053⟩)⟩ (.node (.node .empty ⟨(-277), (-17369), (some ⟨149095, (-394228), (-274140), 395270⟩)⟩ .empty) ⟨(-275), (-13666), (some ⟨155052, (-409538), (-286774), 414171⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-287), (-33615), (some ⟨133723, (-362433), (-227328), 335951⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-287), (-33615), (some ⟨133723, (-362433), (-227328), 335951⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-271), (-4901), (some ⟨162087, (-424270), (-309940), 443146⟩)⟩ .empty) ⟨(-269), (-123), (some ⟨163829, (-426047), (-320901), 454657⟩)⟩ (.node .empty ⟨(-267), 4935, (some ⟨165115, (-426510), (-331987), 465745⟩)⟩ .empty)) ⟨(-265), 10314, (some ⟨166639, (-427796), (-343757), 477868⟩)⟩ (.node (.node .empty ⟨(-263), 16030, (some ⟨167504, (-427223), (-355522), 489215⟩)⟩ .empty) ⟨(-261), 22057, (some ⟨164661, (-416024), (-364763), 493614⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-257), 35257, (some ⟨153777, (-380632), (-380150), 494025⟩)⟩ .empty) ⟨(-255), 42466, (some ⟨147837, (-362713), (-388016), 494381⟩)⟩ .empty) ⟨(-253), 50097, (some ⟨141554, (-344620), (-395999), 494831⟩)⟩ (.node (.node .empty ⟨(-251), 58175, (some ⟨135289, (-325872), (-404285), 494999⟩)⟩ .empty) ⟨(-249), 66680, (some ⟨128297, (-307514), (-412521), 495710⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-259), 28459, (some ⟨159380, (-398383), (-372398), 493760⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-259), 28459, (some ⟨159380, (-398383), (-372398), 493760⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-273), (-9437), (some ⟨156439, (-410221), (-296542), 424029⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-273), (-9437), (some ⟨156439, (-410221), (-296542), 424029⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-304), (-53392), (some ⟨102148, (-284297), (-162617), 239705⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-304), (-53392), (some ⟨102148, (-284297), (-162617), 239705⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-247), 75630, (some ⟨120950, (-288984), (-420894), 496537⟩)⟩ .empty) ⟨(-246), 80274, (some ⟨117141, (-279652), (-425134), 496995⟩)⟩ (.node .empty ⟨(-245), 85032, (some ⟨113240, (-270275), (-429410), 497483⟩)⟩ .empty)) ⟨(-244), 89907, (some ⟨109248, (-260853), (-433724), 498003⟩)⟩ (.node (.node .empty ⟨(-243), 94896, (some ⟨105169, (-251405), (-438080), 498568⟩)⟩ .empty) ⟨(-242), 100001, (some ⟨101002, (-241931), (-442481), 499180⟩)⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-240), 110571, (some ⟨92628, (-222489), (-451518), 500228⟩)⟩ .empty) ⟨(-239), 116052, (some ⟨88167, (-212891), (-456038), 500957⟩)⟩ (.node .empty ⟨(-238), 121658, (some ⟨83612, (-203246), (-460603), 501725⟩)⟩ .empty)) ⟨(-237), 127383, (some ⟨78971, (-193594), (-465222), 502558⟩)⟩ (.node (.node .empty ⟨(-236), 133233, (some ⟨74235, (-183901), (-469890), 503436⟩)⟩ .empty) ⟨(-235), 139132, (some ⟨62825, (-160080), (-467158), 491353⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-241), 105225, (some ⟨96993, (-232042), (-447040), 499536⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-241), 105225, (some ⟨96993, (-232042), (-447040), 499536⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-233), 151790, (some ⟨34656, (-103564), (-455105), 457298⟩)⟩ .empty) ⟨(-232), 158232, (some ⟨16057, (-67923), (-443262), 431720⟩)⟩ (.node .empty ⟨(-231), 164297, (some ⟨(-839), (-36816), (-432961), 409498⟩)⟩ .empty)) ⟨(-230), 170368, (some ⟨(-18396), (-6105), (-421377), 386336⟩)⟩ (.node (.node .empty ⟨(-229), 176598, (some ⟨(-28386), 10068, (-419202), 378232⟩)⟩ .empty) ⟨(-228), 183168, (some ⟨(-29408), 10587, (-428928), 387958⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-226), 196930, (some ⟨(-31528), 11671, (-449298), 408328⟩)⟩ .empty) ⟨(-225), 204097, (some ⟨(-32623), 12234, (-459970), 419000⟩)⟩ .empty) ⟨(-224), 211563, (some ⟨(-33837), 12890, (-470873), 429903⟩)⟩ (.node (.node .empty ⟨(-223), 217387, (some ⟨(-280117), 107852, (-40970), 0⟩)⟩ .empty) ⟨(-222), 219972, (some ⟨(-282031), 107725, (-40970), 0⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-227), 189956, (some ⟨(-30415), 11088, (-439001), 398031⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-227), 189956, (some ⟨(-30415), 11088, (-439001), 398031⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-234), 145293, (some ⟨46426, (-126597), (-458556), 469668⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-234), 145293, (some ⟨46426, (-126597), (-458556), 469668⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-220), 225157, (some ⟨(-285604), 107102, (-40970), 0⟩)⟩ .empty) ⟨(-219), 227757, (some ⟨(-287252), 106609, (-40970), 0⟩)⟩ (.node .empty ⟨(-218), 230362, (some ⟨(-289091), 106468, (-40970), 0⟩)⟩ .empty)) ⟨(-217), 232878, (some ⟨(-292123), 95627, (-35248), 0⟩)⟩ (.node (.node .empty ⟨(-216), 235386, (some ⟨(-294588), 95553, (-34768), 0⟩)⟩ .empty) ⟨(-215), 237899, (some ⟨(-297064), 95412, (-34253), 0⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-213), 242948, (some ⟨(-302041), 95058, (-33184), 0⟩)⟩ .empty) ⟨(-212), 245084, (some ⟨(-307594), 48842, (-9549), 0⟩)⟩ .empty) ⟨(-211), 247099, (some ⟨(-310151), 41073, (-5283), 0⟩)⟩ (.node (.node .empty ⟨(-210), 249102, (some ⟨(-312182), 40177, (-4479), 0⟩)⟩ .empty) ⟨(-209), 251104, (some ⟨(-314198), 39478, (-3774), 0⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-214), 240421, (some ⟨(-299542), 95334, (-33769), 0⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-214), 240421, (some ⟨(-299542), 95334, (-33769), 0⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-207), 255101, (some ⟨(-318250), 37690, (-2170), 0⟩)⟩ .empty) ⟨(-206), 257064, (some ⟨(-319180), 32073, 0, 0⟩)⟩ (.node .empty ⟨(-205), 259017, (some ⟨(-319308), 30099, 0, 0⟩)⟩ .empty)) ⟨(-204), 260964, (some ⟨(-319825), 28783, 0, 0⟩)⟩ (.node (.node .empty ⟨(-203), 262903, (some ⟨(-319845), 26808, 0, 0⟩)⟩ .empty) ⟨(-202), 264835, (some ⟨(-319806), 24834, 0, 0⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-193), 267699, (some ⟨(-243017), (-358279), 14079, 149136⟩)⟩ .empty) ⟨(-188), 267706, (some ⟨(-241595), (-362084), 12552, 152192⟩)⟩ .empty) ⟨(-177), 267850, (some ⟨(-237525), (-372545), 8213, 160709⟩)⟩ (.node (.node .empty ⟨(-166), 267892, (some ⟨(-232548), (-385098), 2831, 171089⟩)⟩ .empty) ⟨(-157), 268135, (some ⟨(-229377), (-392676), 0, 176715⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-201), 266759, (some ⟨(-319224), 22212, 0, 0⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-201), 266759, (some ⟨(-319224), 22212, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-208), 253104, (some ⟨(-316230), 38519, (-2939), 0⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-208), 253104, (some ⟨(-316230), 38519, (-2939), 0⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-221), 222562, (some ⟨(-283930), 107594, (-40970), 0⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-221), 222562, (some ⟨(-283930), 107594, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-248), 71098, (some ⟨124668, (-298272), (-416690), 496109⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-248), 71098, (some ⟨124668, (-298272), (-416690), 496109⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-145), 269256, (some ⟨(-231835), (-409663), 0, 188801⟩)⟩ .empty) ⟨(-140), 270066, (some ⟨(-232658), (-415609), 0, 192817⟩)⟩ (.node .empty ⟨(-135), 270884, (some ⟨(-230673), (-421941), (-2198), 197527⟩)⟩ .empty)) ⟨(-130), 271936, (some ⟨(-227706), (-431624), (-5824), 205322⟩)⟩ (.node (.node .empty ⟨(-125), 273097, (some ⟨(-224024), (-442415), (-10231), 214180⟩)⟩ .empty) ⟨(-120), 274379, (some ⟨(-217815), (-450412), (-16065), 221012⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-110), 277708, (some ⟨(-208994), (-476899), (-26605), 242456⟩)⟩ .empty) ⟨(-104), 279888, (some ⟨(-203340), (-494527), (-33165), 256238⟩)⟩ (.node .empty ⟨(-98), 282309, (some ⟨(-194379), (-511916), (-42429), 270578⟩)⟩ .empty)) ⟨(-92), 285429, (some ⟨(-186959), (-534475), (-50816), 288053⟩)⟩ (.node (.node .empty ⟨(-86), 288540, (some ⟨(-177360), (-555511), (-60410), 304270⟩)⟩ .empty) ⟨(-79), 292523, (some ⟨(-165042), (-583111), (-72790), 325549⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-115), 276064, (some ⟨(-214253), (-462563), (-20363), 230520⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-115), 276064, (some ⟨(-214253), (-462563), (-20363), 230520⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-63), 304332, (some ⟨(-131558), (-670927), (-109623), 395281⟩)⟩ .empty) ⟨(-54), 312178, (some ⟨(-105869), (-716036), (-134009), 430868⟩)⟩ (.node .empty ⟨(-45), 322577, (some ⟨(-75276), (-779659), (-166305), 483609⟩)⟩ .empty)) ⟨(-36), 333749, (some ⟨(-40985), (-841083), (-199493), 533122⟩)⟩ (.node (.node .empty ⟨(-27), 346778, (some ⟨(-2597), (-921982), (-238497), 597959⟩)⟩ .empty) ⟨(-18), 362651, (some ⟨40635, (-1000792), (-281335), 662732⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-1), 396991, (some ⟨132990, (-1140596), (-370655), 782862⟩)⟩ .empty) ⟨7, 416984, (some ⟨178914, (-1193743), (-413763), 832285⟩)⟩ .empty) ⟨13, 433536, (some ⟨214021, (-1231123), (-446495), 868240⟩)⟩ (.node (.node .empty ⟨18, 447675, (some ⟨237977, (-1233514), (-466441), 877495⟩)⟩ .empty) ⟨23, 462862, (some ⟨260708, (-1234996), (-484964), 885627⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-9), 379005, (some ⟨87778, (-1075237), (-327011), 725752⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-9), 379005, (some ⟨87778, (-1075237), (-327011), 725752⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-71), 298285, (some ⟨(-149255), (-628279), (-91183), 362049⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-71), 298285, (some ⟨(-149255), (-628279), (-91183), 362049⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨31, 487689, (some ⟨281263, (-1184339), (-495403), 858364⟩)⟩ .empty) ⟨34, 498428, (some ⟨283419, (-1151200), (-492879), 836854⟩)⟩ (.node .empty ⟨37, 508655, (some ⟨282137, (-1092407), (-489991), 804617⟩)⟩ .empty)) ⟨40, 517195, (some ⟨273174, (-1033559), (-474849), 762187⟩)⟩ (.node (.node .empty ⟨43, 527629, (some ⟨259071, (-965132), (-454083), 711636⟩)⟩ .empty) ⟨45, 534547, (some ⟨242962, (-903147), (-432964), 665306⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨49, 547753, (some ⟨204060, (-773991), (-383429), 566001⟩)⟩ .empty) ⟨51, 553941, (some ⟨176145, (-692730), (-349835), 503063⟩)⟩ .empty) ⟨53, 559768, (some ⟨148079, (-616185), (-316311), 442909⟩)⟩ (.node (.node .empty ⟨55, 565188, (some ⟨116813, (-537793), (-279112), 379620⟩)⟩ .empty) ⟨57, 569456, (some ⟨111689, (-529942), (-267353), 364958⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨47, 541269, (some ⟨223239, (-835246), (-407946), 613771⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨47, 541269, (some ⟨223239, (-835246), (-407946), 613771⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨61, 578823, (some ⟨99101, (-509867), (-239634), 330205⟩)⟩ .empty) ⟨63, 582656, (some ⟨61180, (-422890), (-194531), 258204⟩)⟩ (.node .empty ⟨65, 586245, (some ⟨31757, (-360927), (-157696), 203076⟩)⟩ .empty)) ⟨67, 589599, (some ⟨21204, (-337263), (-141973), 180308⟩)⟩ (.node (.node .empty ⟨69, 592822, (some ⟨20844, (-334337), (-137169), 174307⟩)⟩ .empty) ⟨71, 595454, (some ⟨8974, (-324217), (-111651), 146244⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨73, 597828, (some ⟨(-13176), (-266792), (-88698), 107120⟩)⟩ .empty) ⟨74, 598927, (some ⟨(-30318), (-226676), (-71827), 79601⟩)⟩ .empty) ⟨75, 599944, (some ⟨(-46342), (-190297), (-56298), 54820⟩)⟩ (.node (.node .empty ⟨76, 600883, (some ⟨(-62939), (-154231), (-40480), 30278⟩)⟩ .empty) ⟨77, 601733, (some ⟨(-79505), (-119907), (-24820), 6775⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨72, 596780, (some ⟨2348, (-305079), (-104200), 133214⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨72, 596780, (some ⟨2348, (-305079), (-104200), 133214⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨59, 574016, (some ⟨106495, (-522218), (-254988), 349771⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨59, 574016, (some ⟨106495, (-522218), (-254988), 349771⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨27, 475251, (some ⟨273939, (-1218450), (-493693), 878812⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨27, 475251, (some ⟨273939, (-1218450), (-493693), 878812⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨79, 603308, (some ⟨(-83076), (-109085), (-20549), 0⟩)⟩ .empty) ⟨80, 604083, (some ⟨(-82228), (-108861), (-20672), 0⟩)⟩ (.node .empty ⟨81, 604858, (some ⟨(-81383), (-108639), (-20793), 0⟩)⟩ .empty)) ⟨82, 605627, (some ⟨(-80624), (-108067), (-20993), 0⟩)⟩ (.node (.node .empty ⟨83, 606385, (some ⟨(-79773), (-107911), (-21098), 0⟩)⟩ .empty) ⟨84, 607138, (some ⟨(-78959), (-107622), (-21231), 0⟩)⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨86, 608624, (some ⟨(-77026), (-108231), (-21234), 0⟩)⟩ .empty) ⟨87, 609199, (some ⟨(-73761), (-117031), (-19347), 0⟩)⟩ (.node .empty ⟨88, 609872, (some ⟨(-72865), (-116624), (-19516), 0⟩)⟩ .empty)) ⟨89, 610542, (some ⟨(-71993), (-116153), (-19698), 0⟩)⟩ (.node (.node .empty ⟨90, 611206, (some ⟨(-71111), (-115748), (-19864), 0⟩)⟩ .empty) ⟨91, 611880, (some ⟨(-70256), (-115279), (-20043), 0⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨85, 607894, (some ⟨(-78223), (-107046), (-21427), 0⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨85, 607894, (some ⟨(-78223), (-107046), (-21427), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨93, 613205, (some ⟨(-68551), (-114405), (-20382), 0⟩)⟩ .empty) ⟨94, 613822, (some ⟨(-67721), (-113934), (-20556), 0⟩)⟩ (.node .empty ⟨95, 614453, (some ⟨(-82872), (-112352), (-9758), 0⟩)⟩ .empty)) ⟨96, 614951, (some ⟨(-93521), (-110821), (-2397), 0⟩)⟩ (.node (.node .empty ⟨97, 615386, (some ⟨(-96933), (-109940), 0, 0⟩)⟩ .empty) ⟨98, 615800, (some ⟨(-96521), (-109750), 0, 0⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨100, 616610, (some ⟨(-95714), (-109382), 0, 0⟩)⟩ .empty) ⟨101, 617006, (some ⟨(-95320), (-109204), 0, 0⟩)⟩ .empty) ⟨102, 617396, (some ⟨(-94932), (-109031), 0, 0⟩)⟩ (.node (.node .empty ⟨103, 617781, (some ⟨(-94549), (-108863), 0, 0⟩)⟩ .empty) ⟨104, 618161, (some ⟨(-94172), (-108698), 0, 0⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨99, 616209, (some ⟨(-96114), (-109563), 0, 0⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨99, 616209, (some ⟨(-96114), (-109563), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨92, 612523, (some ⟨(-69389), (-114877), (-20205), 0⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨92, 612523, (some ⟨(-69389), (-114877), (-20205), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨119, 619184, (some ⟨(-115402), (-182005), 3740, 57729⟩)⟩ .empty) ⟨129, 619209, (some ⟨(-113425), (-187269), 1587, 61996⟩)⟩ (.node .empty ⟨137, 619238, (some ⟨(-111899), (-191475), 0, 65280⟩)⟩ .empty)) ⟨145, 619386, (some ⟨(-111977), (-195473), 0, 67730⟩)⟩ (.node (.node .empty ⟨153, 619588, (some ⟨(-111565), (-202372), 0, 71475⟩)⟩ .empty) ⟨161, 620041, (some ⟨(-110360), (-207995), (-88), 73880⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨174, 621413, (some ⟨(-102018), (-221684), (-6470), 83619⟩)⟩ .empty) ⟨180, 622209, (some ⟨(-96531), (-227426), (-10494), 87936⟩)⟩ .empty) ⟨185, 622894, (some ⟨(-92499), (-234912), (-13719), 93503⟩)⟩ (.node (.node .empty ⟨190, 623618, (some ⟨(-87800), (-241906), (-17115), 98448⟩)⟩ .empty) ⟨195, 624495, (some ⟨(-83035), (-251721), (-21058), 105785⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨168, 620708, (some ⟨(-105988), (-215583), (-3589), 79411⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨168, 620708, (some ⟨(-105988), (-215583), (-3589), 79411⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨206, 626715, (some ⟨(-70721), (-270143), (-29975), 118930⟩)⟩ .empty) ⟨212, 628413, (some ⟨(-63328), (-283691), (-35894), 129111⟩)⟩ (.node .empty ⟨220, 630475, (some ⟨(-51997), (-299245), (-44308), 140801⟩)⟩ .empty)) ⟨228, 632825, (some ⟨(-40434), (-318047), (-52845), 154497⟩)⟩ (.node (.node .empty ⟨237, 636198, (some ⟨(-25924), (-338811), (-63198), 169639⟩)⟩ .empty) ⟨247, 639897, (some ⟨(-8137), (-361879), (-75537), 186525⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨273, 652652, (some ⟨46289, (-420851), (-112128), 231316⟩)⟩ .empty) ⟨289, 662165, (some ⟨83819, (-449111), (-135654), 254514⟩)⟩ .empty) ⟨305, 672818, (some ⟨115521, (-444210), (-149662), 253773⟩)⟩ (.node (.node .empty ⟨321, 683396, (some ⟨131726, (-392192), (-147165), 220613⟩)⟩ .empty) ⟨713, 706516, (some ⟨16720, (-53504), (-17772), 0⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨259, 645450, (some ⟨16164, (-391794), (-92776), 209419⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨259, 645450, (some ⟨16164, (-391794), (-92776), 209419⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨200, 625463, (some ⟨(-77603), (-259693), (-24983), 111463⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨200, 625463, (some ⟨(-77603), (-259693), (-24983), 111463⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨105, 618499, (some ⟨(-95493), (-118808), 0, 7633⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨105, 618499, (some ⟨(-95493), (-118808), 0, 7633⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨78, 602524, (some ⟨(-83860), (-109653), (-20346), 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨78, 602524, (some ⟨(-83860), (-109653), (-20346), 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-150), 268619, (some ⟨(-231009), (-403376), 0, 184453⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-150), 268619, (some ⟨(-231009), (-403376), 0, 184453⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-637), (-140226), (some ⟨16720, (-53504), (-17772), 0⟩)⟩ .empty) ⟨(-598), (-139909), (some ⟨16728, (-52182), (-18421), 0⟩)⟩ .empty) ⟨(-573), (-139320), (some ⟨16447, (-52015), (-18452), 0⟩)⟩ (.node .empty ⟨(-556), (-138907), (some ⟨16244, (-50575), (-19121), 0⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-530), (-137498), (some ⟨15320, (-48473), (-19984), 0⟩)⟩ .empty) ⟨(-512), (-135805), (some ⟨15104, (-44648), (-22149), 0⟩)⟩ .empty) ⟨(-495), (-133004), (some ⟨17936, (-53479), (-27470), 8974⟩)⟩ (.node .empty ⟨(-478), (-129571), (some ⟨21455, (-64974), (-34482), 20874⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-544), (-138586), (some ⟨15876, (-49512), (-19576), 0⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-544), (-138586), (some ⟨15876, (-49512), (-19576), 0⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllr : Staircase := (.node (.node (.node (.node .empty ⟨(-440), (-117056), (some ⟨33068, (-100896), (-60629), 62100⟩)⟩ .empty) ⟨(-422), (-108876), (some ⟨40224, (-122153), (-81057), 91437⟩)⟩ .empty) ⟨(-405), (-98292), (some ⟨48434, (-146534), (-108401), 128999⟩)⟩ (.node .empty ⟨(-391), (-84771), (some ⟨53483, (-160126), (-137416), 163486⟩)⟩ .empty)) ⟨(-379), (-67848), (some ⟨53547, (-160882), (-166551), 192969⟩)⟩ (.node (.node .empty ⟨(-369), (-49601), (some ⟨48313, (-148964), (-193005), 214646⟩)⟩ .empty) ⟨(-361), (-31091), (some ⟨37962, (-125793), (-213609), 225991⟩)⟩ (.node .empty ⟨(-355), (-14921), (some ⟨24390, (-95958), (-226418), 226828⟩)⟩ .empty)))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-459), (-123935), (some ⟨26378, (-80549), (-45221), 38209⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-459), (-123935), (some ⟨26378, (-80549), (-45221), 38209⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-346), 13713, (some ⟨(-15011), (-16623), (-229109), 198518⟩)⟩ .empty) ⟨(-343), 24225, (some ⟨(-30692), 10940, (-227258), 186288⟩)⟩ .empty) ⟨(-340), 35222, (some ⟨(-33635), 12356, (-241868), 200898⟩)⟩ (.node .empty ⟨(-338), 43314, (some ⟨(-35713), 13357, (-252291), 211321⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-334), 54161, (some ⟨(-167153), 63846, (-40970), 0⟩)⟩ .empty) ⟨(-333), 55952, (some ⟨(-168524), 63862, (-40970), 0⟩)⟩ .empty) ⟨(-332), 57744, (some ⟨(-169760), 63660, (-40970), 0⟩)⟩ (.node .empty ⟨(-331), 59539, (some ⟨(-170977), 63456, (-40970), 0⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-336), 51779, (some ⟨(-38015), 14520, (-263162), 222192⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-336), 51779, (some ⟨(-38015), 14520, (-263162), 222192⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-329), 63027, (some ⟨(-174711), 51553, (-34786), 0⟩)⟩ .empty) ⟨(-328), 64708, (some ⟨(-176375), 51349, (-34386), 0⟩)⟩ .empty) ⟨(-327), 66392, (some ⟨(-178041), 51143, (-33985), 0⟩)⟩ (.node .empty ⟨(-326), 68079, (some ⟨(-179711), 50936, (-33584), 0⟩)⟩ .empty)) ⟨(-325), 69770, (some ⟨(-181384), 50728, (-33181), 0⟩)⟩ (.node (.node .empty ⟨(-324), 71411, (some ⟨(-183468), 44386, (-29699), 0⟩)⟩ .empty) ⟨(-323), 73039, (some ⟨(-185143), 43347, (-28889), 0⟩)⟩ (.node .empty ⟨(-322), 74681, (some ⟨(-186756), 43158, (-28506), 0⟩)⟩ .empty)))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-330), 61334, (some ⟨(-172307), 63458, (-40970), 0⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-330), 61334, (some ⟨(-172307), 63458, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-350), 307, (some ⟨6489, (-58560), (-232017), 217652⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-350), 307, (some ⟨6489, (-58560), (-232017), 217652⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-320), 77964, (some ⟨(-189978), 43037, (-27868), 0⟩)⟩ .empty) ⟨(-319), 79384, (some ⟨(-193319), 17005, (-14516), 0⟩)⟩ .empty) ⟨(-318), 80703, (some ⟨(-195236), 8670, (-10089), 0⟩)⟩ (.node .empty ⟨(-317), 82004, (some ⟨(-196601), 7473, (-9257), 0⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-315), 84602, (some ⟨(-199225), 6455, (-8286), 0⟩)⟩ .empty) ⟨(-314), 85899, (some ⟨(-200542), 5848, (-7752), 0⟩)⟩ .empty) ⟨(-313), 87176, (some ⟨(-201991), 3220, (-6204), 0⟩)⟩ (.node .empty ⟨(-312), 88445, (some ⟨(-203314), 2164, (-5449), 0⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-316), 83303, (some ⟨(-197911), 6997, (-8788), 0⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-316), 83303, (some ⟨(-197911), 6997, (-8788), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-310), 91049, (some ⟨(-205917), 449, (-4140), 0⟩)⟩ .empty) ⟨(-309), 92339, (some ⟨(-207210), (-405), (-3489), 0⟩)⟩ .empty) ⟨(-308), 93607, (some ⟨(-208500), (-1323), (-2808), 0⟩)⟩ (.node .empty ⟨(-307), 94794, (some ⟨(-208829), (-8427), 0, 0⟩)⟩ .empty)) ⟨(-306), 95959, (some ⟨(-208802), (-9783), 0, 0⟩)⟩ (.node (.node .empty ⟨(-305), 97117, (some ⟨(-208854), (-10968), 0, 0⟩)⟩ .empty) ⟨(-304), 98231, (some ⟨(-208503), (-12683), 0, 0⟩)⟩ (.node .empty ⟨(-303), 99365, (some ⟨(-208101), (-14399), 0, 0⟩)⟩ .empty)))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-311), 89742, (some ⟨(-204613), 1371, (-4827), 0⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-311), 89742, (some ⟨(-204613), 1371, (-4827), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-286), 101671, (some ⟨(-160168), (-247794), 6101, 92885⟩)⟩ .empty) ⟨(-274), 101728, (some ⟨(-157488), (-253610), 3210, 97880⟩)⟩ .empty) ⟨(-259), 103212, (some ⟨(-157637), (-271489), 0, 112837⟩)⟩ (.node .empty ⟨(-239), 107644, (some ⟨(-153173), (-281054), (-6649), 122364⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-197), 125909, (some ⟨(-128302), (-339608), (-40957), 176996⟩)⟩ .empty) ⟨(-177), 142399, (some ⟨(-108220), (-387268), (-67320), 219379⟩)⟩ .empty) ⟨(-160), 160002, (some ⟨(-82520), (-436292), (-99233), 264663⟩)⟩ (.node .empty ⟨(-145), 180894, (some ⟨(-50560), (-491833), (-138558), 318014⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-219), 113999, (some ⟨(-143002), (-303708), (-20588), 144040⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-219), 113999, (some ⟨(-143002), (-303708), (-20588), 144040⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-119), 226952, (some ⟨18252, (-609879), (-223851), 432453⟩)⟩ .empty) ⟨(-108), 250239, (some ⟨50429, (-652872), (-264723), 479972⟩)⟩ .empty) ⟨(-98), 270703, (some ⟨78129, (-680347), (-300734), 516115⟩)⟩ (.node .empty ⟨(-90), 292235, (some ⟨94120, (-679073), (-322215), 527524⟩)⟩ .empty)) ⟨(-84), 306675, (some ⟨99365, (-658820), (-330287), 520527⟩)⟩ (.node (.node .empty ⟨(-79), 320480, (some ⟨97519, (-629371), (-329230), 502759⟩)⟩ .empty) ⟨(-75), 331812, (some ⟨94082, (-595005), (-327909), 484090⟩)⟩ (.node .empty ⟨(-71), 342734, (some ⟨82386, (-552671), (-314333), 451593⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-131), 203191, (some ⟨(-15488), (-554343), (-181594), 377200⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-131), 203191, (some ⟨(-15488), (-554343), (-181594), 377200⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-302), 100512, (some ⟨(-207257), (-16639), 0, 0⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-302), 100512, (some ⟨(-207257), (-16639), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-321), 76324, (some ⟨(-188355), 43229, (-28254), 0⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-321), 76324, (some ⟨(-188355), 43229, (-28254), 0⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-64), 360790, (some ⟨37329, (-427954), (-260985), 349534⟩)⟩ .empty) ⟨(-61), 369141, (some ⟨9539, (-363031), (-227624), 293133⟩)⟩ .empty) ⟨(-58), 376736, (some ⟨(-19133), (-303515), (-192278), 237839⟩)⟩ (.node .empty ⟨(-55), 383527, (some ⟨(-27265), (-294564), (-179053), 221544⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-50), 393766, (some ⟨(-49500), (-262024), (-145342), 177408⟩)⟩ .empty) ⟨(-48), 397384, (some ⟨(-58590), (-254028), (-128831), 158604⟩)⟩ .empty) ⟨(-46), 401167, (some ⟨(-62733), (-249495), (-120253), 148486⟩)⟩ (.node .empty ⟨(-44), 404918, (some ⟨(-78012), (-211054), (-103651), 119814⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-52), 389817, (some ⟨(-36587), (-281862), (-164276), 202509⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-52), 389817, (some ⟨(-36587), (-281862), (-164276), 202509⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-40), 410815, (some ⟨(-115737), (-138827), (-56515), 52006⟩)⟩ .empty) ⟨(-38), 413045, (some ⟨(-120944), (-132018), (-47108), 40727⟩)⟩ .empty) ⟨(-36), 415382, (some ⟨(-123553), (-129317), (-40654), 33478⟩)⟩ (.node .empty ⟨(-35), 416697, (some ⟨(-127234), (-126293), (-33324), 25418⟩)⟩ .empty)) ⟨(-34), 418005, (some ⟨(-128762), (-120590), (-31680), 22094⟩)⟩ (.node (.node .empty ⟨(-33), 419235, (some ⟨(-128172), (-120568), (-31507), 21796⟩)⟩ .empty) ⟨(-32), 420441, (some ⟨(-128290), (-118909), (-30734), 20464⟩)⟩ (.node .empty ⟨(-31), 421644, (some ⟨(-127529), (-118320), (-31214), 20643⟩)⟩ .empty)))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-42), 407942, (some ⟨(-105049), (-162060), (-69201), 71350⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-42), 407942, (some ⟨(-105049), (-162060), (-69201), 71350⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-29), 423952, (some ⟨(-127775), (-115697), (-29344), 17876⟩)⟩ .empty) ⟨(-28), 425057, (some ⟨(-127195), (-114771), (-29644), 17797⟩)⟩ .empty) ⟨(-27), 426037, (some ⟨(-131496), (-104239), (-25071), 10403⟩)⟩ (.node .empty ⟨(-26), 427249, (some ⟨(-137732), (-91509), (-17925), 0⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-24), 429447, (some ⟨(-136170), (-93099), (-17689), 0⟩)⟩ .empty) ⟨(-23), 430510, (some ⟨(-135498), (-93064), (-17794), 0⟩)⟩ .empty) ⟨(-22), 431591, (some ⟨(-134828), (-93035), (-17897), 0⟩)⟩ (.node .empty ⟨(-21), 432698, (some ⟨(-134241), (-92527), (-18127), 0⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-25), 428324, (some ⟨(-136774), (-93600), (-17456), 0⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-25), 428324, (some ⟨(-136774), (-93600), (-17456), 0⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-19), 434834, (some ⟨(-132908), (-92491), (-18322), 0⟩)⟩ .empty) ⟨(-18), 435877, (some ⟨(-132339), (-91979), (-18547), 0⟩)⟩ .empty) ⟨(-17), 436923, (some ⟨(-131780), (-91464), (-18771), 0⟩)⟩ (.node .empty ⟨(-16), 438036, (some ⟨(-130545), (-94126), (-18173), 0⟩)⟩ .empty)) ⟨(-15), 439086, (some ⟨(-129961), (-93621), (-18396), 0⟩)⟩ (.node (.node .empty ⟨(-14), 440141, (some ⟨(-129191), (-93981), (-18395), 0⟩)⟩ .empty) ⟨(-13), 441038, (some ⟨(-126504), (-102468), (-16299), 0⟩)⟩ (.node .empty ⟨(-12), 442012, (some ⟨(-124873), (-105971), (-15494), 0⟩)⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-20), 433753, (some ⟨(-133665), (-92017), (-18354), 0⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-20), 433753, (some ⟨(-133665), (-92017), (-18354), 0⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-30), 422810, (some ⟨(-127232), (-117198), (-31039), 20045⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-30), 422810, (some ⟨(-127232), (-117198), (-31039), 20045⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨(-10), 443894, (some ⟨(-123176), (-105952), (-15714), 0⟩)⟩ .empty) ⟨(-9), 444820, (some ⟨(-122285), (-106105), (-15781), 0⟩)⟩ .empty) ⟨(-8), 445757, (some ⟨(-121410), (-106191), (-15865), 0⟩)⟩ (.node .empty ⟨(-7), 446703, (some ⟨(-120534), (-106275), (-15948), 0⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨(-5), 448401, (some ⟨(-142819), (-104265), 0, 0⟩)⟩ .empty) ⟨(-4), 449131, (some ⟨(-142433), (-104139), 0, 0⟩)⟩ .empty) ⟨(-3), 449873, (some ⟨(-141845), (-104329), 0, 0⟩)⟩ (.node .empty ⟨(-2), 450587, (some ⟨(-141463), (-104213), 0, 0⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨(-6), 447645, (some ⟨(-143365), (-104146), 0, 0⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨(-6), 447645, (some ⟨(-143365), (-104146), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlr : Staircase := (.node (.node (.node (.node .empty ⟨0, 452009, (some ⟨(-140497), (-104301), 0, 0⟩)⟩ .empty) ⟨1, 452747, (some ⟨(-139056), (-105716), 0, 0⟩)⟩ .empty) ⟨2, 453428, (some ⟨(-138661), (-105620), 0, 0⟩)⟩ (.node .empty ⟨3, 454157, (some ⟨(-135237), (-109729), 0, 0⟩)⟩ .empty)) ⟨4, 454804, (some ⟨(-134790), (-109642), 0, 0⟩)⟩ (.node (.node .empty ⟨16, 456051, (some ⟨(-158189), (-235430), 8609, 84354⟩)⟩ .empty) ⟨32, 456234, (some ⟨(-154659), (-244701), 4818, 91860⟩)⟩ (.node .empty ⟨42, 456574, (some ⟨(-150945), (-253982), 536, 99832⟩)⟩ .empty)))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨(-1), 451309, (some ⟨(-140876), (-104407), 0, 0⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨(-1), 451309, (some ⟨(-140876), (-104407), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨57, 458108, (some ⟨(-150733), (-257597), 0, 102298⟩)⟩ .empty) ⟨63, 459097, (some ⟨(-148885), (-258340), (-1239), 102808⟩)⟩ .empty) ⟨69, 460342, (some ⟨(-145737), (-262564), (-4103), 106537⟩)⟩ (.node .empty ⟨75, 461866, (some ⟨(-138393), (-269091), (-10573), 112870⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨87, 466194, (some ⟨(-124638), (-294343), (-22733), 132478⟩)⟩ .empty) ⟨94, 469457, (some ⟨(-114667), (-310818), (-31627), 145768⟩)⟩ .empty) ⟨102, 473183, (some ⟨(-103264), (-330603), (-41390), 161022⟩)⟩ (.node .empty ⟨111, 478501, (some ⟨(-88509), (-352714), (-53492), 178088⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨81, 463928, (some ⟨(-131988), (-282473), (-16615), 123478⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨81, 463928, (some ⟨(-131988), (-282473), (-16615), 123478⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrr : Staircase := (.node (.node (.node (.node .empty ⟨133, 494451, (some ⟨(-45538), (-415993), (-89698), 229011⟩)⟩ .empty) ⟨147, 507160, (some ⟨(-14281), (-455616), (-114347), 260669⟩)⟩ .empty) ⟨164, 525124, (some ⟨27816, (-497131), (-146038), 295573⟩)⟩ (.node .empty ⟨184, 548662, (some ⟨76550, (-520831), (-178642), 319560⟩)⟩ .empty)) ⟨203, 583984, (some ⟨107771, (-483263), (-191964), 301748⟩)⟩ (.node (.node .empty ⟨222, 606221, (some ⟨95663, (-357528), (-159063), 213577⟩)⟩ .empty) ⟨279, 625304, (some ⟨(-11798), (-72288), (-22847), 0⟩)⟩ (.node .empty ⟨349, 644679, (some ⟨(-37864), (-71367), (-372), 0⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨121, 485009, (some ⟨(-70701), (-380155), (-68190), 199400⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨121, 485009, (some ⟨(-70701), (-380155), (-68190), 199400⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨50, 457178, (some ⟨(-151412), (-259134), 0, 103901⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨50, 457178, (some ⟨(-151412), (-259134), 0, 103901⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-11), 442936, (some ⟨(-123923), (-106393), (-15492), 0⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-11), 442936, (some ⟨(-123923), (-106393), (-15492), 0⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-67), 354127, (some ⟨59850, (-486250), (-287771), 398271⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-67), 354127, (some ⟨59850, (-486250), (-287771), 398271⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4llll : Staircase := (.node (.node (.node .empty ⟨(-466), (-89409), (some ⟨(-6193), (-23127), (-119583), 90620⟩)⟩ .empty) ⟨(-387), (-13211), (some ⟨(-106583), (-166863), 3308, 49754⟩)⟩ .empty) ⟨(-329), 6604, (some ⟨(-99176), (-195508), (-14189), 80776⟩)⟩ (.node .empty ⟨(-286), 35936, (some ⟨(-80057), (-235915), (-46952), 125365⟩)⟩ .empty))
private theorem g4llll_ok : g4llll.pass checker4 = true := by decide +kernel
def g4lllr : Staircase := (.node (.node (.node .empty ⟨(-231), 102817, (some ⟨(-15561), (-342130), (-148973), 249928⟩)⟩ .empty) ⟨(-214), 130073, (some ⟨8290, (-373764), (-191491), 295716⟩)⟩ .empty) ⟨(-201), 154299, (some ⟨18746, (-374158), (-216579), 312929⟩)⟩ (.node .empty ⟨(-190), 171939, (some ⟨12472, (-342010), (-219209), 297055⟩)⟩ .empty))
private theorem g4lllr_ok : g4lllr.pass checker4 = true := by decide +kernel
def g4lll : Staircase := .node g4llll ⟨(-255), 67335, (some ⟨(-48699), (-292445), (-96800), 189466⟩)⟩ g4lllr
private theorem g4lll_point : checker4 ⟨(-255), 67335, (some ⟨(-48699), (-292445), (-96800), 189466⟩)⟩ = true := by decide +kernel
private theorem g4lll_ok : g4lll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lll_point,g4llll_ok⟩,g4lllr_ok⟩
def g4llr : Staircase := (.node (.node (.node (.node .empty ⟨(-175), 199132, (some ⟨(-41478), (-213381), (-164514), 191029⟩)⟩ .empty) ⟨(-170), 205552, (some ⟨(-62995), (-184495), (-136452), 153356⟩)⟩ .empty) ⟨(-165), 214584, (some ⟨(-82176), (-151099), (-113726), 119452⟩)⟩ (.node .empty ⟨(-161), 220261, (some ⟨(-96813), (-136890), (-91937), 93488⟩)⟩ .empty)) ⟨(-158), 224215, (some ⟨(-104418), (-125732), (-81727), 79696⟩)⟩ (.node (.node .empty ⟨(-155), 228527, (some ⟨(-117003), (-111971), (-62419), 56462⟩)⟩ .empty) ⟨(-152), 233004, (some ⟨(-121855), (-107861), (-53774), 46541⟩)⟩ (.node .empty ⟨(-149), 235817, (some ⟨(-140474), (-70122), (-32226), 13876⟩)⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-182), 185520, (some ⟨(-5962), (-288111), (-204375), 258631⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-182), 185520, (some ⟨(-5962), (-288111), (-204375), 258631⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node (.node .empty ⟨(-145), 240180, (some ⟨(-147994), (-57058), (-22120), 0⟩)⟩ .empty) ⟨(-143), 242717, (some ⟨(-147756), (-55864), (-22623), 0⟩)⟩ .empty) ⟨(-141), 245013, (some ⟨(-147247), (-56922), (-22458), 0⟩)⟩ (.node .empty ⟨(-139), 247306, (some ⟨(-146739), (-57684), (-22383), 0⟩)⟩ .empty)) ⟨(-137), 249629, (some ⟨(-146165), (-58671), (-22246), 0⟩)⟩ (.node (.node .empty ⟨(-136), 250894, (some ⟨(-145797), (-59471), (-22092), 0⟩)⟩ .empty) ⟨(-135), 252203, (some ⟨(-145136), (-61828), (-21492), 0⟩)⟩ (.node .empty ⟨(-134), 253412, (some ⟨(-144974), (-61258), (-21735), 0⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node (.node .empty ⟨(-132), 255862, (some ⟨(-144120), (-62896), (-21426), 0⟩)⟩ .empty) ⟨(-131), 257064, (some ⟨(-143951), (-62331), (-21666), 0⟩)⟩ .empty) ⟨(-130), 258246, (some ⟨(-143793), (-61762), (-21904), 0⟩)⟩ (.node .empty ⟨(-129), 259421, (some ⟨(-143646), (-61191), (-22140), 0⟩)⟩ .empty)) ⟨(-128), 260655, (some ⟨(-143117), (-62333), (-21898), 0⟩)⟩ (.node (.node .empty ⟨(-127), 261844, (some ⟨(-142929), (-61929), (-22087), 0⟩)⟩ .empty) ⟨(-126), 263036, (some ⟨(-142621), (-62057), (-22127), 0⟩)⟩ (.node .empty ⟨(-125), 263620, (some ⟨(-143164), (-61436), (-21891), 0⟩)⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-133), 254608, (some ⟨(-144823), (-60685), (-21976), 0⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-133), 254608, (some ⟨(-144823), (-60685), (-21976), 0⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-147), 237883, (some ⟨(-148145), (-56698), (-22585), 489⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-147), 237883, (some ⟨(-148145), (-56698), (-22585), 489⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node (.node .empty ⟨(-123), 265963, (some ⟨(-148596), (-62143), (-17462), 0⟩)⟩ .empty) ⟨(-122), 267101, (some ⟨(-148543), (-62281), (-17352), 0⟩)⟩ .empty) ⟨(-121), 268242, (some ⟨(-148367), (-62034), (-17505), 0⟩)⟩ (.node .empty ⟨(-120), 269333, (some ⟨(-148689), (-67587), (-14668), 0⟩)⟩ .empty)) ⟨(-119), 270417, (some ⟨(-149415), (-67124), (-14243), 0⟩)⟩ (.node (.node .empty ⟨(-118), 271419, (some ⟨(-149780), (-69635), (-12736), 0⟩)⟩ .empty) ⟨(-117), 272471, (some ⟨(-149732), (-69245), (-12832), 0⟩)⟩ (.node .empty ⟨(-116), 273537, (some ⟨(-149905), (-69881), (-12306), 0⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node (.node .empty ⟨(-114), 275658, (some ⟨(-149765), (-70426), (-11933), 0⟩)⟩ .empty) ⟨(-113), 276703, (some ⟨(-152202), (-71675), (-9499), 0⟩)⟩ .empty) ⟨(-112), 277818, (some ⟨(-153424), (-81738), (-3946), 0⟩)⟩ (.node .empty ⟨(-111), 278793, (some ⟨(-153495), (-82013), (-3616), 0⟩)⟩ .empty)) ⟨(-110), 279769, (some ⟨(-153720), (-82408), (-3121), 0⟩)⟩ (.node (.node .empty ⟨(-109), 280717, (some ⟨(-153942), (-82739), (-2658), 0⟩)⟩ .empty) ⟨(-108), 281647, (some ⟨(-154214), (-83067), (-2161), 0⟩)⟩ (.node .empty ⟨(-107), 282559, (some ⟨(-156914), (-83222), 0, 0⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-115), 274582, (some ⟨(-149812), (-69503), (-12430), 0⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-115), 274582, (some ⟨(-149812), (-69503), (-12430), 0⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node (.node .empty ⟨(-105), 284269, (some ⟨(-156250), (-83695), 0, 0⟩)⟩ .empty) ⟨(-104), 285131, (some ⟨(-155677), (-84293), 0, 0⟩)⟩ .empty) ⟨(-103), 285943, (some ⟨(-155573), (-84177), 0, 0⟩)⟩ (.node .empty ⟨(-102), 286790, (some ⟨(-154852), (-84978), 0, 0⟩)⟩ .empty)) ⟨(-100), 288425, (some ⟨(-153577), (-86279), 0, 0⟩)⟩ (.node (.node .empty ⟨(-98), 289997, (some ⟨(-152694), (-86973), 0, 0⟩)⟩ .empty) ⟨(-81), 292249, (some ⟨(-159000), (-239072), 8026, 86748⟩)⟩ (.node .empty ⟨(-53), 298217, (some ⟨(-152772), (-261389), (-1186), 106681⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node (.node .empty ⟨8, 340135, (some ⟨(-96353), (-325659), (-58175), 170342⟩)⟩ .empty) ⟨35, 370826, (some ⟨(-45619), (-399025), (-106243), 233960⟩)⟩ .empty) ⟨59, 411473, (some ⟨4327, (-441555), (-149560), 275996⟩)⟩ (.node .empty ⟨80, 445201, (some ⟨40453, (-442518), (-176507), 286587⟩)⟩ .empty)) ⟨101, 476891, (some ⟨45694, (-363101), (-169096), 236282⟩)⟩ (.node (.node .empty ⟨126, 503797, (some ⟨(-9723), (-191653), (-89882), 95602⟩)⟩ .empty) ⟨183, 534769, (some ⟨(-58596), (-80777), (-15013), 0⟩)⟩ (.node .empty ⟨220, 558700, (some ⟨(-77179), (-117953), 3418, 22382⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-22), 315857, (some ⟨(-137346), (-272408), (-18683), 122486⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-22), 315857, (some ⟨(-137346), (-272408), (-18683), 122486⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-106), 283444, (some ⟨(-156352), (-83821), 0, 0⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-106), 283444, (some ⟨(-156352), (-83821), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-124), 264801, (some ⟨(-147814), (-61147), (-18561), 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-124), 264801, (some ⟨(-147814), (-61147), (-18561), 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box015
