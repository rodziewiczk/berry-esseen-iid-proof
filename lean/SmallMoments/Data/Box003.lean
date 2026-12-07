module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box003
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨1250,2500,10000,11000⟩
def d : ℤ := 208
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1lllll : Staircase := (.node (.node (.node (.node .empty ⟨(-711), (-41209), (some ⟨3820, (-61124), (-3827), 0⟩)⟩ .empty) ⟨(-649), (-41197), (some ⟨4550, (-60647), (-4611), 0⟩)⟩ .empty) ⟨(-622), (-40795), (some ⟨7841, (-59306), (-8321), 630⟩)⟩ (.node .empty ⟨(-609), (-40452), (some ⟨8498, (-63700), (-9046), 3801⟩)⟩ .empty)) ⟨(-604), (-40306), (some ⟨8760, (-65659), (-9324), 5177⟩)⟩ (.node (.node .empty ⟨(-600), (-40193), (some ⟨8977, (-67284), (-9555), 6320⟩)⟩ .empty) ⟨(-596), (-40062), (some ⟨9201, (-68965), (-9793), 7501⟩)⟩ (.node .empty ⟨(-592), (-39945), (some ⟨9461, (-70281), (-10102), 8525⟩)⟩ .empty)))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node (.node .empty ⟨(-576), (-39398), (some ⟨10503, (-77333), (-11249), 13600⟩)⟩ .empty) ⟨(-571), (-39210), (some ⟨10850, (-79887), (-11621), 15402⟩)⟩ .empty) ⟨(-566), (-39011), (some ⟨11213, (-82557), (-12009), 17286⟩)⟩ (.node .empty ⟨(-557), (-38640), (some ⟨12033, (-87053), (-12903), 20545⟩)⟩ .empty)) ⟨(-543), (-37979), (some ⟨13277, (-95230), (-14281), 26459⟩)⟩ (.node (.node .empty ⟨(-528), (-37197), (some ⟨14802, (-105258), (-15972), 33713⟩)⟩ .empty) ⟨(-513), (-36277), (some ⟨16566, (-116802), (-17931), 42074⟩)⟩ (.node .empty ⟨(-499), (-35283), (some ⟨18503, (-128288), (-20155), 50619⟩)⟩ .empty)))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-585), (-39708), (some ⟨9887, (-73445), (-10556), 10753⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-585), (-39708), (some ⟨9887, (-73445), (-10556), 10753⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node (.node .empty ⟨(-481), (-33773), (some ⟨21394, (-147102), (-23379), 64271⟩)⟩ .empty) ⟨(-474), (-33094), (some ⟨22698, (-154790), (-24882), 70004⟩)⟩ .empty) ⟨(-467), (-32364), (some ⟨24105, (-163048), (-26510), 76172⟩)⟩ (.node .empty ⟨(-459), (-31468), (some ⟨25850, (-173444), (-28521), 83907⟩)⟩ .empty)) ⟨(-451), (-30467), (some ⟨27762, (-184783), (-30730), 92356⟩)⟩ (.node (.node .empty ⟨(-444), (-29522), (some ⟨29592, (-195399), (-32861), 100320⟩)⟩ .empty) ⟨(-437), (-28486), (some ⟨31580, (-206882), (-35184), 108948⟩)⟩ (.node .empty ⟨(-431), (-27523), (some ⟨33425, (-217265), (-37362), 116815⟩)⟩ .empty)))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-417), (-24965), (some ⟨38305, (-245150), (-43098), 137850⟩)⟩ .empty) ⟨(-410), (-23498), (some ⟨41094, (-260992), (-46390), 149830⟩)⟩ (.node .empty ⟨(-402), (-21641), (some ⟨44890, (-278722), (-50917), 163596⟩)⟩ .empty)) ⟨(-395), (-19838), (some ⟨48316, (-297771), (-54985), 178071⟩)⟩ (.node (.node .empty ⟨(-389), (-18143), (some ⟨51475, (-312612), (-58977), 190040⟩)⟩ .empty) ⟨(-383), (-16291), (some ⟨54953, (-331313), (-63176), 204426⟩)⟩ (.node .empty ⟨(-377), (-14269), (some ⟨58748, (-351644), (-67768), 220087⟩)⟩ .empty)))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-424), (-26299), (some ⟨35757, (-230613), (-40099), 126877⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-424), (-26299), (some ⟨35757, (-230613), (-40099), 126877⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-489), (-34480), (some ⟨20023, (-138827), (-21811), 58143⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-489), (-34480), (some ⟨20023, (-138827), (-21811), 58143⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node (.node .empty ⟨(-368), (-10863), (some ⟨64950, (-380551), (-75698), 243543⟩)⟩ .empty) ⟨(-364), (-9191), (some ⟨68009, (-395690), (-79536), 255563⟩)⟩ .empty) ⟨(-359), (-6943), (some ⟨71987, (-413062), (-84776), 270068⟩)⟩ (.node .empty ⟨(-354), (-4503), (some ⟨76422, (-435500), (-90315), 287759⟩)⟩ .empty)) ⟨(-349), (-1859), (some ⟨81491, (-455033), (-96805), 304022⟩)⟩ (.node (.node .empty ⟨(-344), 1017, (some ⟨86696, (-480876), (-103353), 324513⟩)⟩ .empty) ⟨(-339), 4150, (some ⟨92082, (-504030), (-110559), 344021⟩)⟩ (.node .empty ⟨(-334), 7568, (some ⟨97889, (-528857), (-118379), 365024⟩)⟩ .empty)))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-324), 15382, (some ⟨110536, (-578396), (-136134), 408805⟩)⟩ .empty) ⟨(-319), 19855, (some ⟨117367, (-602775), (-146161), 431479⟩)⟩ (.node .empty ⟨(-314), 24761, (some ⟨125216, (-635244), (-157109), 459601⟩)⟩ .empty)) ⟨(-309), 30149, (some ⟨132549, (-656434), (-168853), 481971⟩)⟩ (.node (.node .empty ⟨(-304), 36080, (some ⟨140997, (-686014), (-181705), 510127⟩)⟩ .empty) ⟨(-299), 42607, (some ⟨150100, (-717718), (-195711), 540523⟩)⟩ (.node .empty ⟨(-294), 49807, (some ⟨159048, (-743413), (-210691), 568373⟩)⟩ .empty)))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-329), 11300, (some ⟨103804, (-550089), (-126908), 384578⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-329), 11300, (some ⟨103804, (-550089), (-126908), 384578⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-284), 66513, (some ⟨177268, (-780362), (-244199), 618192⟩)⟩ .empty) ⟨(-279), 76195, (some ⟨186619, (-800346), (-262585), 645944⟩)⟩ .empty) ⟨(-274), 86888, (some ⟨195063, (-811460), (-281714), 669430⟩)⟩ (.node .empty ⟨(-269), 98687, (some ⟨202963, (-811853), (-301939), 687019⟩)⟩ .empty)) ⟨(-264), 111694, (some ⟨210003, (-812657), (-322730), 706446⟩)⟩ (.node (.node .empty ⟨(-260), 123031, (some ⟨213161, (-798875), (-338782), 713540⟩)⟩ .empty) ⟨(-256), 135243, (some ⟨214138, (-774620), (-354205), 714396⟩)⟩ (.node .empty ⟨(-252), 148369, (some ⟨212672, (-740343), (-368724), 709072⟩)⟩ .empty)))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-246), 169809, (some ⟨206800, (-674738), (-389246), 691801⟩)⟩ .empty) ⟨(-243), 181322, (some ⟨199921, (-630054), (-397148), 675181⟩)⟩ (.node .empty ⟨(-240), 193350, (some ⟨189165, (-570235), (-402420), 647523⟩)⟩ .empty)) ⟨(-237), 205873, (some ⟨177510, (-514590), (-407122), 622548⟩)⟩ (.node (.node .empty ⟨(-235), 214480, (some ⟨166484, (-467954), (-407785), 598663⟩)⟩ .empty) ⟨(-233), 223282, (some ⟨155446, (-424035), (-408423), 576354⟩)⟩ (.node .empty ⟨(-231), 232261, (some ⟨142977, (-376445), (-407881), 550768⟩)⟩ .empty)))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-249), 158824, (some ⟨210641, (-712412), (-379416), 703814⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-249), 158824, (some ⟨210641, (-712412), (-379416), 703814⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-289), 57747, (some ⟨168318, (-761088), (-227124), 592068⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-289), 57747, (some ⟨168318, (-761088), (-227124), 592068⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-372), (-12436), (some ⟨62067, (-366243), (-72088), 232200⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-372), (-12436), (some ⟨62067, (-366243), (-72088), 232200⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node (.node .empty ⟨(-227), 250675, (some ⟨110323, (-268388), (-400213), 487949⟩)⟩ .empty) ⟨(-225), 260067, (some ⟨92679, (-216598), (-395044), 457009⟩)⟩ .empty) ⟨(-223), 269550, (some ⟨73539, (-164033), (-388383), 424384⟩)⟩ (.node .empty ⟨(-221), 279099, (some ⟨52494, (-111132), (-379812), 390227⟩)⟩ .empty)) ⟨(-219), 288694, (some ⟨30428, (-60565), (-370026), 356513⟩)⟩ (.node (.node .empty ⟨(-218), 293506, (some ⟨20722, (-40094), (-366215), 343276⟩)⟩ .empty) ⟨(-217), 298330, (some ⟨11274, (-21079), (-362571), 330971⟩)⟩ (.node .empty ⟨(-216), 303177, (some ⟨3516, (-6333), (-360424), 322233⟩)⟩ .empty)))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-214), 313041, (some ⟨0, 0, (-367290), 326320⟩)⟩ .empty) ⟨(-213), 318108, (some ⟨0, 0, (-372487), 331517⟩)⟩ (.node .empty ⟨(-212), 323272, (some ⟨0, 0, (-377783), 336813⟩)⟩ .empty)) ⟨(-211), 328534, (some ⟨0, 0, (-383180), 342210⟩)⟩ (.node (.node .empty ⟨(-210), 333896, (some ⟨0, 0, (-388680), 347710⟩)⟩ .empty) ⟨(-209), 339362, (some ⟨0, 0, (-394286), 353316⟩)⟩ (.node .empty ⟨(-208), 344933, (some ⟨0, 0, (-400000), 359030⟩)⟩ .empty)))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-215), 308068, (some ⟨0, 0, (-362188), 321218⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-215), 308068, (some ⟨0, 0, (-362188), 321218⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-206), 356403, (some ⟨0, 0, (-411764), 370794⟩)⟩ .empty) ⟨(-205), 360898, (some ⟨(-365981), 180389, (-40970), 0⟩)⟩ .empty) ⟨(-204), 363244, (some ⟨(-368297), 180674, (-40970), 0⟩)⟩ (.node .empty ⟨(-203), 365598, (some ⟨(-370614), 180957, (-40970), 0⟩)⟩ .empty)) ⟨(-202), 367960, (some ⟨(-372930), 181237, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-201), 370331, (some ⟨(-375246), 181514, (-40970), 0⟩)⟩ .empty) ⟨(-200), 372710, (some ⟨(-377562), 181789, (-40970), 0⟩)⟩ (.node .empty ⟨(-199), 375097, (some ⟨(-379838), 181624, (-40970), 0⟩)⟩ .empty)))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-197), 380743, none⟩ .empty) ⟨(-196), 382772, none⟩ (.node .empty ⟨(-195), 384810, none⟩ .empty)) ⟨(-194), 386857, none⟩ (.node (.node .empty ⟨(-193), 388914, none⟩ .empty) ⟨(-192), 390979, none⟩ (.node .empty ⟨(-191), 393054, none⟩ .empty)))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-198), 378723, none⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-198), 378723, none⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-207), 350613, (some ⟨0, 0, (-405825), 364855⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-207), 350613, (some ⟨0, 0, (-405825), 364855⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node (.node .empty ⟨(-189), 397230, none⟩ .empty) ⟨(-188), 398705, (some ⟨(-436753), 129533, 0, 0⟩)⟩ .empty) ⟨(-187), 400747, (some ⟨(-438388), 128545, 0, 0⟩)⟩ (.node .empty ⟨(-186), 402795, (some ⟨(-440146), 128189, 0, 0⟩)⟩ .empty)) ⟨(-185), 404847, (some ⟨(-441749), 127196, 0, 0⟩)⟩ (.node (.node .empty ⟨(-184), 406905, (some ⟨(-443487), 126834, 0, 0⟩)⟩ .empty) ⟨(-183), 408688, (some ⟨(-474058), 68715, 40970, 0⟩)⟩ (.node .empty ⟨(-182), 410303, (some ⟨(-475002), 66926, 40970, 0⟩)⟩ .empty)))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-180), 413536, (some ⟨(-477039), 64173, 40970, 0⟩)⟩ .empty) ⟨(-179), 415155, (some ⟨(-477900), 62378, 40970, 0⟩)⟩ (.node .empty ⟨(-178), 416774, (some ⟨(-478991), 61408, 40970, 0⟩)⟩ .empty)) ⟨(-177), 418154, (some ⟨(-490373), 0, 59636, 18666⟩)⟩ (.node (.node .empty ⟨(-176), 419245, (some ⟨(-507451), (-126863), 92222, 61824⟩)⟩ .empty) ⟨(-175), 420129, (some ⟨(-508416), (-127104), 92397, 62019⟩)⟩ (.node .empty ⟨(-174), 420784, (some ⟨(-515961), (-200919), 108213, 89981⟩)⟩ .empty)))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-181), 411918, (some ⟨(-476147), 65965, 40970, 0⟩)⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-181), 411918, (some ⟨(-476147), 65965, 40970, 0⟩)⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-172), 422022, (some ⟨(-517884), (-227160), 112192, 100606⟩)⟩ .empty) ⟨(-171), 422559, (some ⟨(-519250), (-248755), 115392, 109983⟩)⟩ .empty) ⟨(-169), 423485, (some ⟨(-520027), (-284749), 119360, 125773⟩)⟩ (.node .empty ⟨(-167), 424259, (some ⟨(-520747), (-314360), 122301, 139765⟩)⟩ .empty)) ⟨(-165), 424922, (some ⟨(-520924), (-339270), 124232, 151975⟩)⟩ (.node (.node .empty ⟨(-162), 425766, (some ⟨(-520603), (-370071), 125926, 167636⟩)⟩ .empty) ⟨(-159), 426478, (some ⟨(-518897), (-394152), 126007, 179815⟩)⟩ (.node .empty ⟨(-156), 427088, (some ⟨(-517967), (-415406), 126278, 191326⟩)⟩ .empty)))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-149), 428272, (some ⟨(-514510), (-453165), 125079, 212004⟩)⟩ .empty) ⟨(-144), 428982, (some ⟨(-512688), (-475602), 124270, 225027⟩)⟩ (.node .empty ⟨(-139), 429621, (some ⟨(-511025), (-494181), 123348, 236025⟩)⟩ .empty)) ⟨(-133), 430327, (some ⟨(-507838), (-513343), 121236, 247104⟩)⟩ (.node (.node .empty ⟨(-126), 431096, (some ⟨(-505662), (-533606), 119713, 259509⟩)⟩ .empty) ⟨(-119), 431832, (some ⟨(-502178), (-551846), 117147, 270397⟩)⟩ (.node .empty ⟨(-112), 432556, (some ⟨(-499990), (-569688), 115427, 281616⟩)⟩ .empty)))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-153), 427630, (some ⟨(-515920), (-432438), 125472, 200264⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-153), 427630, (some ⟨(-515920), (-432438), 125472, 200264⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-173), 421423, (some ⟨(-516779), (-202934), 108670, 90867⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-173), 421423, (some ⟨(-516779), (-202934), 108670, 90867⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-190), 395138, none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-190), 395138, none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-229), 241399, (some ⟨128729, (-327533), (-405840), 523721⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-229), 241399, (some ⟨128729, (-327533), (-405840), 523721⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node (.node .empty ⟨(-98), 434016, (some ⟨(-494582), (-601827), 111118, 301537⟩)⟩ .empty) ⟨(-91), 434771, (some ⟨(-492312), (-618868), 109189, 312479⟩)⟩ .empty) ⟨(-85), 435440, (some ⟨(-489378), (-631186), 106865, 319835⟩)⟩ (.node .empty ⟨(-79), 436134, (some ⟨(-487481), (-645762), 105223, 329181⟩)⟩ .empty)) ⟨(-73), 436859, (some ⟨(-485394), (-661143), 103395, 339121⟩)⟩ (.node (.node .empty ⟨(-67), 437620, (some ⟨(-483099), (-677409), 101359, 349714⟩)⟩ .empty) ⟨(-60), 438558, (some ⟨(-479397), (-694446), 98324, 360176⟩)⟩ (.node .empty ⟨(-54), 439412, (some ⟨(-475673), (-710128), 95247, 369890⟩)⟩ .empty)))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node (.node .empty ⟨(-42), 441287, (some ⟨(-470764), (-747056), 90876, 393684⟩)⟩ .empty) ⟨(-37), 442146, (some ⟨(-467019), (-762224), 87773, 403079⟩)⟩ .empty) ⟨(-32), 443056, (some ⟨(-463057), (-778331), 84471, 413120⟩)⟩ (.node .empty ⟨(-27), 444024, (some ⟨(-460615), (-796848), 82298, 424999⟩)⟩ .empty)) ⟨(-22), 445056, (some ⟨(-457983), (-816651), 79952, 437722⟩)⟩ (.node (.node .empty ⟨(-17), 446161, (some ⟨(-453806), (-835449), 76509, 449288⟩)⟩ .empty) ⟨(-12), 447345, (some ⟨(-449371), (-855639), 72841, 461757⟩)⟩ (.node .empty ⟨(-7), 448621, (some ⟨(-445989), (-880053), 69811, 477500⟩)⟩ .empty)))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-48), 440319, (some ⟨(-473326), (-727959), 93163, 381358⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-48), 440319, (some ⟨(-473326), (-727959), 93163, 381358⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node (.node .empty ⟨1, 450875, (some ⟨(-437580), (-917061), 62965, 500062⟩)⟩ .empty) ⟨5, 452115, (some ⟨(-434077), (-940921), 59803, 515559⟩)⟩ .empty) ⟨9, 453432, (some ⟨(-428944), (-963262), 55508, 529549⟩)⟩ (.node .empty ⟨12, 454472, (some ⟨(-425092), (-979298), 52464, 539083⟩)⟩ .empty)) ⟨15, 455560, (some ⟨(-422495), (-999308), 50211, 551718⟩)⟩ (.node (.node .empty ⟨18, 456696, (some ⟨(-417622), (-1017995), 46139, 563465⟩)⟩ .empty) ⟨20, 457478, (some ⟨(-414323), (-1028962), 43596, 569791⟩)⟩ (.node .empty ⟨22, 458283, (some ⟨(-412353), (-1043731), 41888, 579121⟩)⟩ .empty)))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨26, 459962, (some ⟨(-405993), (-1072107), 36528, 597048⟩)⟩ .empty) ⟨28, 460836, (some ⟨(-403814), (-1088152), 34637, 607196⟩)⟩ (.node .empty ⟨30, 461733, (some ⟨(-400162), (-1100807), 31811, 614576⟩)⟩ .empty)) ⟨32, 462656, (some ⟨(-397846), (-1117707), 29806, 625258⟩)⟩ (.node (.node .empty ⟨34, 463606, (some ⟨(-394050), (-1131070), 26869, 633076⟩)⟩ .empty) ⟨36, 464579, (some ⟨(-389222), (-1146040), 22837, 642614⟩)⟩ (.node .empty ⟨38, 465578, (some ⟨(-386659), (-1164270), 20618, 654143⟩)⟩ .empty)))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨24, 459111, (some ⟨(-409504), (-1060121), 39243, 590077⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨24, 459111, (some ⟨(-409504), (-1060121), 39243, 590077⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-3), 449712, (some ⟨(-441598), (-898458), 66169, 488919⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-3), 449712, (some ⟨(-441598), (-898458), 66169, 488919⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node (.node .empty ⟨44, 468742, (some ⟨(-374611), (-1214504), 10708, 685412⟩)⟩ .empty) ⟨47, 470423, (some ⟨(-370202), (-1245075), 6895, 704757⟩)⟩ .empty) ⟨50, 472169, (some ⟨(-362749), (-1267245), 1244, 717480⟩)⟩ (.node .empty ⟨53, 474004, (some ⟨(-360865), (-1299327), 0, 736251⟩)⟩ .empty)) ⟨56, 475979, (some ⟨(-360233), (-1332514), 0, 754956⟩)⟩ (.node (.node .empty ⟨59, 478105, (some ⟨(-359882), (-1370082), 0, 776848⟩)⟩ .empty) ⟨62, 480391, (some ⟨(-358879), (-1402834), 0, 794300⟩)⟩ (.node .empty ⟨65, 482850, (some ⟨(-357887), (-1437145), 0, 812596⟩)⟩ .empty)))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨71, 488316, (some ⟨(-356596), (-1518589), 0, 858183⟩)⟩ .empty) ⟨74, 491348, (some ⟨(-355630), (-1558392), 0, 879469⟩)⟩ (.node .empty ⟨77, 494596, (some ⟨(-355332), (-1608677), 0, 908588⟩)⟩ .empty)) ⟨80, 498072, (some ⟨(-354223), (-1653240), (-168), 932651⟩)⟩ (.node (.node .empty ⟨83, 501734, (some ⟨(-345045), (-1689555), (-6873), 952856⟩)⟩ .empty) ⟨86, 505554, (some ⟨(-333822), (-1729094), (-15465), 976151⟩)⟩ (.node .empty ⟨89, 509534, (some ⟨(-322251), (-1759646), (-23621), 991953⟩)⟩ .empty)))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨68, 485486, (some ⟨(-357553), (-1480442), 0, 837736⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨68, 485486, (some ⟨(-357553), (-1480442), 0, 837736⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node (.node .empty ⟨95, 518012, (some ⟨(-299796), (-1832139), (-39545), 1031241⟩)⟩ .empty) ⟨98, 522523, (some ⟨(-288845), (-1874751), (-47395), 1055109⟩)⟩ .empty) ⟨101, 527229, (some ⟨(-275892), (-1909310), (-56341), 1073220⟩)⟩ (.node .empty ⟨104, 532130, (some ⟨(-262568), (-1944809), (-65488), 1091870⟩)⟩ .empty)) ⟨107, 537240, (some ⟨(-248866), (-1981311), (-74840), 1111102⟩)⟩ (.node (.node .empty ⟨110, 542559, (some ⟨(-232555), (-2021080), (-86571), 1133794⟩)⟩ .empty) ⟨113, 548100, (some ⟨(-216551), (-2048918), (-97047), 1147002⟩)⟩ (.node .empty ⟨116, 553865, (some ⟨(-201586), (-2088296), (-107089), 1167941⟩)⟩ .empty)))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨121, 563989, (some ⟨(-173084), (-2133316), (-125293), 1188901⟩)⟩ .empty) ⟨123, 568223, (some ⟨(-159950), (-2163388), (-134746), 1206834⟩)⟩ (.node .empty ⟨125, 572561, (some ⟨(-146680), (-2167924), (-142640), 1206331⟩)⟩ .empty)) ⟨127, 577008, (some ⟨(-134489), (-2184272), (-150176), 1213667⟩)⟩ (.node (.node .empty ⟨129, 581561, (some ⟨(-122161), (-2200749), (-157748), 1221096⟩)⟩ .empty) ⟨131, 586223, (some ⟨(-108707), (-2205250), (-165532), 1220740⟩)⟩ (.node .empty ⟨133, 590991, (some ⟨(-96162), (-2221892), (-173121), 1228336⟩)⟩ .empty)))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨119, 559861, (some ⟨(-184855), (-2117426), (-117877), 1181931⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨119, 559861, (some ⟨(-184855), (-2117426), (-117877), 1181931⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨92, 513684, (some ⟨(-312032), (-1799672), (-31009), 1014337⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨92, 513684, (some ⟨(-312032), (-1799672), (-31009), 1014337⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨41, 467129, (some ⟨(-381255), (-1188243), 16312, 668667⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨41, 467129, (some ⟨(-381255), (-1188243), 16312, 668667⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node (.node .empty ⟨137, 600842, (some ⟨(-69028), (-2230779), (-188443), 1227867⟩)⟩ .empty) ⟨139, 605921, (some ⟨(-55432), (-2235163), (-195999), 1227709⟩)⟩ .empty) ⟨141, 611098, (some ⟨(-41152), (-2227170), (-203384), 1219736⟩)⟩ (.node .empty ⟨143, 616370, (some ⟨(-27586), (-2231440), (-210751), 1219680⟩)⟩ .empty)) ⟨145, 621731, (some ⟨(-12958), (-2211183), (-217612), 1204209⟩)⟩ (.node (.node .empty ⟨147, 627178, (some ⟨957, (-2203192), (-224467), 1196646⟩)⟩ .empty) ⟨149, 632702, (some ⟨17808, (-2185551), (-233471), 1185015⟩)⟩ (.node .empty ⟨150, 635491, (some ⟨24787, (-2175642), (-236543), 1177667⟩)⟩ .empty)))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨152, 641116, (some ⟨38549, (-2156018), (-242492), 1163233⟩)⟩ .empty) ⟨153, 643952, (some ⟨45332, (-2146302), (-245371), 1156143⟩)⟩ (.node .empty ⟨154, 646800, (some ⟨52221, (-2125199), (-247711), 1142053⟩)⟩ .empty)) ⟨155, 649658, (some ⟨58844, (-2115665), (-250445), 1135175⟩)⟩ (.node (.node .empty ⟨156, 652528, (some ⟨65501, (-2095016), (-252597), 1121499⟩)⟩ .empty) ⟨157, 655406, (some ⟨72027, (-2074676), (-254647), 1108085⟩)⟩ (.node .empty ⟨158, 658290, (some ⟨78424, (-2054637), (-256600), 1094928⟩)⟩ .empty)))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨151, 638296, (some ⟨31700, (-2165808), (-239549), 1170415⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨151, 638296, (some ⟨31700, (-2165808), (-239549), 1170415⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node (.node .empty ⟨160, 664073, (some ⟨90846, (-2015441), (-260227), 1069353⟩)⟩ .empty) ⟨161, 666967, (some ⟨96798, (-1986011), (-261286), 1050695⟩)⟩ .empty) ⟨162, 669860, (some ⟨105063, (-1959215), (-264697), 1035498⟩)⟩ (.node .empty ⟨163, 672750, (some ⟨110784, (-1940873), (-266165), 1023708⟩)⟩ .empty)) ⟨164, 675637, (some ⟨116213, (-1913127), (-266880), 1006306⟩)⟩ (.node (.node .empty ⟨165, 678513, (some ⟨121480, (-1885985), (-267496), 989351⟩)⟩ .empty) ⟨166, 681381, (some ⟨126352, (-1850275), (-267321), 967343⟩)⟩ (.node .empty ⟨167, 684237, (some ⟨131020, (-1815618), (-267041), 946074⟩)⟩ .empty)))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨169, 689903, (some ⟨139784, (-1749293), (-266200), 905620⟩)⟩ .empty) ⟨170, 692706, (some ⟨143569, (-1709465), (-264936), 881593⟩)⟩ (.node .empty ⟨171, 695488, (some ⟨147147, (-1671036), (-263594), 858509⟩)⟩ .empty)) ⟨172, 698240, (some ⟨150530, (-1633960), (-262181), 836332⟩)⟩ (.node (.node .empty ⟨173, 700966, (some ⟨153729, (-1598153), (-260706), 815002⟩)⟩ .empty) ⟨174, 703660, (some ⟨155975, (-1549677), (-257764), 786375⟩)⟩ (.node .empty ⟨175, 706317, (some ⟨158410, (-1510074), (-255493), 763056⟩)⟩ .empty)))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨168, 687078, (some ⟨135495, (-1781971), (-266665), 925510⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨168, 687078, (some ⟨135495, (-1781971), (-266665), 925510⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨159, 661180, (some ⟨84696, (-2034894), (-258459), 1082019⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨159, 661180, (some ⟨84696, (-2034894), (-258459), 1082019⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node (.node .empty ⟨177, 711514, (some ⟨161522, (-1417332), (-248829), 708930⟩)⟩ .empty) ⟨178, 714048, (some ⟨162607, (-1371432), (-245179), 682341⟩)⟩ .empty) ⟨179, 716531, (some ⟨163114, (-1322442), (-240913), 654117⟩)⟩ (.node .empty ⟨180, 718962, (some ⟨163474, (-1276143), (-236711), 627572⟩)⟩ .empty)) ⟨181, 721341, (some ⟨163284, (-1227553), (-231967), 599860⟩)⟩ (.node (.node .empty ⟨182, 723656, (some ⟨162157, (-1172862), (-226147), 568843⟩)⟩ .empty) ⟨183, 725912, (some ⟨162476, (-1122892), (-222033), 541821⟩)⟩ (.node .empty ⟨184, 728103, (some ⟨160745, (-1071407), (-215975), 512891⟩)⟩ .empty)))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨186, 732272, (some ⟨155683, (-965670), (-202532), 453979⟩)⟩ .empty) ⟨187, 734246, (some ⟨152467, (-912774), (-195321), 424763⟩)⟩ (.node .empty ⟨188, 736141, (some ⟨148991, (-861528), (-188045), 396628⟩)⟩ .empty)) ⟨189, 737956, (some ⟨144639, (-807163), (-179926), 366958⟩)⟩ (.node (.node .empty ⟨190, 739686, (some ⟨140916, (-754103), (-172607), 339014⟩)⟩ .empty) ⟨191, 741328, (some ⟨135758, (-701762), (-164051), 310771⟩)⟩ (.node .empty ⟨192, 742894, (some ⟨129827, (-647783), (-154826), 281840⟩)⟩ .empty)))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨185, 730223, (some ⟨158592, (-1019947), (-209620), 484137⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨185, 730223, (some ⟨158592, (-1019947), (-209620), 484137⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node (.node .empty ⟨194, 745710, (some ⟨117386, (-546512), (-136478), 228161⟩)⟩ .empty) ⟨195, 746983, (some ⟨110254, (-495409), (-126626), 201380⟩)⟩ .empty) ⟨196, 748158, (some ⟨102912, (-446371), (-116788), 175896⟩)⟩ (.node .empty ⟨197, 749236, (some ⟨95225, (-398590), (-106808), 151281⟩)⟩ .empty)) ⟨198, 750223, (some ⟨87185, (-352031), (-96679), 127515⟩)⟩ (.node (.node .empty ⟨199, 751094, (some ⟨78892, (-307158), (-86508), 104836⟩)⟩ .empty) ⟨200, 751889, (some ⟨70414, (-264240), (-76369), 83371⟩)⟩ (.node .empty ⟨201, 752581, (some ⟨62249, (-224081), (-66770), 63786⟩)⟩ .empty)))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨203, 753721, (some ⟨57383, (-198010), (-60284), 51121⟩)⟩ .empty) ⟨205, 754871, (some ⟨59429, (-199289), (-61184), 52191⟩)⟩ (.node .empty ⟨208, 755660, (some ⟨27118, (-86374), (-27139), 0⟩)⟩ .empty)) ⟨211, 756393, (some ⟨28057, (-85108), (-27370), 1⟩)⟩ (.node (.node .empty ⟨214, 757108, (some ⟨28954, (-83842), (-27599), 0⟩)⟩ .empty) ⟨217, 757803, (some ⟨29808, (-82579), (-27828), 1⟩)⟩ (.node .empty ⟨1699, 758791, (some ⟨3820, (-61124), (-3827), 0⟩)⟩ .empty)))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨202, 753150, (some ⟨56509, (-197429), (-59980), 50738⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨202, 753150, (some ⟨56509, (-197429), (-59980), 50738⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨193, 744355, (some ⟨123833, (-596891), (-145791), 254766⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨193, 744355, (some ⟨123833, (-596891), (-145791), 254766⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨176, 708937, (some ⟨160263, (-1465698), (-252503), 737080⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨176, 708937, (some ⟨160263, (-1465698), (-252503), 737080⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨135, 595864, (some ⟨(-82604), (-2226355), (-180817), 1228076⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨135, 595864, (some ⟨(-82604), (-2226355), (-180817), 1228076⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-105), 433280, (some ⟨(-497947), (-586394), 113768, 292171⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-105), 433280, (some ⟨(-497947), (-586394), 113768, 292171⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2llllll : Staircase := (.node (.node (.node .empty ⟨(-1066), (-82418), (some ⟨3820, (-61124), (-3827), 0⟩)⟩ .empty) ⟨(-866), (-82406), (some ⟨3820, (-61124), (-3827), 0⟩)⟩ .empty) ⟨(-776), (-81289), (some ⟨4012, (-59211), (-5081), 0⟩)⟩ (.node .empty ⟨(-736), (-79878), (some ⟨3711, (-57960), (-5776), 0⟩)⟩ .empty))
private theorem g2llllll_ok : g2llllll.pass checker2 = true := by decide +kernel
def g2lllllr : Staircase := (.node (.node (.node .empty ⟨(-679), (-76360), (some ⟨8146, (-61829), (-13322), 6984⟩)⟩ .empty) ⟨(-664), (-75210), (some ⟨8856, (-70499), (-14881), 13515⟩)⟩ .empty) ⟨(-651), (-73830), (some ⟨9648, (-75712), (-16783), 18309⟩)⟩ (.node .empty ⟨(-636), (-71714), (some ⟨10662, (-84600), (-19155), 25701⟩)⟩ .empty))
private theorem g2lllllr_ok : g2lllllr.pass checker2 = true := by decide +kernel
def g2lllll : Staircase := .node g2llllll ⟨(-705), (-78371), (some ⟨6995, (-54057), (-10643), 0⟩)⟩ g2lllllr
private theorem g2lllll_point : checker2 ⟨(-705), (-78371), (some ⟨6995, (-54057), (-10643), 0⟩)⟩ = true := by decide +kernel
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllll_point,g2llllll_ok⟩,g2lllllr_ok⟩
def g2llllrl : Staircase := (.node (.node (.node .empty ⟨(-604), (-66217), (some ⟨13573, (-104601), (-26209), 43768⟩)⟩ .empty) ⟨(-589), (-62693), (some ⟨15219, (-114972), (-30586), 53868⟩)⟩ .empty) ⟨(-573), (-57904), (some ⟨17293, (-128576), (-36185), 66998⟩)⟩ (.node .empty ⟨(-555), (-52061), (some ⟨20085, (-143344), (-44211), 82896⟩)⟩ .empty))
private theorem g2llllrl_ok : g2llllrl.pass checker2 = true := by decide +kernel
def g2llllrr : Staircase := (.node (.node (.node .empty ⟨(-529), (-40140), (some ⟨24345, (-163717), (-59392), 109028⟩)⟩ .empty) ⟨(-519), (-33981), (some ⟨26183, (-172845), (-66680), 121241⟩)⟩ .empty) ⟨(-510), (-27750), (some ⟨27509, (-177113), (-73981), 130722⟩)⟩ (.node .empty ⟨(-501), (-20680), (some ⟨28512, (-178917), (-81991), 139536⟩)⟩ .empty))
private theorem g2llllrr_ok : g2llllrr.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := .node g2llllrl ⟨(-541), (-45942), (some ⟨22308, (-154099), (-51773), 96245⟩)⟩ g2llllrr
private theorem g2llllr_point : checker2 ⟨(-541), (-45942), (some ⟨22308, (-154099), (-51773), 96245⟩)⟩ = true := by decide +kernel
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llllr_point,g2llllrl_ok⟩,g2llllrr_ok⟩
def g2llll : Staircase := .node g2lllll ⟨(-620), (-69277), (some ⟨11938, (-91690), (-22473), 32900⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-620), (-69277), (some ⟨11938, (-91690), (-22473), 32900⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrll : Staircase := (.node (.node (.node .empty ⟨(-485), (-5616), (some ⟨29387, (-176436), (-98158), 153813⟩)⟩ .empty) ⟨(-478), 2105, (some ⟨29146, (-172050), (-105959), 158900⟩)⟩ .empty) ⟨(-471), 10608, (some ⟨28155, (-165862), (-113979), 163527⟩)⟩ (.node .empty ⟨(-465), 18503, (some ⟨26213, (-155650), (-120757), 164786⟩)⟩ .empty))
private theorem g2lllrll_ok : g2lllrll.pass checker2 = true := by decide +kernel
def g2lllrlr : Staircase := (.node (.node (.node .empty ⟨(-455), 33021, (some ⟨19873, (-126558), (-131150), 159532⟩)⟩ .empty) ⟨(-450), 40970, (some ⟨15711, (-110870), (-136152), 156379⟩)⟩ .empty) ⟨(-445), 49322, (some ⟨9574, (-88683), (-140015), 148673⟩)⟩ (.node .empty ⟨(-441), 56284, (some ⟨2993, (-67369), (-141991), 139829⟩)⟩ .empty))
private theorem g2lllrlr_ok : g2lllrlr.pass checker2 = true := by decide +kernel
def g2lllrl : Staircase := .node g2lllrll ⟨(-460), 25543, (some ⟨23461, (-142607), (-126064), 163115⟩)⟩ g2lllrlr
private theorem g2lllrl_point : checker2 ⟨(-460), 25543, (some ⟨23461, (-142607), (-126064), 163115⟩)⟩ = true := by decide +kernel
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrl_point,g2lllrll_ok⟩,g2lllrlr_ok⟩
def g2lllrr : Staircase := (.node (.node (.node (.node .empty ⟨(-433), 71008, (some ⟨(-13458), (-21196), (-143552), 118438⟩)⟩ .empty) ⟨(-429), 78995, (some ⟨(-23154), 1767, (-143147), 107042⟩)⟩ .empty) ⟨(-425), 87232, (some ⟨(-28947), 12712, (-146285), 105315⟩)⟩ (.node .empty ⟨(-422), 93759, (some ⟨(-29864), 12972, (-151981), 111011⟩)⟩ .empty)) ⟨(-419), 100554, (some ⟨(-30823), 13246, (-157962), 116992⟩)⟩ (.node (.node .empty ⟨(-416), 107729, (some ⟨(-31827), 13532, (-164248), 123278⟩)⟩ .empty) ⟨(-413), 115423, (some ⟨(-32883), 13836, (-170849), 129879⟩)⟩ (.node .empty ⟨(-411), 118372, (some ⟨(-163816), 76888, (-40970), 0⟩)⟩ .empty)))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-437), 63539, (some ⟨(-4150), (-46243), (-143628), 130842⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-437), 63539, (some ⟨(-4150), (-46243), (-143628), 130842⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-493), (-13558), (some ⟨29505, (-180635), (-89971), 148078⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-493), (-13558), (some ⟨29505, (-180635), (-89971), 148078⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrlll : Staircase := (.node (.node (.node .empty ⟨(-407), 123879, (some ⟨(-169099), 78003, (-40970), 0⟩)⟩ .empty) ⟨(-405), 126653, (some ⟨(-171739), 78544, (-40970), 0⟩)⟩ .empty) ⟨(-403), 129440, (some ⟨(-174376), 79074, (-40970), 0⟩)⟩ (.node .empty ⟨(-401), 133045, (some ⟨(-188882), 63011, (-27189), 0⟩)⟩ .empty))
private theorem g2llrlll_ok : g2llrlll.pass checker2 = true := by decide +kernel
def g2llrllr : Staircase := (.node (.node (.node .empty ⟨(-397), 138168, (some ⟨(-195211), 65212, (-25829), 0⟩)⟩ .empty) ⟨(-396), 139453, (some ⟨(-196444), 65474, (-25806), 0⟩)⟩ .empty) ⟨(-395), 140738, (some ⟨(-197789), 65814, (-25685), 0⟩)⟩ (.node .empty ⟨(-394), 142026, (some ⟨(-199061), 66098, (-25632), 0⟩)⟩ .empty))
private theorem g2llrllr_ok : g2llrllr.pass checker2 = true := by decide +kernel
def g2llrll : Staircase := .node g2llrlll ⟨(-399), 135609, (some ⟨(-192674), 64533, (-25934), 0⟩)⟩ g2llrllr
private theorem g2llrll_point : checker2 ⟨(-399), 135609, (some ⟨(-192674), 64533, (-25934), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrll_point,g2llrlll_ok⟩,g2llrllr_ok⟩
def g2llrlrl : Staircase := (.node (.node (.node .empty ⟨(-392), 144234, (some ⟨(-209363), 56327, (-16588), 0⟩)⟩ .empty) ⟨(-391), 145039, (some ⟨(-222627), 41649, (-2766), 0⟩)⟩ .empty) ⟨(-390), 146117, (some ⟨(-223620), 41861, (-2791), 0⟩)⟩ (.node .empty ⟨(-389), 147209, (some ⟨(-224588), 41865, (-2815), 0⟩)⟩ .empty))
private theorem g2llrlrl_ok : g2llrlrl.pass checker2 = true := by decide +kernel
def g2llrlrr : Staircase := (.node (.node (.node .empty ⟨(-387), 149394, (some ⟨(-226833), 42189, (-2602), 0⟩)⟩ .empty) ⟨(-386), 150491, (some ⟨(-227999), 42333, (-2452), 0⟩)⟩ .empty) ⟨(-385), 151588, (some ⟨(-228778), 42287, (-2661), 0⟩)⟩ (.node .empty ⟨(-384), 152681, (some ⟨(-231501), 43463, (-1114), 0⟩)⟩ .empty))
private theorem g2llrlrr_ok : g2llrlrr.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := .node g2llrlrl ⟨(-388), 148300, (some ⟨(-225629), 42016, (-2786), 0⟩)⟩ g2llrlrr
private theorem g2llrlr_point : checker2 ⟨(-388), 148300, (some ⟨(-225629), 42016, (-2786), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrlr_point,g2llrlrl_ok⟩,g2llrlrr_ok⟩
def g2llrl : Staircase := .node g2llrll ⟨(-393), 143316, (some ⟨(-200164), 66256, (-25731), 0⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-393), 143316, (some ⟨(-200164), 66256, (-25731), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrll : Staircase := (.node (.node (.node .empty ⟨(-382), 154865, (some ⟨(-233262), 43302, (-1348), 0⟩)⟩ .empty) ⟨(-381), 155963, (some ⟨(-234735), 43746, (-948), 0⟩)⟩ .empty) ⟨(-380), 156974, (some ⟨(-236592), 42810, 0, 0⟩)⟩ (.node .empty ⟨(-379), 158022, (some ⟨(-237479), 41954, 0, 0⟩)⟩ .empty))
private theorem g2llrrll_ok : g2llrrll.pass checker2 = true := by decide +kernel
def g2llrrlr : Staircase := (.node (.node (.node .empty ⟨(-377), 160170, (some ⟨(-239370), 41277, 0, 0⟩)⟩ .empty) ⟨(-376), 161246, (some ⟨(-240306), 40935, 0, 0⟩)⟩ .empty) ⟨(-375), 162324, (some ⟨(-241235), 40590, 0, 0⟩)⟩ (.node .empty ⟨(-374), 163404, (some ⟨(-242157), 40243, 0, 0⟩)⟩ .empty))
private theorem g2llrrlr_ok : g2llrrlr.pass checker2 = true := by decide +kernel
def g2llrrl : Staircase := .node g2llrrll ⟨(-378), 159095, (some ⟨(-238428), 41617, 0, 0⟩)⟩ g2llrrlr
private theorem g2llrrl_point : checker2 ⟨(-378), 159095, (some ⟨(-238428), 41617, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrl_point,g2llrrll_ok⟩,g2llrrlr_ok⟩
def g2llrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-372), 165505, (some ⟨(-243717), 38287, 0, 0⟩)⟩ .empty) ⟨(-371), 166587, (some ⟨(-244607), 37930, 0, 0⟩)⟩ .empty) ⟨(-370), 167670, (some ⟨(-245490), 37572, 0, 0⟩)⟩ (.node .empty ⟨(-369), 168781, (some ⟨(-246310), 36982, 0, 0⟩)⟩ .empty)) ⟨(-368), 169831, (some ⟨(-253705), 24236, 9108, 0⟩)⟩ (.node (.node .empty ⟨(-367), 170782, (some ⟨(-261345), 12310, 18333, 0⟩)⟩ .empty) ⟨(-366), 171716, (some ⟨(-262321), 12067, 18567, 0⟩)⟩ (.node .empty ⟨(-365), 172643, (some ⟨(-263120), 12003, 18594, 0⟩)⟩ .empty)))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-373), 164424, (some ⟨(-242820), 38640, 0, 0⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-373), 164424, (some ⟨(-242820), 38640, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-383), 153774, (some ⟨(-232285), 43406, (-1329), 0⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-383), 153774, (some ⟨(-232285), 43406, (-1329), 0⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-409), 121118, (some ⟨(-166458), 77451, (-40970), 0⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-409), 121118, (some ⟨(-166458), 77451, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrllll : Staircase := (.node (.node (.node .empty ⟨(-363), 174471, (some ⟨(-266068), 12127, 19861, 0⟩)⟩ .empty) ⟨(-362), 175307, (some ⟨(-275250), (-5287), 31925, 0⟩)⟩ .empty) ⟨(-361), 176044, (some ⟨(-281110), (-16807), 39569, 0⟩)⟩ (.node .empty ⟨(-360), 176751, (some ⟨(-281405), (-17647), 39499, 0⟩)⟩ .empty))
private theorem g2lrllll_ok : g2lrllll.pass checker2 = true := by decide +kernel
def g2lrlllr : Staircase := (.node (.node (.node .empty ⟨(-358), 178162, (some ⟨(-281963), (-19327), 39359, 0⟩)⟩ .empty) ⟨(-357), 178869, (some ⟨(-282227), (-20168), 39289, 0⟩)⟩ .empty) ⟨(-356), 179574, (some ⟨(-282479), (-21009), 39219, 0⟩)⟩ (.node .empty ⟨(-355), 180279, (some ⟨(-282721), (-21850), 39149, 0⟩)⟩ .empty))
private theorem g2lrlllr_ok : g2lrlllr.pass checker2 = true := by decide +kernel
def g2lrlll : Staircase := .node g2lrllll ⟨(-359), 177457, (some ⟨(-281690), (-18487), 39429, 0⟩)⟩ g2lrlllr
private theorem g2lrlll_point : checker2 ⟨(-359), 177457, (some ⟨(-281690), (-18487), 39429, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlll_point,g2lrllll_ok⟩,g2lrlllr_ok⟩
def g2lrllrl : Staircase := (.node (.node (.node .empty ⟨(-353), 181640, (some ⟨(-286136), (-38302), 43526, 5748⟩)⟩ .empty) ⟨(-352), 182312, (some ⟨(-286472), (-38506), 43439, 5678⟩)⟩ .empty) ⟨(-351), 182963, (some ⟨(-286499), (-38595), 43141, 5388⟩)⟩ (.node .empty ⟨(-350), 183649, (some ⟨(-287096), (-38900), 43237, 5509⟩)⟩ .empty))
private theorem g2lrllrl_ok : g2lrllrl.pass checker2 = true := by decide +kernel
def g2lrllrr : Staircase := (.node (.node (.node .empty ⟨(-348), 185002, (some ⟨(-288506), (-39596), 43575, 5905⟩)⟩ .empty) ⟨(-346), 186306, (some ⟨(-289417), (-87248), 48415, 27607⟩)⟩ .empty) ⟨(-344), 187230, (some ⟨(-291276), (-145604), 55056, 55163⟩)⟩ (.node .empty ⟨(-340), 188931, (some ⟨(-292540), (-183871), 58931, 73196⟩)⟩ .empty))
private theorem g2lrllrr_ok : g2lrllrr.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := .node g2lrllrl ⟨(-349), 184330, (some ⟨(-287800), (-39247), 43406, 5707⟩)⟩ g2lrllrr
private theorem g2lrllr_point : checker2 ⟨(-349), 184330, (some ⟨(-287800), (-39247), 43406, 5707⟩)⟩ = true := by decide +kernel
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrllr_point,g2lrllrl_ok⟩,g2lrllrr_ok⟩
def g2lrll : Staircase := .node g2lrlll ⟨(-354), 180960, (some ⟨(-284865), (-37748), 42962, 5138⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-354), 180960, (some ⟨(-284865), (-37748), 42962, 5138⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrll : Staircase := (.node (.node (.node .empty ⟨(-326), 191847, (some ⟨(-294198), (-259277), 65565, 109829⟩)⟩ .empty) ⟨(-315), 193585, (some ⟨(-294060), (-278971), 66201, 120178⟩)⟩ .empty) ⟨(-302), 195342, (some ⟨(-291877), (-287982), 64264, 124879⟩)⟩ (.node .empty ⟨(-289), 197210, (some ⟨(-289852), (-298096), 62396, 130503⟩)⟩ .empty))
private theorem g2lrlrll_ok : g2lrlrll.pass checker2 = true := by decide +kernel
def g2lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-265), 201076, (some ⟨(-285622), (-322828), 58301, 145562⟩)⟩ .empty) ⟨(-253), 202987, (some ⟨(-282831), (-339695), 55475, 156690⟩)⟩ .empty) ⟨(-240), 205563, (some ⟨(-278513), (-358229), 51263, 168966⟩)⟩ (.node .empty ⟨(-228), 208258, (some ⟨(-274614), (-375974), 47285, 180915⟩)⟩ .empty))
private theorem g2lrlrlr_ok : g2lrlrlr.pass checker2 = true := by decide +kernel
def g2lrlrl : Staircase := .node g2lrlrll ⟨(-277), 199014, (some ⟨(-288882), (-309261), 61254, 137350⟩)⟩ g2lrlrlr
private theorem g2lrlrl_point : checker2 ⟨(-277), 199014, (some ⟨(-288882), (-309261), 61254, 137350⟩)⟩ = true := by decide +kernel
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrl_point,g2lrlrll_ok⟩,g2lrlrlr_ok⟩
def g2lrlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-205), 214262, (some ⟨(-264253), (-416590), 36638, 209071⟩)⟩ .empty) ⟨(-197), 216872, (some ⟨(-259438), (-431569), 31790, 219453⟩)⟩ .empty) ⟨(-190), 219181, (some ⟨(-255894), (-446242), 27982, 229661⟩)⟩ (.node .empty ⟨(-183), 221882, (some ⟨(-250854), (-460730), 22930, 239638⟩)⟩ .empty)) ⟨(-178), 224099, (some ⟨(-247719), (-474148), 19459, 249271⟩)⟩ (.node (.node .empty ⟨(-173), 226417, (some ⟨(-243702), (-485127), 15510, 256595⟩)⟩ .empty) ⟨(-168), 228767, (some ⟨(-240047), (-500324), 11464, 267548⟩)⟩ (.node .empty ⟨(-162), 231977, (some ⟨(-234778), (-515926), 6195, 278075⟩)⟩ .empty)))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-216), 211286, (some ⟨(-268904), (-395080), 41678, 193876⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-216), 211286, (some ⟨(-268904), (-395080), 41678, 193876⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-335), 190323, (some ⟨(-293239), (-227613), 62954, 93949⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-335), 190323, (some ⟨(-293239), (-227613), 62954, 93949⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrlll : Staircase := (.node (.node (.node .empty ⟨(-148), 241061, (some ⟨(-231469), (-579005), 0, 321821⟩)⟩ .empty) ⟨(-141), 248030, (some ⟨(-223457), (-614781), (-8943), 347303⟩)⟩ .empty) ⟨(-134), 255512, (some ⟨(-207826), (-638864), (-24022), 364918⟩)⟩ (.node .empty ⟨(-127), 264010, (some ⟨(-196838), (-671981), (-35696), 387978⟩)⟩ .empty))
private theorem g2lrrlll_ok : g2lrrlll.pass checker2 = true := by decide +kernel
def g2lrrllr : Staircase := (.node (.node (.node .empty ⟨(-113), 283490, (some ⟨(-173190), (-733654), (-60524), 430226⟩)⟩ .empty) ⟨(-107), 292919, (some ⟨(-160363), (-757382), (-73553), 447268⟩)⟩ .empty) ⟨(-102), 301349, (some ⟨(-150721), (-780936), (-83784), 463860⟩)⟩ (.node .empty ⟨(-97), 310285, (some ⟨(-139919), (-798340), (-94748), 476303⟩)⟩ .empty))
private theorem g2lrrllr_ok : g2lrrllr.pass checker2 = true := by decide +kernel
def g2lrrll : Staircase := .node g2lrrlll ⟨(-120), 273325, (some ⟨(-184770), (-698969), (-48031), 406217⟩)⟩ g2lrrllr
private theorem g2lrrll_point : checker2 ⟨(-120), 273325, (some ⟨(-184770), (-698969), (-48031), 406217⟩)⟩ = true := by decide +kernel
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrll_point,g2lrrlll_ok⟩,g2lrrllr_ok⟩
def g2lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-88), 327068, (some ⟨(-120204), (-831927), (-115095), 500726⟩)⟩ .empty) ⟨(-84), 334385, (some ⟨(-111004), (-842451), (-124358), 508695⟩)⟩ .empty) ⟨(-80), 342463, (some ⟨(-101777), (-851540), (-133625), 515789⟩)⟩ (.node .empty ⟨(-76), 351445, (some ⟨(-92833), (-861089), (-142723), 523194⟩)⟩ .empty))
private theorem g2lrrlrl_ok : g2lrrlrl.pass checker2 = true := by decide +kernel
def g2lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-70), 365568, (some ⟨(-77460), (-865132), (-157685), 528697⟩)⟩ .empty) ⟨(-67), 372899, (some ⟨(-70961), (-866029), (-164053), 530187⟩)⟩ .empty) ⟨(-64), 380448, (some ⟨(-64758), (-858817), (-169699), 526219⟩)⟩ (.node .empty ⟨(-61), 388118, (some ⟨(-59382), (-858757), (-175025), 526707⟩)⟩ .empty))
private theorem g2lrrlrr_ok : g2lrrlrr.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := .node g2lrrlrl ⟨(-73), 358425, (some ⟨(-85971), (-862361), (-149375), 524834⟩)⟩ g2lrrlrr
private theorem g2lrrlr_point : checker2 ⟨(-73), 358425, (some ⟨(-85971), (-862361), (-149375), 524834⟩)⟩ = true := by decide +kernel
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrlr_point,g2lrrlrl_ok⟩,g2lrrlrr_ok⟩
def g2lrrl : Staircase := .node g2lrrll ⟨(-92), 319640, (some ⟨(-128788), (-815302), (-106072), 488680⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-92), 319640, (some ⟨(-128788), (-815302), (-106072), 488680⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrll : Staircase := (.node (.node (.node .empty ⟨(-56), 400439, (some ⟨(-51421), (-842717), (-182092), 516857⟩)⟩ .empty) ⟨(-54), 405494, (some ⟨(-48828), (-834805), (-184293), 511773⟩)⟩ .empty) ⟨(-52), 410877, (some ⟨(-46652), (-819620), (-185702), 501952⟩)⟩ (.node .empty ⟨(-50), 416181, (some ⟨(-44910), (-804156), (-186695), 491874⟩)⟩ .empty))
private theorem g2lrrrll_ok : g2lrrrll.pass checker2 = true := by decide +kernel
def g2lrrrlr : Staircase := (.node (.node (.node .empty ⟨(-46), 426513, (some ⟨(-43153), (-773016), (-187049), 470979⟩)⟩ .empty) ⟨(-44), 431913, (some ⟨(-43302), (-757896), (-186273), 460339⟩)⟩ .empty) ⟨(-43), 434822, (some ⟨(-43640), (-743670), (-185279), 450932⟩)⟩ (.node .empty ⟨(-42), 437574, (some ⟨(-44079), (-736248), (-184546), 445547⟩)⟩ .empty))
private theorem g2lrrrlr_ok : g2lrrrlr.pass checker2 = true := by decide +kernel
def g2lrrrl : Staircase := .node g2lrrrll ⟨(-48), 421507, (some ⟨(-43817), (-795575), (-187455), 485770⟩)⟩ g2lrrrlr
private theorem g2lrrrl_point : checker2 ⟨(-48), 421507, (some ⟨(-43817), (-795575), (-187455), 485770⟩)⟩ = true := by decide +kernel
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrl_point,g2lrrrll_ok⟩,g2lrrrlr_ok⟩
def g2lrrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-40), 442961, (some ⟨(-45586), (-714827), (-182133), 430593⟩)⟩ .empty) ⟨(-39), 445805, (some ⟨(-46603), (-700291), (-180473), 420798⟩)⟩ .empty) ⟨(-38), 448537, (some ⟨(-48056), (-688412), (-178534), 412285⟩)⟩ (.node .empty ⟨(-37), 451104, (some ⟨(-49620), (-668660), (-176085), 399284⟩)⟩ .empty)) ⟨(-36), 453635, (some ⟨(-51314), (-655817), (-173862), 390196⟩)⟩ (.node (.node .empty ⟨(-35), 456260, (some ⟨(-53338), (-642058), (-171272), 380411⟩)⟩ .empty) ⟨(-34), 458684, (some ⟨(-55615), (-623847), (-168218), 368045⟩)⟩ (.node .empty ⟨(-33), 461267, (some ⟨(-53321), (-610882), (-169791), 362144⟩)⟩ .empty)))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-41), 440297, (some ⟨(-44734), (-721998), (-183250), 436045⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-41), 440297, (some ⟨(-44734), (-721998), (-183250), 436045⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-58), 395616, (some ⟨(-54470), (-851400), (-179514), 522267⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-58), 395616, (some ⟨(-54470), (-851400), (-179514), 522267⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-155), 236311, (some ⟨(-228676), (-536503), 0, 291890⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-155), 236311, (some ⟨(-228676), (-536503), 0, 291890⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-364), 173569, (some ⟨(-263624), 11608, 18422, 0⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-364), 173569, (some ⟨(-263624), 11608, 18422, 0⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlllll : Staircase := (.node (.node (.node .empty ⟨(-31), 466421, (some ⟨(-58813), (-577158), (-162905), 338663⟩)⟩ .empty) ⟨(-30), 468746, (some ⟨(-62309), (-556333), (-158550), 324378⟩)⟩ .empty) ⟨(-29), 471354, (some ⟨(-65597), (-540448), (-154620), 312967⟩)⟩ (.node .empty ⟨(-28), 473625, (some ⟨(-69543), (-516398), (-149680), 296891⟩)⟩ .empty))
private theorem g2rlllll_ok : g2rlllll.pass checker2 = true := by decide +kernel
def g2rllllr : Staircase := (.node (.node (.node .empty ⟨(-26), 477895, (some ⟨(-78139), (-475178), (-139430), 268147⟩)⟩ .empty) ⟨(-25), 480039, (some ⟨(-82721), (-454719), (-134034), 253807⟩)⟩ .empty) ⟨(-24), 482283, (some ⟨(-87636), (-434654), (-128329), 239511⟩)⟩ (.node .empty ⟨(-23), 484507, (some ⟨(-91453), (-426631), (-124187), 232067⟩)⟩ .empty))
private theorem g2rllllr_ok : g2rllllr.pass checker2 = true := by decide +kernel
def g2rllll : Staircase := .node g2rlllll ⟨(-27), 475726, (some ⟨(-73809), (-497204), (-144651), 283206⟩)⟩ g2rllllr
private theorem g2rllll_point : checker2 ⟨(-27), 475726, (some ⟨(-73809), (-497204), (-144651), 283206⟩)⟩ = true := by decide +kernel
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllll_point,g2rlllll_ok⟩,g2rllllr_ok⟩
def g2rlllrl : Staircase := (.node (.node (.node .empty ⟨(-21), 488695, (some ⟨(-98924), (-417001), (-116223), 220364⟩)⟩ .empty) ⟨(-20), 490732, (some ⟨(-102727), (-412200), (-112116), 214415⟩)⟩ .empty) ⟨(-19), 492730, (some ⟨(-106731), (-407271), (-107768), 208207⟩)⟩ (.node .empty ⟨(-18), 494685, (some ⟨(-110826), (-402314), (-103286), 201873⟩)⟩ .empty))
private theorem g2rlllrl_ok : g2rlllrl.pass checker2 = true := by decide +kernel
def g2rlllrr : Staircase := (.node (.node (.node .empty ⟨(-16), 498475, (some ⟨(-119083), (-392487), (-94132), 189084⟩)⟩ .empty) ⟨(-15), 500298, (some ⟨(-123910), (-387048), (-88780), 181800⟩)⟩ .empty) ⟨(-13), 503811, (some ⟨(-131667), (-377940), (-79847), 169509⟩)⟩ (.node .empty ⟨(-11), 506929, (some ⟨(-142726), (-340841), (-66412), 141350⟩)⟩ .empty))
private theorem g2rlllrr_ok : g2rlllrr.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := .node g2rlllrl ⟨(-17), 496603, (some ⟨(-114228), (-398007), (-99463), 196384⟩)⟩ g2rlllrr
private theorem g2rlllr_point : checker2 ⟨(-17), 496603, (some ⟨(-114228), (-398007), (-99463), 196384⟩)⟩ = true := by decide +kernel
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlllr_point,g2rlllrl_ok⟩,g2rlllrr_ok⟩
def g2rlll : Staircase := .node g2rllll ⟨(-22), 486619, (some ⟨(-95112), (-421859), (-120300), 226314⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-22), 486619, (some ⟨(-95112), (-421859), (-120300), 226314⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrll : Staircase := (.node (.node (.node .empty ⟨(-7), 512324, (some ⟨(-167326), (-266475), (-36860), 83845⟩)⟩ .empty) ⟨(-5), 514910, (some ⟨(-166638), (-254156), (-35634), 77347⟩)⟩ .empty) ⟨(-3), 517449, (some ⟨(-179304), (-242038), (-21328), 59527⟩)⟩ (.node .empty ⟨(-1), 519719, (some ⟨(-178767), (-240940), (-20064), 57450⟩)⟩ .empty))
private theorem g2rllrll_ok : g2rllrll.pass checker2 = true := by decide +kernel
def g2rllrlr : Staircase := (.node (.node (.node .empty ⟨3, 524175, (some ⟨(-173887), (-241870), (-21338), 57875⟩)⟩ .empty) ⟨5, 526462, (some ⟨(-171449), (-242328), (-21969), 58088⟩)⟩ .empty) ⟨7, 528718, (some ⟨(-173415), (-214284), (-17337), 42903⟩)⟩ (.node .empty ⟨9, 530804, (some ⟨(-176730), (-180271), (-11373), 24817⟩)⟩ .empty))
private theorem g2rllrlr_ok : g2rllrlr.pass checker2 = true := by decide +kernel
def g2rllrl : Staircase := .node g2rllrll ⟨1, 521938, (some ⟨(-176379), (-241365), (-20650), 57600⟩)⟩ g2rllrlr
private theorem g2rllrl_point : checker2 ⟨1, 521938, (some ⟨(-176379), (-241365), (-20650), 57600⟩)⟩ = true := by decide +kernel
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrl_point,g2rllrll_ok⟩,g2rllrlr_ok⟩
def g2rllrr : Staircase := (.node (.node (.node (.node .empty ⟨13, 534337, (some ⟨(-183510), (-138490), (-512), 0⟩)⟩ .empty) ⟨15, 535984, (some ⟨(-182544), (-140762), 0, 0⟩)⟩ .empty) ⟨17, 537652, (some ⟨(-180993), (-141635), 0, 0⟩)⟩ (.node .empty ⟨19, 539294, (some ⟨(-179409), (-142513), 0, 0⟩)⟩ .empty)) ⟨21, 540922, (some ⟨(-177797), (-143395), 0, 0⟩)⟩ (.node (.node .empty ⟨23, 542564, (some ⟨(-176152), (-144284), 0, 0⟩)⟩ .empty) ⟨24, 543370, (some ⟨(-175317), (-144730), 0, 0⟩)⟩ (.node .empty ⟨25, 544172, (some ⟨(-174473), (-145178), 0, 0⟩)⟩ .empty)))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨11, 532721, (some ⟨(-180054), (-149988), (-5666), 8825⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨11, 532721, (some ⟨(-180054), (-149988), (-5666), 8825⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-9), 509871, (some ⟨(-152465), (-317355), (-54698), 120730⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-9), 509871, (some ⟨(-152465), (-317355), (-54698), 120730⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrlll : Staircase := (.node (.node (.node .empty ⟨27, 545747, (some ⟨(-172760), (-146077), 0, 0⟩)⟩ .empty) ⟨28, 546545, (some ⟨(-171845), (-146333), (-67), 0⟩)⟩ .empty) ⟨29, 547336, (some ⟨(-170847), (-146237), (-252), 0⟩)⟩ (.node .empty ⟨30, 548131, (some ⟨(-169851), (-146138), (-437), 0⟩)⟩ .empty))
private theorem g2rlrlll_ok : g2rlrlll.pass checker2 = true := by decide +kernel
def g2rlrllr : Staircase := (.node (.node (.node .empty ⟨32, 549699, (some ⟨(-167867), (-145929), (-806), 0⟩)⟩ .empty) ⟨33, 550475, (some ⟨(-166878), (-145820), (-990), 0⟩)⟩ .empty) ⟨34, 551251, (some ⟨(-165892), (-145707), (-1174), 0⟩)⟩ (.node .empty ⟨35, 552015, (some ⟨(-164909), (-145592), (-1357), 0⟩)⟩ .empty))
private theorem g2rlrllr_ok : g2rlrllr.pass checker2 = true := by decide +kernel
def g2rlrll : Staircase := .node g2rlrlll ⟨31, 548925, (some ⟨(-168858), (-146035), (-622), 0⟩)⟩ g2rlrllr
private theorem g2rlrll_point : checker2 ⟨31, 548925, (some ⟨(-168858), (-146035), (-622), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrll_point,g2rlrlll_ok⟩,g2rlrllr_ok⟩
def g2rlrlrl : Staircase := (.node (.node (.node .empty ⟨37, 553516, (some ⟨(-162950), (-145351), (-1722), 0⟩)⟩ .empty) ⟨38, 554260, (some ⟨(-161974), (-145226), (-1904), 0⟩)⟩ .empty) ⟨39, 555009, (some ⟨(-161001), (-145098), (-2086), 0⟩)⟩ (.node .empty ⟨40, 555696, (some ⟨(-160228), (-144795), (-2102), 0⟩)⟩ .empty))
private theorem g2rlrlrl_ok : g2rlrlrl.pass checker2 = true := by decide +kernel
def g2rlrlrr : Staircase := (.node (.node (.node .empty ⟨42, 557220, (some ⟨(-158096), (-144695), (-2629), 0⟩)⟩ .empty) ⟨43, 557972, (some ⟨(-157128), (-144554), (-2810), 0⟩)⟩ .empty) ⟨44, 558731, (some ⟨(-156162), (-144410), (-2991), 0⟩)⟩ (.node .empty ⟨45, 559508, (some ⟨(-155200), (-144263), (-3172), 0⟩)⟩ .empty))
private theorem g2rlrlrr_ok : g2rlrlrr.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := .node g2rlrlrl ⟨41, 556454, (some ⟨(-159144), (-144764), (-2381), 0⟩)⟩ g2rlrlrr
private theorem g2rlrlr_point : checker2 ⟨41, 556454, (some ⟨(-159144), (-144764), (-2381), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrlr_point,g2rlrlrl_ok⟩,g2rlrlrr_ok⟩
def g2rlrl : Staircase := .node g2rlrll ⟨36, 552775, (some ⟨(-163928), (-145473), (-1540), 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨36, 552775, (some ⟨(-163928), (-145473), (-1540), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrll : Staircase := (.node (.node (.node .empty ⟨47, 560993, (some ⟨(-157595), (-140441), 0, 0⟩)⟩ .empty) ⟨48, 561707, (some ⟨(-156896), (-140156), 0, 0⟩)⟩ .empty) ⟨49, 562415, (some ⟨(-156204), (-139873), 0, 0⟩)⟩ (.node .empty ⟨50, 563117, (some ⟨(-155517), (-139592), 0, 0⟩)⟩ .empty))
private theorem g2rlrrll_ok : g2rlrrll.pass checker2 = true := by decide +kernel
def g2rlrrlr : Staircase := (.node (.node (.node .empty ⟨52, 564505, (some ⟨(-154160), (-139037), 0, 0⟩)⟩ .empty) ⟨53, 565191, (some ⟨(-153490), (-138763), 0, 0⟩)⟩ .empty) ⟨54, 565871, (some ⟨(-152825), (-138491), 0, 0⟩)⟩ (.node .empty ⟨55, 566546, (some ⟨(-152165), (-138222), 0, 0⟩)⟩ .empty))
private theorem g2rlrrlr_ok : g2rlrrlr.pass checker2 = true := by decide +kernel
def g2rlrrl : Staircase := .node g2rlrrll ⟨51, 563814, (some ⟨(-154836), (-139314), 0, 0⟩)⟩ g2rlrrlr
private theorem g2rlrrl_point : checker2 ⟨51, 563814, (some ⟨(-154836), (-139314), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrl_point,g2rlrrll_ok⟩,g2rlrrlr_ok⟩
def g2rlrrr : Staircase := (.node (.node (.node (.node .empty ⟨57, 567879, (some ⟨(-150863), (-137689), 0, 0⟩)⟩ .empty) ⟨58, 568537, (some ⟨(-150220), (-137426), 0, 0⟩)⟩ .empty) ⟨59, 569190, (some ⟨(-149582), (-137165), 0, 0⟩)⟩ (.node .empty ⟨60, 569839, (some ⟨(-148949), (-136907), 0, 0⟩)⟩ .empty)) ⟨61, 570482, (some ⟨(-148321), (-136651), 0, 0⟩)⟩ (.node (.node .empty ⟨62, 571120, (some ⟨(-147699), (-136396), 0, 0⟩)⟩ .empty) ⟨63, 571777, (some ⟨(-149052), (-134888), 1397, 0⟩)⟩ (.node .empty ⟨64, 572404, (some ⟨(-149240), (-134149), 1946, 0⟩)⟩ .empty)))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨56, 567215, (some ⟨(-151511), (-137954), 0, 0⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨56, 567215, (some ⟨(-151511), (-137954), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨46, 560265, (some ⟨(-157742), (-141208), (-456), 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨46, 560265, (some ⟨(-157742), (-141208), (-456), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨26, 544965, (some ⟨(-173621), (-145627), 0, 0⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨26, 544965, (some ⟨(-173621), (-145627), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrllll : Staircase := (.node (.node (.node .empty ⟨66, 573664, (some ⟨(-151248), (-131631), 4120, 0⟩)⟩ .empty) ⟨67, 574278, (some ⟨(-152482), (-130238), 5314, 0⟩)⟩ .empty) ⟨68, 574867, (some ⟨(-161933), (-137305), 12381, 8651⟩)⟩ (.node .empty ⟨70, 575786, (some ⟨(-183596), (-159600), 28514, 31995⟩)⟩ .empty))
private theorem g2rrllll_ok : g2rrllll.pass checker2 = true := by decide +kernel
def g2rrlllr : Staircase := (.node (.node (.node .empty ⟨79, 578085, (some ⟨(-195287), (-185500), 38500, 54200⟩)⟩ .empty) ⟨89, 579577, (some ⟨(-200255), (-204657), 42906, 69203⟩)⟩ .empty) ⟨103, 581142, (some ⟨(-200522), (-222053), 43709, 81458⟩)⟩ (.node .empty ⟨122, 582944, (some ⟨(-197110), (-239449), 41702, 92698⟩)⟩ .empty))
private theorem g2rrlllr_ok : g2rrlllr.pass checker2 = true := by decide +kernel
def g2rrlll : Staircase := .node g2rrllll ⟨73, 576705, (some ⟨(-184440), (-165790), 29815, 36683⟩)⟩ g2rrlllr
private theorem g2rrlll_point : checker2 ⟨73, 576705, (some ⟨(-184440), (-165790), 29815, 36683⟩)⟩ = true := by decide +kernel
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlll_point,g2rrllll_ok⟩,g2rrlllr_ok⟩
def g2rrllrl : Staircase := (.node (.node (.node .empty ⟨163, 586924, (some ⟨(-185386), (-282072), 33545, 119757⟩)⟩ .empty) ⟨179, 588943, (some ⟨(-179527), (-301084), 29433, 131501⟩)⟩ .empty) ⟨192, 590936, (some ⟨(-173557), (-320109), 25149, 143307⟩)⟩ (.node .empty ⟨203, 592884, (some ⟨(-167749), (-338535), 21021, 154575⟩)⟩ .empty))
private theorem g2rrllrl_ok : g2rrllrl.pass checker2 = true := by decide +kernel
def g2rrllrr : Staircase := (.node (.node (.node .empty ⟨222, 596806, (some ⟨(-155382), (-377409), 12184, 178370⟩)⟩ .empty) ⟨230, 598790, (some ⟨(-149050), (-395868), 7690, 189558⟩)⟩ .empty) ⟨238, 601025, (some ⟨(-141448), (-413927), 2368, 200197⟩)⟩ (.node .empty ⟨246, 603551, (some ⟨(-137000), (-435682), 0, 212091⟩)⟩ .empty))
private theorem g2rrllrr_ok : g2rrllrr.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := .node g2rrllrl ⟨213, 594717, (some ⟨(-161511), (-357965), 16537, 166520⟩)⟩ g2rrllrr
private theorem g2rrllr_point : checker2 ⟨213, 594717, (some ⟨(-161511), (-357965), 16537, 166520⟩)⟩ = true := by decide +kernel
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrllr_point,g2rrllrl_ok⟩,g2rrllrr_ok⟩
def g2rrll : Staircase := .node g2rrlll ⟨143, 584852, (some ⟨(-191207), (-261126), 37538, 106805⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨143, 584852, (some ⟨(-191207), (-261126), 37538, 106805⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrll : Staircase := (.node (.node (.node .empty ⟨260, 608894, (some ⟨(-133331), (-479769), 0, 234072⟩)⟩ .empty) ⟨266, 611465, (some ⟨(-129747), (-500189), (-1636), 244667⟩)⟩ .empty) ⟨271, 614054, (some ⟨(-123269), (-512930), (-5697), 251108⟩)⟩ (.node .empty ⟨276, 616755, (some ⟨(-116101), (-527000), (-10327), 258723⟩)⟩ .empty))
private theorem g2rrlrll_ok : g2rrlrll.pass checker2 = true := by decide +kernel
def g2rrlrlr : Staircase := (.node (.node (.node .empty ⟨285, 621706, (some ⟨(-102526), (-547473), (-18596), 268413⟩)⟩ .empty) ⟨289, 624171, (some ⟨(-96370), (-557634), (-22297), 273434⟩)⟩ .empty) ⟨293, 626780, (some ⟨(-88886), (-564545), (-26904), 276590⟩)⟩ (.node .empty ⟨296, 628811, (some ⟨(-84365), (-574879), (-29627), 282193⟩)⟩ .empty))
private theorem g2rrlrlr_ok : g2rrlrlr.pass checker2 = true := by decide +kernel
def g2rrlrl : Staircase := .node g2rrlrll ⟨281, 619500, (some ⟨(-108534), (-537652), (-14953), 263606⟩)⟩ g2rrlrlr
private theorem g2rrlrl_point : checker2 ⟨281, 619500, (some ⟨(-108534), (-537652), (-14953), 263606⟩)⟩ = true := by decide +kernel
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrl_point,g2rrlrll_ok⟩,g2rrlrlr_ok⟩
def g2rrlrr : Staircase := (.node (.node (.node (.node .empty ⟨302, 633028, (some ⟨(-73392), (-582594), (-35856), 284676⟩)⟩ .empty) ⟨305, 635239, (some ⟨(-67459), (-589594), (-39496), 288444⟩)⟩ .empty) ⟨308, 637496, (some ⟨(-62039), (-595608), (-42549), 291171⟩)⟩ (.node .empty ⟨311, 639824, (some ⟨(-56538), (-601523), (-45617), 293844⟩)⟩ .empty)) ⟨313, 641391, (some ⟨(-52429), (-600541), (-47742), 292424⟩)⟩ (.node (.node .empty ⟨315, 642992, (some ⟨(-48342), (-599571), (-49827), 291044⟩)⟩ .empty) ⟨317, 644621, (some ⟨(-44411), (-600547), (-51865), 290951⟩)⟩ (.node .empty ⟨319, 646275, (some ⟨(-40487), (-601626), (-53883), 290944⟩)⟩ .empty)))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨299, 630887, (some ⟨(-79166), (-580905), (-32641), 284876⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨299, 630887, (some ⟨(-79166), (-580905), (-32641), 284876⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨253, 605872, (some ⟨(-135222), (-456889), 0, 222736⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨253, 605872, (some ⟨(-135222), (-456889), 0, 222736⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrlll : Staircase := (.node (.node (.node .empty ⟨323, 649652, (some ⟨(-32407), (-599304), (-57815), 288140⟩)⟩ .empty) ⟨325, 651372, (some ⟨(-28503), (-600338), (-59758), 288172⟩)⟩ .empty) ⟨327, 653105, (some ⟨(-24405), (-596494), (-61584), 285149⟩)⟩ (.node .empty ⟨329, 654867, (some ⟨(-20525), (-597494), (-63472), 285205⟩)⟩ .empty))
private theorem g2rrrlll_ok : g2rrrlll.pass checker2 = true := by decide +kernel
def g2rrrllr : Staircase := (.node (.node (.node .empty ⟨333, 658428, (some ⟨(-11877), (-592207), (-67627), 281323⟩)⟩ .empty) ⟨335, 660242, (some ⟨(-8004), (-591356), (-69367), 280301⟩)⟩ .empty) ⟨337, 662057, (some ⟨(-4071), (-583781), (-70781), 275154⟩)⟩ (.node .empty ⟨339, 663897, (some ⟨(-260), (-580363), (-72310), 272618⟩)⟩ .empty))
private theorem g2rrrllr_ok : g2rrrllr.pass checker2 = true := by decide +kernel
def g2rrrll : Staircase := .node g2rrrlll ⟨331, 656643, (some ⟨(-15809), (-594509), (-65902), 283274⟩)⟩ g2rrrllr
private theorem g2rrrll_point : checker2 ⟨331, 656643, (some ⟨(-15809), (-594509), (-65902), 283274⟩)⟩ = true := by decide +kernel
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrll_point,g2rrrlll_ok⟩,g2rrrllr_ok⟩
def g2rrrlr : Staircase := (.node (.node (.node (.node .empty ⟨343, 667892, (some ⟨7153, (-564081), (-74657), 261900⟩)⟩ .empty) ⟨345, 669789, (some ⟨11471, (-562079), (-76743), 260830⟩)⟩ .empty) ⟨347, 671648, (some ⟨14898, (-550742), (-77495), 253663⟩)⟩ (.node .empty ⟨349, 673487, (some ⟨18194, (-540073), (-78175), 246968⟩)⟩ .empty)) ⟨351, 675458, (some ⟨21557, (-535927), (-79269), 244231⟩)⟩ (.node (.node .empty ⟨353, 677476, (some ⟨24411, (-519000), (-79240), 233926⟩)⟩ .empty) ⟨355, 679259, (some ⟨27360, (-509494), (-79708), 228105⟩)⟩ (.node .empty ⟨358, 681934, (some ⟨31318, (-490196), (-79753), 216514⟩)⟩ .empty)))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨341, 665904, (some ⟨3500, (-572553), (-73549), 267431⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨341, 665904, (some ⟨3500, (-572553), (-73549), 267431⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrll : Staircase := (.node (.node (.node .empty ⟨364, 687377, (some ⟨38333, (-454371), (-79346), 195375⟩)⟩ .empty) ⟨367, 689835, (some ⟨40636, (-427630), (-77721), 179941⟩)⟩ .empty) ⟨370, 692257, (some ⟨42357, (-400082), (-75625), 164246⟩)⟩ (.node .empty ⟨373, 694749, (some ⟨44042, (-372873), (-73650), 149314⟩)⟩ .empty))
private theorem g2rrrrll_ok : g2rrrrll.pass checker2 = true := by decide +kernel
def g2rrrrlr : Staircase := (.node (.node (.node .empty ⟨380, 699743, (some ⟨44445, (-307009), (-66149), 112934⟩)⟩ .empty) ⟨383, 701745, (some ⟨43399, (-274576), (-61915), 95656⟩)⟩ .empty) ⟨385, 703006, (some ⟨42715, (-257305), (-59374), 86397⟩)⟩ (.node .empty ⟨387, 704195, (some ⟨41696, (-239489), (-56583), 76911⟩)⟩ .empty))
private theorem g2rrrrlr_ok : g2rrrrlr.pass checker2 = true := by decide +kernel
def g2rrrrl : Staircase := .node g2rrrrll ⟨377, 697730, (some ⟨45099, (-339059), (-70198), 130523⟩)⟩ g2rrrrlr
private theorem g2rrrrl_point : checker2 ⟨377, 697730, (some ⟨45099, (-339059), (-70198), 130523⟩)⟩ = true := by decide +kernel
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrl_point,g2rrrrll_ok⟩,g2rrrrlr_ok⟩
def g2rrrrr : Staircase := (.node (.node (.node (.node .empty ⟨391, 706051, (some ⟨36910, (-192181), (-48240), 51952⟩)⟩ .empty) ⟨393, 706945, (some ⟨30003, (-145707), (-39150), 27585⟩)⟩ .empty) ⟨396, 707985, (some ⟨24981, (-109689), (-32063), 8855⟩)⟩ (.node .empty ⟨399, 708956, (some ⟨26302, (-110065), (-32394), 9221⟩)⟩ .empty)) ⟨403, 710254, (some ⟨28227, (-110643), (-32996), 9879⟩)⟩ (.node (.node .empty ⟨408, 712018, (some ⟨25938, (-96240), (-29049), 3579⟩)⟩ .empty) ⟨416, 714025, (some ⟨26242, (-85590), (-27252), 1⟩)⟩ (.node .empty ⟨428, 716690, (some ⟨15806, (-71777), (-15905), 0⟩)⟩ .empty)))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨389, 705163, (some ⟨39327, (-214964), (-52350), 63918⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨389, 705163, (some ⟨39327, (-214964), (-52350), 63918⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨361, 684751, (some ⟨35147, (-474773), (-79934), 207327⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨361, 684751, (some ⟨35147, (-474773), (-79934), 207327⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨321, 647951, (some ⟨(-36561), (-602692), (-55883), 290949⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨321, 647951, (some ⟨(-36561), (-602692), (-55883), 290949⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨65, 573029, (some ⟨(-149524), (-133355), 2552, 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨65, 573029, (some ⟨(-149524), (-133355), 2552, 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-32), 463783, (some ⟨(-56066), (-593491), (-166325), 350073⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-32), 463783, (some ⟨(-56066), (-593491), (-166325), 350073⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-1143), (-123615), (some ⟨3820, (-61124), (-3827), 0⟩)⟩ .empty) ⟨(-908), (-119404), (some ⟨4249, (-57807), (-6030), 0⟩)⟩ .empty) ⟨(-802), (-110626), (some ⟨4230, (-47340), (-13467), 0⟩)⟩ (.node (.node .empty ⟨(-750), (-99236), (some ⟨4679, (-49440), (-23421), 10516⟩)⟩ .empty) ⟨(-710), (-86015), (some ⟨3173, (-51628), (-34749), 23537⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-653), (-52870), (some ⟨(-10596), (-15521), (-56668), 27561⟩)⟩ .empty) ⟨(-634), (-36430), (some ⟨(-22638), 10236, (-62712), 21742⟩)⟩ .empty) ⟨(-619), (-20435), (some ⟨(-27956), 12847, (-73620), 32650⟩)⟩ (.node .empty ⟨(-605), (-12634), (some ⟨(-85721), 13909, (-24970), 0⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-678), (-70150), (some ⟨(-1273), (-41134), (-46995), 30630⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-678), (-70150), (some ⟨(-1273), (-41134), (-46995), 30630⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-581), 1730, (some ⟨(-120133), (-5135), (-3361), 0⟩)⟩ .empty) ⟨(-571), 7696, (some ⟨(-127798), (-4921), (-1180), 0⟩)⟩ .empty) ⟨(-562), 13355, (some ⟨(-133592), (-6932), 0, 0⟩)⟩ (.node .empty ⟨(-553), 18619, (some ⟨(-137485), (-10610), 0, 0⟩)⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-533), 27669, (some ⟨(-162069), (-38704), 22827, 0⟩)⟩ .empty) ⟨(-523), 32417, (some ⟨(-163744), (-40434), 21897, 0⟩)⟩ .empty) ⟨(-510), 35985, (some ⟨(-165745), (-117501), 27932, 36568⟩)⟩ (.node .empty ⟨(-481), 41185, (some ⟨(-163717), (-185913), 29297, 71776⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-543), 23892, (some ⟨(-155420), (-34528), 18639, 0⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-543), 23892, (some ⟨(-155420), (-34528), 18639, 0⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-592), (-3523), (some ⟨(-102494), 6944, (-16046), 0⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-592), (-3523), (some ⟨(-102494), 6944, (-16046), 0⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-424), 51198, (some ⟨(-156769), (-212543), 18849, 93264⟩)⟩ .empty) ⟨(-394), 60573, (some ⟨(-150090), (-229860), 9371, 108785⟩)⟩ .empty) ⟨(-367), 72026, (some ⟨(-145267), (-258897), 0, 134999⟩)⟩ (.node .empty ⟨(-345), 87615, (some ⟨(-134229), (-288528), (-15407), 161589⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-309), 123029, (some ⟨(-99101), (-327977), (-61886), 201511⟩)⟩ .empty) ⟨(-294), 142895, (some ⟨(-85779), (-342554), (-82219), 218471⟩)⟩ .empty) ⟨(-281), 161348, (some ⟨(-76674), (-350955), (-98649), 230482⟩)⟩ (.node .empty ⟨(-270), 179759, (some ⟨(-70819), (-346186), (-111012), 232716⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-326), 104022, (some ⟨(-112942), (-308287), (-41326), 181986⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-326), 104022, (some ⟨(-112942), (-308287), (-41326), 181986⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-252), 213288, (some ⟨(-77333), (-302281), (-115132), 205721⟩)⟩ .empty) ⟨(-245), 225975, (some ⟨(-88313), (-267666), (-107684), 179813⟩)⟩ .empty) ⟨(-238), 237904, (some ⟨(-102413), (-229551), (-96648), 150218⟩)⟩ (.node .empty ⟨(-232), 247977, (some ⟨(-120613), (-208131), (-81140), 126156⟩)⟩ .empty))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-222), 262643, (some ⟨(-147318), (-163395), (-56629), 83054⟩)⟩ .empty) ⟨(-218), 267661, (some ⟨(-162611), (-128828), (-41074), 53736⟩)⟩ .empty) ⟨(-214), 272707, (some ⟨(-174013), (-117686), (-29820), 38746⟩)⟩ (.node .empty ⟨(-210), 277441, (some ⟨(-181614), (-110207), (-22088), 28346⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-227), 255836, (some ⟨(-132870), (-193936), (-70564), 109834⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-227), 255836, (some ⟨(-132870), (-193936), (-70564), 109834⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-260), 197766, (some ⟨(-71387), (-331806), (-116676), 225579⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-260), 197766, (some ⟨(-71387), (-331806), (-116676), 225579⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-454), 45182, (some ⟨(-160722), (-197232), 24934, 80472⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-454), 45182, (some ⟨(-160722), (-197232), 24934, 80472⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-202), 285462, (some ⟨(-187873), (-68919), (-14093), 3448⟩)⟩ .empty) ⟨(-198), 289766, (some ⟨(-190772), (-68003), (-11013), 0⟩)⟩ .empty) ⟨(-194), 294062, (some ⟨(-191367), (-71132), (-10105), 0⟩)⟩ (.node .empty ⟨(-190), 298248, (some ⟨(-192813), (-77032), (-8050), 0⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-182), 306415, (some ⟨(-191315), (-79420), (-8069), 0⟩)⟩ .empty) ⟨(-179), 309448, (some ⟨(-190626), (-80165), (-8143), 0⟩)⟩ .empty) ⟨(-176), 312441, (some ⟨(-189619), (-79990), (-8592), 0⟩)⟩ (.node .empty ⟨(-173), 315457, (some ⟨(-188985), (-81114), (-8513), 0⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-186), 302332, (some ⟨(-191949), (-77812), (-8231), 0⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-186), 302332, (some ⟨(-191949), (-77812), (-8231), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-168), 319342, (some ⟨(-195359), (-76731), (-1947), 0⟩)⟩ .empty) ⟨(-166), 321209, (some ⟨(-194479), (-76632), (-2536), 0⟩)⟩ .empty) ⟨(-164), 323064, (some ⟨(-194419), (-77675), (-2164), 0⟩)⟩ (.node .empty ⟨(-162), 324924, (some ⟨(-193853), (-78029), (-2368), 0⟩)⟩ .empty))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-158), 328492, (some ⟨(-193239), (-78643), (-2251), 0⟩)⟩ .empty) ⟨(-157), 329405, (some ⟨(-193276), (-79266), (-1972), 0⟩)⟩ .empty) ⟨(-156), 330302, (some ⟨(-192962), (-79292), (-2109), 0⟩)⟩ (.node .empty ⟨(-155), 331225, (some ⟨(-192590), (-79360), (-2298), 0⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-160), 326763, (some ⟨(-193664), (-78819), (-2138), 0⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-160), 326763, (some ⟨(-193664), (-78819), (-2138), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-170), 317483, (some ⟨(-196225), (-76785), (-1377), 0⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-170), 317483, (some ⟨(-196225), (-76785), (-1377), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-153), 333015, (some ⟨(-192090), (-79597), (-2419), 0⟩)⟩ .empty) ⟨(-152), 333883, (some ⟨(-191828), (-79581), (-2507), 0⟩)⟩ .empty) ⟨(-151), 334762, (some ⟨(-192430), (-81003), (-1561), 0⟩)⟩ (.node .empty ⟨(-150), 335575, (some ⟨(-192953), (-82093), (-725), 0⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-148), 336853, (some ⟨(-193337), (-81768), 0, 0⟩)⟩ .empty) ⟨(-147), 337764, (some ⟨(-193072), (-82294), 0, 0⟩)⟩ .empty) ⟨(-146), 338579, (some ⟨(-192914), (-82042), 0, 0⟩)⟩ (.node .empty ⟨(-145), 339455, (some ⟨(-192760), (-81792), 0, 0⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-149), 336462, (some ⟨(-192810), (-82529), (-617), 0⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-149), 336462, (some ⟨(-192810), (-82529), (-617), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-143), 341209, (some ⟨(-192467), (-81303), 0, 0⟩)⟩ .empty) ⟨(-142), 342081, (some ⟨(-192328), (-81063), 0, 0⟩)⟩ .empty) ⟨(-141), 342950, (some ⟨(-192193), (-80826), 0, 0⟩)⟩ (.node .empty ⟨(-140), 343818, (some ⟨(-191908), (-81358), 0, 0⟩)⟩ .empty))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-138), 345539, (some ⟨(-191646), (-80896), 0, 0⟩)⟩ .empty) ⟨(-137), 346395, (some ⟨(-191463), (-80929), 0, 0⟩)⟩ .empty) ⟨(-136), 347250, (some ⟨(-191271), (-80996), 0, 0⟩)⟩ (.node .empty ⟨(-135), 348101, (some ⟨(-191148), (-80773), 0, 0⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-139), 344680, (some ⟨(-191775), (-81125), 0, 0⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-139), 344680, (some ⟨(-191775), (-81125), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-144), 340334, (some ⟨(-192611), (-81546), 0, 0⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-144), 340334, (some ⟨(-192611), (-81546), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-154), 332122, (some ⟨(-192273), (-79386), (-2436), 0⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-154), 332122, (some ⟨(-192273), (-79386), (-2436), 0⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-206), 281651, (some ⟨(-183167), (-96377), (-19804), 19962⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-206), 281651, (some ⟨(-183167), (-96377), (-19804), 19962⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-133), 349782, (some ⟨(-196214), (-78439), 4531, 0⟩)⟩ .empty) ⟨(-132), 350583, (some ⟨(-198426), (-77532), 6520, 0⟩)⟩ .empty) ⟨(-131), 351371, (some ⟨(-198371), (-77986), 6688, 0⟩)⟩ (.node .empty ⟨(-130), 352156, (some ⟨(-198131), (-78443), 6685, 0⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-128), 353707, (some ⟨(-203625), (-76448), 11614, 0⟩)⟩ .empty) ⟨(-127), 354490, (some ⟨(-209989), (-73447), 16965, 0⟩)⟩ .empty) ⟨(-126), 355247, (some ⟨(-212159), (-72829), 18896, 0⟩)⟩ (.node .empty ⟨(-125), 355976, (some ⟨(-212273), (-73281), 19137, 0⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-129), 352941, (some ⟨(-198190), (-78830), 6952, 0⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-129), 352941, (some ⟨(-198190), (-78830), 6952, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-123), 357396, (some ⟨(-212642), (-74016), 19720, 0⟩)⟩ .empty) ⟨(-121), 358840, (some ⟨(-213294), (-75488), 20757, 0⟩)⟩ .empty) ⟨(-119), 360242, (some ⟨(-217414), (-74904), 24567, 0⟩)⟩ (.node .empty ⟨(-117), 361511, (some ⟨(-218379), (-77571), 26172, 0⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-111), 365252, (some ⟨(-217167), (-80125), 25975, 0⟩)⟩ .empty) ⟨(-107), 367592, (some ⟨(-215836), (-81467), 25335, 0⟩)⟩ .empty) ⟨(-101), 371555, (some ⟨(-227430), (-90512), 33869, 10586⟩)⟩ (.node .empty ⟨(-86), 376285, (some ⟨(-237651), (-200512), 49767, 71121⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-114), 363483, (some ⟨(-217905), (-79390), 26315, 0⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-114), 363483, (some ⟨(-217905), (-79390), 26315, 0⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-124), 356668, (some ⟨(-212462), (-73423), 19378, 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-124), 356668, (some ⟨(-212462), (-73423), 19378, 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-37), 385188, (some ⟨(-231352), (-251260), 45667, 102212⟩)⟩ .empty) ⟨(-16), 389247, (some ⟨(-224617), (-271650), 40152, 115582⟩)⟩ .empty) ⟨3, 393744, (some ⟨(-217931), (-289283), 34396, 127577⟩)⟩ (.node .empty ⟨19, 398350, (some ⟨(-204430), (-305023), 23283, 137548⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨45, 409912, (some ⟨(-181219), (-373965), 3624, 182020⟩)⟩ .empty) ⟨55, 414969, (some ⟨(-178213), (-421627), 0, 213246⟩)⟩ .empty) ⟨64, 421701, (some ⟨(-169090), (-446817), (-7593), 228045⟩)⟩ (.node .empty ⟨72, 428329, (some ⟨(-159583), (-470061), (-15466), 241963⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨33, 404241, (some ⟨(-193288), (-342171), 13732, 161613⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨33, 404241, (some ⟨(-193288), (-342171), 13732, 161613⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨85, 439816, (some ⟨(-140131), (-498538), (-30900), 258539⟩)⟩ .empty) ⟨90, 444824, (some ⟨(-132856), (-510247), (-36568), 265267⟩)⟩ .empty) ⟨95, 450133, (some ⟨(-124977), (-517766), (-42456), 269199⟩)⟩ (.node .empty ⟨100, 455665, (some ⟨(-117108), (-525003), (-48249), 272968⟩)⟩ .empty))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨108, 464970, (some ⟨(-104285), (-532903), (-57379), 276699⟩)⟩ .empty) ⟨112, 469821, (some ⟨(-96345), (-532712), (-63060), 276811⟩)⟩ .empty) ⟨116, 474792, (some ⟨(-89938), (-530820), (-67187), 275000⟩)⟩ (.node .empty ⟨119, 478604, (some ⟨(-85207), (-529414), (-70200), 273725⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨104, 460253, (some ⟨(-110909), (-531613), (-52798), 276540⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨104, 460253, (some ⟨(-110909), (-531613), (-52798), 276540⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨79, 434341, (some ⟨(-149132), (-487182), (-23929), 252302⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨79, 434341, (some ⟨(-149132), (-487182), (-23929), 252302⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-61), 381166, (some ⟨(-236598), (-226907), 49666, 86943⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-61), 381166, (some ⟨(-236598), (-226907), 49666, 86943⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨125, 486367, (some ⟨(-76381), (-524689), (-75477), 269821⟩)⟩ .empty) ⟨128, 490564, (some ⟨(-72074), (-516670), (-77686), 264397⟩)⟩ .empty) ⟨131, 494782, (some ⟨(-68144), (-509132), (-79567), 259221⟩)⟩ (.node .empty ⟨134, 498958, (some ⟨(-64406), (-502035), (-81290), 254362⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨140, 507099, (some ⟨(-58022), (-479545), (-83276), 239468⟩)⟩ .empty) ⟨144, 512503, (some ⟨(-54519), (-463405), (-83850), 228840⟩)⟩ .empty) ⟨148, 518240, (some ⟨(-51650), (-444079), (-83678), 216351⟩)⟩ (.node .empty ⟨152, 523973, (some ⟨(-47960), (-421592), (-84173), 203232⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨137, 503088, (some ⟨(-60952), (-489402), (-82452), 246152⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨137, 503088, (some ⟨(-60952), (-489402), (-82452), 246152⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨162, 537356, (some ⟨(-46662), (-365789), (-78023), 166813⟩)⟩ .empty) ⟨167, 543122, (some ⟨(-48750), (-331049), (-72115), 144138⟩)⟩ .empty) ⟨171, 547673, (some ⟨(-50837), (-301449), (-66979), 125450⟩)⟩ (.node .empty ⟨175, 551662, (some ⟨(-56258), (-258204), (-58140), 98419⟩)⟩ .empty))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨183, 559158, (some ⟨(-67430), (-194212), (-41357), 56782⟩)⟩ .empty) ⟨187, 562168, (some ⟨(-75098), (-169402), (-31231), 37956⟩)⟩ .empty) ⟨192, 565861, (some ⟨(-78000), (-129737), (-24988), 17468⟩)⟩ (.node .empty ⟨199, 571348, (some ⟨(-77458), (-121468), (-22479), 11706⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨179, 555505, (some ⟨(-60829), (-228139), (-50764), 78946⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨179, 555505, (some ⟨(-60829), (-228139), (-50764), 78946⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨157, 530846, (some ⟨(-46717), (-396098), (-81751), 186386⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨157, 530846, (some ⟨(-46717), (-396098), (-81751), 186386⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨213, 580634, (some ⟨(-75170), (-99776), (-18840), 0⟩)⟩ .empty) ⟨220, 584841, (some ⟨(-71797), (-98854), (-19587), 0⟩)⟩ .empty) ⟨227, 588879, (some ⟨(-68480), (-97885), (-20319), 0⟩)⟩ (.node .empty ⟨235, 592135, (some ⟨(-76151), (-99128), (-9475), 0⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨252, 598320, (some ⟨(-76607), (-101923), (-2418), 0⟩)⟩ .empty) ⟨262, 601464, (some ⟨(-72091), (-100662), (-3228), 0⟩)⟩ .empty) ⟨274, 605504, (some ⟨(-70467), (-96761), (-1073), 0⟩)⟩ (.node .empty ⟨288, 609819, (some ⟨(-67526), (-93410), 0, 0⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨243, 595601, (some ⟨(-75107), (-97198), (-7873), 0⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨243, 595601, (some ⟨(-75107), (-97198), (-7873), 0⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨381, 622009, (some ⟨(-75324), (-112267), 12805, 21926⟩)⟩ .empty) ⟨426, 625830, (some ⟨(-62762), (-141346), 4444, 39511⟩)⟩ .empty) ⟨455, 630293, (some ⟨(-54340), (-168251), 0, 53673⟩)⟩ (.node .empty ⟨476, 635175, (some ⟨(-44853), (-186577), (-5174), 62389⟩)⟩ .empty))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨512, 645225, (some ⟨(-20621), (-200935), (-18184), 67353⟩)⟩ .empty) ⟨530, 651201, (some ⟨(-7913), (-193920), (-23689), 61687⟩)⟩ .empty) ⟨551, 658325, (some ⟨4605, (-169358), (-27075), 46396⟩)⟩ (.node .empty ⟨591, 668244, (some ⟨13207, (-84069), (-20752), 0⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨495, 640149, (some ⟨(-32390), (-197440), (-12241), 67092⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨495, 640149, (some ⟨(-32390), (-197440), (-12241), 67092⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨317, 616709, (some ⟨(-75241), (-83633), 10964, 0⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨317, 616709, (some ⟨(-75241), (-83633), 10964, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨206, 576249, (some ⟨(-78533), (-100496), (-18137), 0⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨206, 576249, (some ⟨(-78533), (-100496), (-18137), 0⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨122, 482470, (some ⟨(-80804), (-527717), (-72873), 272143⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨122, 482470, (some ⟨(-80804), (-527717), (-72873), 272143⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-134), 348954, (some ⟨(-190793), (-81511), 0, 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-134), 348954, (some ⟨(-190793), (-81511), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4ll : Staircase := (.node (.node (.node (.node .empty ⟨(-635), (-47857), (some ⟨(-89787), (-124967), 8411, 40449⟩)⟩ .empty) ⟨(-531), (-8512), (some ⟨(-76610), (-152165), (-23574), 81110⟩)⟩ .empty) ⟨(-469), 45165, (some ⟨(-60116), (-152288), (-69453), 103398⟩)⟩ (.node .empty ⟨(-427), 87494, (some ⟨(-118556), (-61560), (-31858), 22724⟩)⟩ .empty)) ⟨(-397), 114496, (some ⟨(-139319), (-42836), (-17271), 0⟩)⟩ (.node (.node .empty ⟨(-373), 131696, (some ⟨(-147853), (-42886), (-12379), 0⟩)⟩ .empty) ⟨(-354), 142760, (some ⟨(-161214), (-44320), (-2154), 0⟩)⟩ (.node .empty ⟨(-338), 153199, (some ⟨(-165451), (-47398), 0, 0⟩)⟩ .empty)))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node (.node .empty ⟨(-309), 173019, (some ⟨(-187244), (-56251), 18882, 0⟩)⟩ .empty) ⟨(-293), 181958, (some ⟨(-192112), (-62465), 23238, 0⟩)⟩ .empty) ⟨(-273), 191866, (some ⟨(-191613), (-68573), 21942, 1846⟩)⟩ (.node .empty ⟨(-231), 203550, (some ⟨(-200576), (-215859), 35216, 87112⟩)⟩ .empty)) ⟨(-178), 222063, (some ⟨(-186688), (-250609), 20057, 114189⟩)⟩ (.node (.node .empty ⟨(-135), 249832, (some ⟨(-155015), (-301760), (-13417), 154465⟩)⟩ .empty) ⟨(-102), 285480, (some ⟨(-123484), (-349409), (-45338), 186539⟩)⟩ (.node .empty ⟨(-78), 314123, (some ⟨(-102632), (-335281), (-63853), 177887⟩)⟩ .empty)))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-324), 163542, (some ⟨(-167037), (-49056), 0, 0⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-324), 163542, (some ⟨(-167037), (-49056), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node (.node .empty ⟨(-44), 352012, (some ⟨(-101278), (-228754), (-58670), 105836⟩)⟩ .empty) ⟨(-31), 363350, (some ⟨(-115927), (-156126), (-40346), 55181⟩)⟩ .empty) ⟨(-19), 374206, (some ⟨(-131731), (-113025), (-21499), 19658⟩)⟩ (.node .empty ⟨(-8), 384084, (some ⟨(-135543), (-84736), (-14648), 1660⟩)⟩ .empty)) ⟨2, 392389, (some ⟨(-133858), (-83630), (-14156), 0⟩)⟩ (.node (.node .empty ⟨12, 400547, (some ⟨(-130526), (-82917), (-15292), 0⟩)⟩ .empty) ⟨22, 408627, (some ⟨(-127350), (-82464), (-16258), 0⟩)⟩ (.node .empty ⟨32, 416288, (some ⟨(-127325), (-82410), (-14097), 0⟩)⟩ .empty)))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node .empty ⟨55, 430724, (some ⟨(-131923), (-90645), (-2428), 0⟩)⟩ .empty) ⟨69, 440842, (some ⟨(-127692), (-90856), (-2683), 0⟩)⟩ (.node .empty ⟨86, 451950, (some ⟨(-125700), (-90737), 0, 0⟩)⟩ .empty)) ⟨111, 464912, (some ⟨(-128103), (-86674), 7354, 0⟩)⟩ (.node (.node .empty ⟨176, 482529, (some ⟨(-141662), (-139363), 26967, 36085⟩)⟩ .empty) ⟨258, 500007, (some ⟨(-106367), (-235207), 0, 96761⟩)⟩ (.node .empty ⟨345, 556864, (some ⟨(-36368), (-223373), (-38057), 81196⟩)⟩ .empty)))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨43, 423281, (some ⟨(-129128), (-88917), (-8693), 0⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨43, 423281, (some ⟨(-129128), (-88917), (-8693), 0⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-59), 336053, (some ⟨(-96896), (-293116), (-66667), 148933⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-59), 336053, (some ⟨(-96896), (-293116), (-66667), 148933⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box003
