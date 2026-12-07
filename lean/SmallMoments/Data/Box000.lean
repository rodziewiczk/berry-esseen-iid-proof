module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-10000),(-5000),10000,11000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1ll : Staircase := (.node (.node (.node (.node .empty ⟨(-76), (-44673), (some ⟨(-14182), (-56728), 14497, 0⟩)⟩ .empty) ⟨(-47), (-44664), (some ⟨(-14067), (-56703), 14415, 0⟩)⟩ .empty) ⟨(-40), (-44354), (some ⟨(-23183), (-100975), 24362, 32300⟩)⟩ (.node .empty ⟨(-38), (-44185), (some ⟨(-28658), (-124820), 30115, 49602⟩)⟩ .empty)) ⟨(-31), (-42884), (some ⟨(-70661), (-307770), 74256, 182355⟩)⟩ (.node (.node .empty ⟨(-28), (-41479), (some ⟨(-116702), (-508303), 122638, 327867⟩)⟩ .empty) ⟨(-26), (-39731), (some ⟨(-173438), (-755418), 182260, 507179⟩)⟩ (.node .empty ⟨(-24), (-36554), (some ⟨(-276817), (-1205690), 290897, 833907⟩)⟩ .empty)))
private theorem g1ll_ok : g1ll.pass checker1 = true := by decide +kernel
def g1lr : Staircase := (.node (.node (.node (.node .empty ⟨(-22), (-29966), (some ⟨(-491211), (-2139496), 516196, 1511499⟩)⟩ .empty) ⟨(-21), (-23728), (some ⟨(-694087), (-3023136), 729392, 2152689⟩)⟩ .empty) ⟨(-20), (-13852), (some ⟨(-742086), (-3562012), 802866, 2559864⟩)⟩ (.node .empty ⟨(-19), 3360, (some ⟨(-1151254), (-5526021), 1245548, 3993903⟩)⟩ .empty)) ⟨(-18), 34821, (some ⟨(-1334456), (-7100314), 1488507, 5178054⟩)⟩ (.node (.node .empty ⟨(-17), 99670, (some ⟨(-1521289), (-9127732), 1751990, 6726257⟩)⟩ .empty) ⟨(-16), 206534, (some ⟨(-237230), (-3765076), 330896, 2934055⟩)⟩ (.node .empty ⟨(-15), 262086, (some ⟨(-647209), (-344027), 288334, 306385⟩)⟩ .empty)))
private theorem g1lr_ok : g1lr.pass checker1 = true := by decide +kernel
def g1l : Staircase := .node g1ll ⟨(-23), (-33915), (some ⟨(-362759), (-1580016), 381210, 1105527⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-23), (-33915), (some ⟨(-362759), (-1580016), 381210, 1105527⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rl : Staircase := (.node (.node (.node (.node .empty ⟨(-13), 262969, (some ⟨(-716325), (-552678), 353818, 453958⟩)⟩ .empty) ⟨(-10), 263502, (some ⟨(-740439), (-647884), 378447, 522587⟩)⟩ .empty) ⟨(-9), 263719, (some ⟨(-748266), (-676741), 386237, 543338⟩)⟩ (.node .empty ⟨(-5), 264960, (some ⟨(-792958), (-867830), 432979, 681796⟩)⟩ .empty)) ⟨(-3), 266003, (some ⟨(-830482), (-1017926), 471337, 790199⟩)⟩ (.node (.node .empty ⟨(-1), 267714, (some ⟨(-892041), (-1264165), 534265, 968038⟩)⟩ .empty) ⟨0, 269056, (some ⟨(-940408), (-1457633), 583706, 1107765⟩)⟩ (.node .empty ⟨1, 270997, (some ⟨(-1010271), (-1737086), 655122, 1309592⟩)⟩ .empty)))
private theorem g1rl_ok : g1rl.pass checker1 = true := by decide +kernel
def g1rr : Staircase := (.node (.node (.node (.node .empty ⟨3, 278066, (some ⟨(-1264771), (-2755084), 915277, 2044813⟩)⟩ .empty) ⟨4, 284745, (some ⟨(-1505185), (-3716738), 1161033, 2739341⟩)⟩ .empty) ⟨5, 296138, (some ⟨(-1915367), (-5357467), 1580331, 3924312⟩)⟩ (.node .empty ⟨6, 315743, (some ⟨(-2122207), (-6808506), 1686089, 4738406⟩)⟩ .empty)) ⟨7, 355586, (some ⟨(-3227965), (-11642247), 2746826, 8075425⟩)⟩ (.node (.node .empty ⟨8, 466390, (some ⟨(-6303143), (-25085169), 5696801, 17355873⟩)⟩ .empty) ⟨9, 715882, (some ⟨(-1730069), (-9726270), 1043946, 5682201⟩)⟩ (.node .empty ⟨128, 755327, (some ⟨(-14182), (-56728), 14497, 0⟩)⟩ .empty)))
private theorem g1rr_ok : g1rr.pass checker1 = true := by decide +kernel
def g1r : Staircase := .node g1rl ⟨2, 273828, (some ⟨(-1112187), (-2144747), 759302, 1604014⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨2, 273828, (some ⟨(-1112187), (-2144747), 759302, 1604014⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-14), 262746, (some ⟨(-704681), (-510638), 342241, 423824⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-14), 262746, (some ⟨(-704681), (-510638), 342241, 423824⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2lll : Staircase := (.node (.node (.node .empty ⟨(-63), (-89146), (some ⟨(-14188), (-56726), 14499, 0⟩)⟩ .empty) ⟨(-42), (-84851), (some ⟨(-50148), (-238672), 52963, 134358⟩)⟩ .empty) ⟨(-37), (-73896), (some ⟨(-163028), (-828854), 174937, 570963⟩)⟩ (.node .empty ⟨(-35), (-55384), (some ⟨(-309325), (-1646741), 335412, 1179173⟩)⟩ .empty))
private theorem g2lll_ok : g2lll.pass checker2 = true := by decide +kernel
def g2llr : Staircase := (.node (.node (.node .empty ⟨(-33), (-9011), (some ⟨(-23084), (-657621), 22223, 504443⟩)⟩ .empty) ⟨(-32), 15249, (some ⟨(-57366), (-238960), 0, 204004⟩)⟩ .empty) ⟨(-30), 28996, (some ⟨(-276602), (-224778), 138034, 158329⟩)⟩ (.node .empty ⟨(-23), 31664, (some ⟨(-304230), (-341275), 166667, 242807⟩)⟩ .empty))
private theorem g2llr_ok : g2llr.pass checker2 = true := by decide +kernel
def g2ll : Staircase := .node g2lll ⟨(-34), (-36949), (some ⟨(-231229), (-1572120), 263094, 1146827⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-34), (-36949), (some ⟨(-231229), (-1572120), 263094, 1146827⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lr : Staircase := (.node (.node (.node (.node .empty ⟨(-19), 34528, (some ⟨(-331214), (-485689), 197044, 348771⟩)⟩ .empty) ⟨(-15), 42466, (some ⟨(-418078), (-918560), 292429, 665249⟩)⟩ .empty) ⟨(-14), 47134, (some ⟨(-460975), (-1142638), 339205, 827662⟩)⟩ (.node .empty ⟨(-13), 54302, (some ⟨(-518699), (-1468556), 400048, 1058175⟩)⟩ .empty)) ⟨(-12), 65548, (some ⟨(-604246), (-1964797), 490406, 1408576⟩)⟩ (.node (.node .empty ⟨(-11), 84180, (some ⟨(-727185), (-2741995), 617557, 1948974⟩)⟩ .empty) ⟨(-10), 117195, (some ⟨(-863902), (-3854513), 756067, 2706108⟩)⟩ (.node .empty ⟨(-9), 183157, (some ⟨(-614724), (-3894718), 494804, 2654104⟩)⟩ .empty)))
private theorem g2lr_ok : g2lr.pass checker2 = true := by decide +kernel
def g2l : Staircase := .node g2ll ⟨(-20), 33522, (some ⟨(-331492), (-459904), 195298, 328891⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-20), 33522, (some ⟨(-331492), (-459904), 195298, 328891⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rl : Staircase := (.node (.node (.node (.node .empty ⟨(-7), 384541, (some ⟨(-276373), (-758209), 0, 389567⟩)⟩ .empty) ⟨(-6), 406398, (some ⟨(-399038), (-212110), 177773, 173192⟩)⟩ .empty) ⟨(-4), 407482, (some ⟨(-440861), (-340144), 217757, 263632⟩)⟩ (.node .empty ⟨0, 408405, (some ⟨(-459817), (-415864), 237347, 318093⟩)⟩ .empty)) ⟨4, 409927, (some ⟨(-486050), (-531944), 265398, 402056⟩)⟩ (.node (.node .empty ⟨5, 411074, (some ⟨(-495834), (-572421), 275619, 431233⟩)⟩ .empty) ⟨6, 411204, (some ⟨(-507968), (-622620), 288295, 467419⟩)⟩ (.node .empty ⟨8, 413305, (some ⟨(-544214), (-772531), 326154, 575482⟩)⟩ .empty)))
private theorem g2rl_ok : g2rl.pass checker2 = true := by decide +kernel
def g2rr : Staircase := (.node (.node (.node (.node .empty ⟨12, 428267, (some ⟨(-842096), (-1996606), 635080, 1457270⟩)⟩ .empty) ⟨13, 438398, (some ⟨(-1021445), (-2772631), 814890, 2002157⟩)⟩ .empty) ⟨14, 455159, (some ⟨(-1134503), (-3542472), 887581, 2449988⟩)⟩ (.node .empty ⟨15, 485859, (some ⟨(-1635817), (-5794427), 1377055, 4002709⟩)⟩ .empty)) ⟨16, 549191, (some ⟨(-1670380), (-6958779), 1304466, 4524790⟩)⟩ (.node (.node .empty ⟨17, 665143, (some ⟨(-846349), (-4680279), 483407, 2691312⟩)⟩ .empty) ⟨18, 703806, (some ⟨(-75307), (-605059), 0, 256582⟩)⟩ (.node .empty ⟨94, 710654, (some ⟨(-14182), (-56728), 14497, 0⟩)⟩ .empty)))
private theorem g2rr_ok : g2rr.pass checker2 = true := by decide +kernel
def g2r : Staircase := .node g2rl ⟨11, 422058, (some ⟨(-718461), (-1487126), 507159, 1090845⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨11, 422058, (some ⟨(-718461), (-1487126), 507159, 1090845⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-8), 297600, (some ⟨(-306684), (-3916531), 164570, 2571104⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-8), 297600, (some ⟨(-306684), (-3916531), 164570, 2571104⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 7 c d
def g3ll : Staircase := (.node (.node (.node (.node .empty ⟨(-96), (-87089), none⟩ .empty) ⟨(-95), (-86365), none⟩ .empty) ⟨(-94), (-85620), none⟩ (.node .empty ⟨(-93), (-84852), none⟩ .empty)) ⟨(-45), (-84114), (some ⟨(-115089), (-122779), 62065, 62025⟩)⟩ (.node (.node .empty ⟨(-32), (-67802), (some ⟨(-181667), (-469956), 134866, 317905⟩)⟩ .empty) ⟨(-28), (-41899), (some ⟨(-304702), (-1245287), 265096, 872171⟩)⟩ (.node .empty ⟨(-27), (-24533), (some ⟨(-374522), (-1745766), 337814, 1225198⟩)⟩ .empty)))
private theorem g3ll_ok : g3ll.pass checker3 = true := by decide +kernel
def g3lr : Staircase := (.node (.node (.node .empty ⟨(-25), 39890, (some ⟨(-60322), (-1099808), 0, 737908⟩)⟩ .empty) ⟨(-24), 87799, (some ⟨(-91354), (-911722), 0, 619556⟩)⟩ (.node .empty ⟨(-23), 118957, (some ⟨(-168381), (-45377), 0, 1197⟩)⟩ .empty)) ⟨(-22), 129155, (some ⟨(-324015), (-218272), 153639, 162517⟩)⟩ (.node (.node .empty ⟨(-15), 132729, (some ⟨(-355596), (-337011), 185300, 247968⟩)⟩ .empty) ⟨(-11), 134949, (some ⟨(-378352), (-433151), 209129, 317461⟩)⟩ (.node .empty ⟨(-5), 153682, (some ⟨(-508589), (-1095155), 340982, 778991⟩)⟩ .empty)))
private theorem g3lr_ok : g3lr.pass checker3 = true := by decide +kernel
def g3l : Staircase := .node g3ll ⟨(-26), (-4989), (some ⟨(-256977), (-1640592), 218005, 1140002⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-26), (-4989), (some ⟨(-256977), (-1640592), 218005, 1140002⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rl : Staircase := (.node (.node (.node .empty ⟨(-3), 179860, (some ⟨(-635283), (-1905679), 460980, 1320114⟩)⟩ .empty) ⟨(-2), 209033, (some ⟨(-776282), (-2804051), 597052, 1923078⟩)⟩ (.node .empty ⟨(-1), 262494, (some ⟨(-762178), (-3563068), 563631, 2360588⟩)⟩ .empty)) ⟨0, 352703, (some ⟨(-390689), (-3220866), 188013, 2008217⟩)⟩ (.node (.node .empty ⟨1, 436824, (some ⟨(-278088), (-1496495), 21601, 789870⟩)⟩ .empty) ⟨2, 470245, (some ⟨(-176102), (-107932), 4042, 0⟩)⟩ (.node .empty ⟨3, 478276, (some ⟨(-246147), (-130840), 109659, 91136⟩)⟩ .empty)))
private theorem g3rl_ok : g3rl.pass checker3 = true := by decide +kernel
def g3rr : Staircase := (.node (.node (.node .empty ⟨16, 484829, (some ⟨(-328068), (-452450), 194443, 321625⟩)⟩ .empty) ⟨20, 494447, (some ⟨(-454146), (-1027957), 320814, 720126⟩)⟩ (.node .empty ⟨23, 532838, (some ⟨(-810131), (-2820168), 656174, 1910264⟩)⟩ .empty)) ⟨24, 568513, (some ⟨(-707266), (-2944407), 504631, 1843485⟩)⟩ (.node (.node .empty ⟨25, 626108, (some ⟨(-394928), (-2151518), 201554, 1193216⟩)⟩ .empty) ⟨26, 654970, (some ⟨(-76969), (-585957), 0, 246381⟩)⟩ (.node .empty ⟨60, 665981, (some ⟨(-14182), (-56728), 14497, 0⟩)⟩ .empty)))
private theorem g3rr_ok : g3rr.pass checker3 = true := by decide +kernel
def g3r : Staircase := .node g3rl ⟨12, 481439, (some ⟨(-293366), (-306025), 157722, 216192⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨12, 481439, (some ⟨(-293366), (-306025), 157722, 216192⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-4), 163292, (some ⟨(-552703), (-1389340), 382910, 975236⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-4), 163292, (some ⟨(-552703), (-1389340), 382910, 975236⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 7 c d
def g4l : Staircase := (.node (.node (.node .empty ⟨(-27), (-27079), (some ⟨(-226572), (-316473), 131337, 215775⟩)⟩ .empty) ⟨(-20), 11739, (some ⟨(-318512), (-1040562), 224043, 711786⟩)⟩ .empty) ⟨(-17), 99606, (some ⟨(-170814), (-1519180), 62918, 975557⟩)⟩ (.node (.node .empty ⟨(-16), 150526, (some ⟨(-134162), (-1290684), 0, 799774⟩)⟩ .empty) ⟨(-15), 193865, (some ⟨(-172832), (-462891), 0, 243439⟩)⟩ .empty))
private theorem g4l_ok : g4l.pass checker4 = true := by decide +kernel
def g4r : Staircase := (.node (.node (.node .empty ⟨(-6), 223020, (some ⟨(-327929), (-310751), 170878, 225459⟩)⟩ .empty) ⟨3, 264055, (some ⟨(-446684), (-911475), 290801, 641760⟩)⟩ .empty) ⟨7, 333463, (some ⟨(-513840), (-2233180), 318172, 1412288⟩)⟩ (.node (.node .empty ⟨9, 454296, (some ⟨(-280854), (-1616555), 62880, 869052⟩)⟩ .empty) ⟨20, 508769, (some ⟨(-179168), (-182809), 95655, 113303⟩)⟩ .empty))
private theorem g4r_ok : g4r.pass checker4 = true := by decide +kernel
def g4 : Staircase := .node g4l ⟨(-14), 212538, (some ⟨(-217614), (-70534), 49036, 19936⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-14), 212538, (some ⟨(-217614), (-70534), 49036, 19936⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box000
