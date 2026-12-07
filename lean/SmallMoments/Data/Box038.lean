module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box038
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨10000,15000,17000,20000⟩
def d : ℤ := 24
def c : ℤ := 40970
def checker1 := pointPass box start 0 8 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-384), (-66536), none⟩ .empty) ⟨(-383), (-66519), none⟩ .empty) ⟨(-107), (-66513), (some ⟨4306, (-6459), (-6216), (-32833)⟩)⟩ (.node .empty ⟨(-88), (-65480), (some ⟨5676, (-8514), (-8193), (-30244)⟩)⟩ .empty))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-72), (-61788), (some ⟨10128, (-14955), (-15572), (-20964)⟩)⟩ .empty) ⟨(-68), (-60178), (some ⟨12186, (-17995), (-18737), (-16898)⟩)⟩ .empty) ⟨(-65), (-58694), (some ⟨13205, (-19207), (-21608), (-13687)⟩)⟩ (.node .empty ⟨(-62), (-56883), (some ⟨15519, (-22239), (-25240), (-9238)⟩)⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-78), (-63572), (some ⟨8351, (-12527), (-12056), (-25187)⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-78), (-63572), (some ⟨8351, (-12527), (-12056), (-25187)⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-57), (-52825), (some ⟨19207, (-27201), (-33051), 0⟩)⟩ .empty) ⟨(-55), (-50239), (some ⟨15421, (-18470), (-36135), 0⟩)⟩ .empty) ⟨(-53), (-46396), (some ⟨12903, (-14240), (-39784), 2354⟩)⟩ (.node .empty ⟨(-51), (-41821), (some ⟨14625, (-15955), (-44924), 7880⟩)⟩ .empty))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-47), (-30063), (some ⟨14448, (-15244), (-57009), 19729⟩)⟩ .empty) ⟨(-45), (-22482), (some ⟨14081, (-14534), (-64642), 27144⟩)⟩ .empty) ⟨(-43), (-13429), (some ⟨13781, (-14074), (-73763), 36145⟩)⟩ (.node .empty ⟨(-42), (-8220), (some ⟨14870, (-15028), (-79372), 41946⟩)⟩ .empty))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-49), (-36428), (some ⟨14466, (-15602), (-50468), 13325⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-49), (-36428), (some ⟨14466, (-15602), (-50468), 13325⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-59), (-54635), (some ⟨18253, (-26157), (-29687), (-3647)⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-59), (-54635), (some ⟨18253, (-26157), (-29687), (-3647)⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-40), 3799, (some ⟨11523, (-11287), (-90401), 52051⟩)⟩ .empty) ⟨(-39), 10761, (some ⟨12458, (-12204), (-97741), 59604⟩)⟩ .empty) ⟨(-38), 18454, (some ⟨7927, (-7535), (-103784), 64536⟩)⟩ (.node .empty ⟨(-37), 26971, (some ⟨8614, (-8107), (-112587), 73452⟩)⟩ .empty))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-35), 46978, (some ⟨4761, (-4312), (-131048), 91030⟩)⟩ .empty) ⟨(-34), 58736, (some ⟨1374, (-1199), (-141317), 100606⟩)⟩ .empty) ⟨(-33), 71931, (some ⟨0, 0, (-153869), 112899⟩)⟩ (.node .empty ⟨(-32), 86810, (some ⟨0, 0, (-168750), 127780⟩)⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-36), 36438, (some ⟨4367, (-3993), (-120338), 80258⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-36), 36438, (some ⟨4367, (-3993), (-120338), 80258⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrr : Staircase := (.node (.node (.node (.node .empty ⟨(-30), 122860, (some ⟨0, 0, (-204800), 163830⟩)⟩ .empty) ⟨(-29), 144786, (some ⟨0, 0, (-226725), 185755⟩)⟩ .empty) ⟨(-28), 169956, (some ⟨0, 0, (-251895), 210925⟩)⟩ (.node .empty ⟨(-27), 198993, (some ⟨0, 0, (-280933), 239963⟩)⟩ .empty)) ⟨(-26), 232671, (some ⟨0, 0, (-314611), 273641⟩)⟩ (.node (.node .empty ⟨(-25), 271955, (some ⟨0, 0, (-353894), 312924⟩)⟩ .empty) ⟨(-24), 318060, (some ⟨(-359030), 179515, (-40970), 0⟩)⟩ (.node .empty ⟨(-23), 338451, (some ⟨(-379105), 181970, (-40970), 0⟩)⟩ .empty)))
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by decide +kernel
def g1lr : Staircase := .node g1lrl ⟨(-31), 103674, (some ⟨0, 0, (-185613), 144643⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-31), 103674, (some ⟨0, 0, (-185613), 144643⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-41), (-2496), (some ⟨13046, (-13046), (-84572), 46670⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-41), (-2496), (some ⟨13046, (-13046), (-84572), 46670⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-21), 383449, none⟩ .empty) ⟨(-20), 402483, none⟩ .empty) ⟨(-19), 422134, none⟩ (.node .empty ⟨(-18), 442351, none⟩ .empty))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-16), 484198, none⟩ .empty) ⟨(-15), 505632, none⟩ .empty) ⟨(-14), 527243, none⟩ (.node .empty ⟨(-13), 548875, none⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-17), 463068, none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-17), 463068, none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨(-11), 578430, (some ⟨(-333464), (-133790), 25619, 1⟩)⟩ .empty) ⟨(-10), 585584, (some ⟨(-301762), (-157276), 22683, 4452⟩)⟩ .empty) ⟨(-9), 590883, (some ⟨(-264314), (-201739), 17024, 20076⟩)⟩ (.node .empty ⟨(-8), 594895, (some ⟨(-240300), (-226569), 10581, 31403⟩)⟩ .empty))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨(-4), 608339, (some ⟨(-208804), (-258755), 0, 47557⟩)⟩ .empty) ⟨(-2), 617105, (some ⟨(-207194), (-267335), 0, 49951⟩)⟩ .empty) ⟨0, 627468, (some ⟨(-185263), (-269474), (-5700), 51320⟩)⟩ (.node .empty ⟨2, 638443, (some ⟨(-159773), (-274675), (-13273), 55603⟩)⟩ .empty))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨(-6), 601333, (some ⟨(-210303), (-251633), 0, 45580⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-6), 601333, (some ⟨(-210303), (-251633), 0, 45580⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-12), 570351, none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-12), 570351, none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨5, 655568, (some ⟨(-116481), (-264955), (-23945), 54674⟩)⟩ .empty) ⟨6, 661342, (some ⟨(-102340), (-259082), (-26989), 53337⟩)⟩ .empty) ⟨7, 667034, (some ⟨(-87586), (-249924), (-29700), 50694⟩)⟩ (.node .empty ⟨8, 672662, (some ⟨(-75902), (-240008), (-30791), 46798⟩)⟩ .empty))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨10, 683432, (some ⟨(-48744), (-215634), (-34434), 39542⟩)⟩ .empty) ⟨11, 688512, (some ⟨(-38287), (-200068), (-34045), 33460⟩)⟩ .empty) ⟨12, 693287, (some ⟨(-26908), (-184807), (-34590), 28701⟩)⟩ (.node .empty ⟨13, 697755, (some ⟨(-16683), (-167400), (-34311), 22996⟩)⟩ .empty))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨9, 678150, (some ⟨(-62044), (-228840), (-32888), 43572⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨9, 678150, (some ⟨(-62044), (-228840), (-32888), 43572⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrr : Staircase := (.node (.node (.node (.node .empty ⟨15, 705900, (some ⟨(-4875), (-158531), (-34825), 20379⟩)⟩ .empty) ⟨16, 710143, (some ⟨2250, (-162914), (-37910), 24046⟩)⟩ .empty) ⟨17, 714533, (some ⟨7849, (-166726), (-39674), 26329⟩)⟩ (.node .empty ⟨18, 718646, (some ⟨8945, (-98403), (-24756), 1⟩)⟩ .empty)) ⟨19, 721175, (some ⟨13568, (-93240), (-25713), 1⟩)⟩ (.node (.node .empty ⟨20, 723492, (some ⟨17598, (-88041), (-26663), 0⟩)⟩ .empty) ⟨21, 725613, (some ⟨20630, (-84887), (-27252), 1⟩)⟩ (.node .empty ⟨22, 727556, (some ⟨23375, (-81834), (-27818), 1⟩)⟩ .empty)))
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by decide +kernel
def g1rr : Staircase := .node g1rrl ⟨14, 701804, (some ⟨(-10006), (-155012), (-33253), 18327⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨14, 701804, (some ⟨(-10006), (-155012), (-33253), 18327⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨4, 649818, (some ⟨(-129287), (-267283), (-20846), 54660⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨4, 649818, (some ⟨(-129287), (-267283), (-20846), 54660⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-22), 359456, (some ⟨(-399146), 184221, (-40970), 0⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-22), 359456, (some ⟨(-399146), 184221, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 8 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-131), (-132988), (some ⟨4289, (-6434), (-6191), (-32865)⟩)⟩ .empty) ⟨(-108), (-131911), (some ⟨3217, (-4519), (-6220), (-33426)⟩)⟩ (.node .empty ⟨(-96), (-129280), (some ⟨2659, (-4919), (-7808), (-31637)⟩)⟩ .empty)) ⟨(-88), (-125201), (some ⟨3160, (-7080), (-11028), (-27681)⟩)⟩ (.node (.node .empty ⟨(-83), (-123441), (some ⟨2502, (-6867), (-13976), (-24767)⟩)⟩ .empty) ⟨(-80), (-121411), (some ⟨2712, (-8029), (-16432), (-21914)⟩)⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-75), (-116044), (some ⟨3518, (-10825), (-22053), (-15402)⟩)⟩ .empty) ⟨(-73), (-113255), (some ⟨1895, (-9039), (-24501), (-13434)⟩)⟩ (.node .empty ⟨(-71), (-110061), (some ⟨1959, (-10083), (-27841), (-9729)⟩)⟩ .empty)) ⟨(-69), (-106918), (some ⟨1982, (-11196), (-31793), (-5384)⟩)⟩ (.node (.node .empty ⟨(-67), (-101696), (some ⟨1, (-9435), (-35866), (-1749)⟩)⟩ .empty) ⟨(-65), (-96340), (some ⟨(-6137), (-1945), (-39297), (-420)⟩)⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-77), (-118442), (some ⟨3146, (-9498), (-19539), (-18353)⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-77), (-118442), (some ⟨3146, (-9498), (-19539), (-18353)⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-62), (-83705), (some ⟨(-14119), 4335, (-46533), 5563⟩)⟩ .empty) ⟨(-61), (-78180), (some ⟨(-15573), 4695, (-50035), 9065⟩)⟩ (.node .empty ⟨(-60), (-72216), (some ⟨(-17585), 5501, (-53680), 12710⟩)⟩ .empty)) ⟨(-59), (-65594), (some ⟨(-19340), 5970, (-57912), 16942⟩)⟩ (.node (.node .empty ⟨(-58), (-58401), (some ⟨(-21280), 6522, (-62576), 21606⟩)⟩ .empty) ⟨(-57), (-50327), (some ⟨(-23444), 7192, (-67716), 26746⟩)⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-55), (-31930), (some ⟨(-29848), 10129, (-78923), 37953⟩)⟩ .empty) ⟨(-54), (-21287), (some ⟨(-33319), 11650, (-85592), 44622⟩)⟩ .empty) ⟨(-53), (-9725), (some ⟨(-37238), 13486, (-92954), 51984⟩)⟩ (.node (.node .empty ⟨(-52), 2914, (some ⟨(-41752), 15790, (-101027), 60057⟩)⟩ .empty) ⟨(-51), 16769, (some ⟨(-46455), 18037, (-110288), 69318⟩)⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-56), (-41661), (some ⟨(-26602), 8680, (-72973), 32003⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-56), (-41661), (some ⟨(-26602), 8680, (-72973), 32003⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-63), (-88697), (some ⟨(-12756), 3988, (-43355), 2385⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-63), (-88697), (some ⟨(-12756), 3988, (-43355), 2385⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-49), 47247, (some ⟨(-148954), 69207, (-40970), 0⟩)⟩ .empty) ⟨(-48), 58685, (some ⟨(-159833), 71612, (-40970), 0⟩)⟩ (.node .empty ⟨(-47), 70354, (some ⟨(-170670), 73817, (-40970), 0⟩)⟩ .empty)) ⟨(-46), 82242, (some ⟨(-181435), 75831, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-45), 94611, (some ⟨(-195190), 78961, (-36383), (-4587)⟩)⟩ .empty) ⟨(-44), 107443, (some ⟨(-207503), 83651, (-35107), (-5863)⟩)⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-42), 133075, (some ⟨(-237994), 96024, (-25661), (-15309)⟩)⟩ .empty) ⟨(-41), 143843, (some ⟨(-262984), 106243, (-6499), (-34471)⟩)⟩ .empty) ⟨(-40), 155993, (some ⟨(-275695), 111504, (-4224), (-36746)⟩)⟩ (.node (.node .empty ⟨(-39), 168092, (some ⟨(-288639), 116490, (-1794), (-39176)⟩)⟩ .empty) ⟨(-38), 180254, (some ⟨(-300747), 119711, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-43), 120300, (some ⟨(-220709), 89050, (-33213), (-7757)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-43), 120300, (some ⟨(-220709), 89050, (-33213), (-7757)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-36), 206148, (some ⟨(-320699), 119711, 0, (-40970)⟩)⟩ .empty) ⟨(-35), 219718, (some ⟨(-330675), 119711, 0, (-40970)⟩)⟩ (.node .empty ⟨(-34), 233728, (some ⟨(-340396), 119328, 0, (-40970)⟩)⟩ .empty)) ⟨(-33), 248119, (some ⟨(-350340), 119328, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-32), 263059, (some ⟨(-358565), 117157, 0, (-40970)⟩)⟩ .empty) ⟨(-31), 278185, (some ⟨(-367916), 116708, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-29), 309397, (some ⟨(-383083), 112622, 0, (-40970)⟩)⟩ .empty) ⟨(-28), 325234, (some ⟨(-388769), 109334, 0, (-40970)⟩)⟩ .empty) ⟨(-27), 341666, (some ⟨(-395008), 107036, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-26), 358482, (some ⟨(-402360), 105822, 0, (-40970)⟩)⟩ .empty) ⟨(-25), 375516, (some ⟨(-401751), 99264, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-30), 293683, (some ⟨(-374376), 113300, 0, (-40970)⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-30), 293683, (some ⟨(-374376), 113300, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-37), 192993, (some ⟨(-310723), 119711, 0, (-40970)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-37), 192993, (some ⟨(-310723), 119711, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-50), 32133, (some ⟨(-52070), 21104, (-120338), 79368⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-50), 32133, (some ⟨(-52070), 21104, (-120338), 79368⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-23), 388142, (some ⟨(-269049), (-114974), 16632, 0⟩)⟩ .empty) ⟨(-22), 394199, (some ⟨(-263526), (-116560), 15051, 0⟩)⟩ (.node .empty ⟨(-21), 399666, (some ⟨(-252523), (-117634), 12005, 0⟩)⟩ .empty)) ⟨(-20), 405789, (some ⟨(-247798), (-118723), 10705, 0⟩)⟩ (.node (.node .empty ⟨(-19), 411904, (some ⟨(-239604), (-123534), 7980, 2367⟩)⟩ .empty) ⟨(-18), 418601, (some ⟨(-237538), (-128740), 6936, 4623⟩)⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-16), 430454, (some ⟨(-223432), (-142581), 0, 13447⟩)⟩ .empty) ⟨(-15), 436525, (some ⟨(-220783), (-141109), 0, 11727⟩)⟩ (.node .empty ⟨(-14), 442705, (some ⟨(-218805), (-142464), 0, 11337⟩)⟩ .empty)) ⟨(-13), 449392, (some ⟨(-217439), (-144265), 0, 11222⟩)⟩ (.node (.node .empty ⟨(-12), 456431, (some ⟨(-214389), (-143392), 0, 9718⟩)⟩ .empty) ⟨(-11), 463503, (some ⟨(-210898), (-143023), 0, 8388⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-17), 424549, (some ⟨(-226399), (-136258), 1911, 9987⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-17), 424549, (some ⟨(-226399), (-136258), 1911, 9987⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-9), 477860, (some ⟨(-200218), (-138489), 0, 3870⟩)⟩ .empty) ⟨(-8), 484837, (some ⟨(-193527), (-134221), 0, 848⟩)⟩ (.node .empty ⟨(-7), 491805, (some ⟨(-188775), (-134608), (-99), 0⟩)⟩ .empty)) ⟨(-6), 498621, (some ⟨(-179819), (-133605), (-1982), 0⟩)⟩ (.node (.node .empty ⟨(-5), 505519, (some ⟨(-173833), (-134567), (-2756), 0⟩)⟩ .empty) ⟨(-4), 512244, (some ⟨(-168275), (-136137), (-3238), 0⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-2), 525090, (some ⟨(-152671), (-135423), (-5810), 0⟩)⟩ .empty) ⟨(-1), 530955, (some ⟨(-149744), (-140957), (-4669), 0⟩)⟩ .empty) ⟨0, 536579, (some ⟨(-141723), (-140980), (-5755), 0⟩)⟩ (.node (.node .empty ⟨1, 542586, (some ⟨(-132469), (-138876), (-7545), 0⟩)⟩ .empty) ⟨2, 548364, (some ⟨(-123586), (-136660), (-9242), 0⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-3), 518776, (some ⟨(-161098), (-136494), (-4257), 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-3), 518776, (some ⟨(-161098), (-136494), (-4257), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-10), 470535, (some ⟨(-206943), (-143112), 0, 7211⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-10), 470535, (some ⟨(-206943), (-143112), 0, 7211⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨4, 559310, (some ⟨(-106817), (-131722), (-12454), 0⟩)⟩ .empty) ⟨5, 563858, (some ⟨(-98952), (-129019), (-13973), 0⟩)⟩ (.node .empty ⟨6, 568019, (some ⟨(-91469), (-126267), (-15410), 0⟩)⟩ .empty)) ⟨7, 573523, (some ⟨(-87448), (-109712), (-12327), (-7780)⟩)⟩ (.node (.node .empty ⟨8, 578035, (some ⟨(-82041), (-104192), (-12263), (-9632)⟩)⟩ .empty) ⟨9, 582120, (some ⟨(-74228), (-109152), (-15554), (-5677)⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨11, 589355, (some ⟨(-67930), (-93161), (-12231), (-11796)⟩)⟩ .empty) ⟨12, 593117, (some ⟨(-64776), (-88331), (-11237), (-13661)⟩)⟩ .empty) ⟨13, 596664, (some ⟨(-60913), (-85436), (-11232), (-14229)⟩)⟩ (.node (.node .empty ⟨15, 603189, (some ⟨(-54694), (-79023), (-10406), (-16254)⟩)⟩ .empty) ⟨17, 609009, (some ⟨(-48293), (-74868), (-10535), (-16950)⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨10, 586292, (some ⟨(-66317), (-114185), (-18856), (-1701)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨10, 586292, (some ⟨(-66317), (-114185), (-18856), (-1701)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨21, 619081, (some ⟨(-36765), (-68805), (-11144), (-17592)⟩)⟩ .empty) ⟨23, 623463, (some ⟨(-30909), (-67318), (-12151), (-16955)⟩)⟩ (.node .empty ⟨25, 627344, (some ⟨(-24330), (-67213), (-14113), (-15147)⟩)⟩ .empty)) ⟨27, 630871, (some ⟨(-18570), (-67052), (-15323), (-14084)⟩)⟩ (.node (.node .empty ⟨29, 634838, (some ⟨(-13031), (-67012), (-16520), (-13009)⟩)⟩ .empty) ⟨31, 638641, (some ⟨(-7052), (-67448), (-18465), (-11116)⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨35, 645850, (some ⟨3324, (-67972), (-20988), (-8722)⟩)⟩ .empty) ⟨37, 649304, (some ⟨8363, (-68414), (-22269), (-7472)⟩)⟩ .empty) ⟨39, 652683, (some ⟨13341, (-68979), (-23573), (-6178)⟩)⟩ (.node (.node .empty ⟨41, 655815, (some ⟨10061, (-47437), (-16413), (-16860)⟩)⟩ .empty) ⟨44, 659818, (some ⟨11290, (-38709), (-14096), (-20657)⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨33, 642302, (some ⟨(-1804), (-67651), (-19723), (-9934)⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨33, 642302, (some ⟨(-1804), (-67651), (-19723), (-9934)⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨19, 614334, (some ⟨(-42394), (-71350), (-10736), (-17459)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨19, 614334, (some ⟨(-42394), (-71350), (-10736), (-17459)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨3, 554025, (some ⟨(-115014), (-134234), (-10891), 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨3, 554025, (some ⟨(-115014), (-134234), (-10891), 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-24), 382051, (some ⟨(-284752), (-106816), 21318, (-2953)⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-24), 382051, (some ⟨(-284752), (-106816), 21318, (-2953)⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 8 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-139), (-198452), (some ⟨4272, (-6408), (-6167), (-32897)⟩)⟩ .empty) ⟨(-115), (-194924), (some ⟨2258, (-3347), (-6185), (-33792)⟩)⟩ .empty) ⟨(-104), (-190263), (some ⟨(-873), (-664), (-7874), (-32772)⟩)⟩ (.node (.node .empty ⟨(-97), (-186901), (some ⟨(-2477), (-638), (-11293), (-29215)⟩)⟩ .empty) ⟨(-92), (-182702), (some ⟨(-4236), (-477), (-15330), (-25069)⟩)⟩ .empty))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-86), (-173063), (some ⟨(-9056), 2415, (-22471), (-18499)⟩)⟩ .empty) ⟨(-84), (-168903), (some ⟨(-10934), 3051, (-25988), (-14982)⟩)⟩ .empty) ⟨(-81), (-160168), (some ⟨(-13771), 3843, (-33097), (-7873)⟩)⟩ (.node .empty ⟨(-79), (-152574), (some ⟨(-16754), 4964, (-38984), (-1986)⟩)⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-89), (-178298), (some ⟨(-6376), 875, (-18444), (-22243)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-89), (-178298), (some ⟨(-6376), 875, (-18444), (-22243)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-75), (-126839), (some ⟨(-25792), 9210, (-54872), 13902⟩)⟩ .empty) ⟨(-74), (-119179), (some ⟨(-47657), 20696, (-40970), 0⟩)⟩ .empty) ⟨(-73), (-112165), (some ⟨(-54441), 22468, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-72), (-104989), (some ⟨(-61182), 24673, (-40970), 0⟩)⟩ .empty) ⟨(-71), (-97761), (some ⟨(-67852), 26686, (-40970), 0⟩)⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-68), (-76576), (some ⟨(-95419), 36943, (-28989), (-11981)⟩)⟩ .empty) ⟨(-66), (-62400), (some ⟨(-112136), 43557, (-23972), (-16998)⟩)⟩ .empty) ⟨(-64), (-48254), (some ⟨(-127513), 49658, (-21532), (-19438)⟩)⟩ (.node .empty ⟨(-62), (-34061), (some ⟨(-151238), 59213, (-7134), (-33836)⟩)⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-70), (-90668), (some ⟨(-80238), 30965, (-32332), (-8638)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-70), (-90668), (some ⟨(-80238), 30965, (-32332), (-8638)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-77), (-141221), (some ⟨(-22782), 8474, (-44721), 3751⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-77), (-141221), (some ⟨(-22782), 8474, (-44721), 3751⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-58), (-3908), (some ⟨(-176618), 64673, (-6839), (-34131)⟩)⟩ .empty) ⟨(-56), 12660, (some ⟨(-190432), 67663, (-6382), (-34588)⟩)⟩ .empty) ⟨(-54), 29815, (some ⟨(-206060), 71906, (-4845), (-36125)⟩)⟩ (.node (.node .empty ⟨(-52), 47666, (some ⟨(-222842), 76361, (-2592), (-38378)⟩)⟩ .empty) ⟨(-50), 67347, (some ⟨(-239205), 79539, (-484), (-40486)⟩)⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-46), 109549, (some ⟨(-266536), 80118, 0, (-40970)⟩)⟩ .empty) ⟨(-44), 132317, (some ⟨(-279889), 80118, 0, (-40970)⟩)⟩ .empty) ⟨(-43), 144118, (some ⟨(-286566), 80118, 0, (-40970)⟩)⟩ (.node .empty ⟨(-42), 156197, (some ⟨(-293242), 80118, 0, (-40970)⟩)⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-48), 87894, (some ⟨(-253183), 80118, 0, (-40970)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-48), 87894, (some ⟨(-253183), 80118, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-40), 181190, (some ⟨(-306595), 80118, 0, (-40970)⟩)⟩ .empty) ⟨(-39), 194102, (some ⟨(-312741), 79707, 0, (-40970)⟩)⟩ .empty) ⟨(-38), 207550, (some ⟨(-313238), 75429, 0, (-40970)⟩)⟩ (.node .empty ⟨(-37), 212604, (some ⟨(-214854), (-85644), 3622, 0⟩)⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-34), 229328, (some ⟨(-209057), (-85665), 0, 0⟩)⟩ .empty) ⟨(-32), 241339, (some ⟨(-211097), (-87411), 0, 0⟩)⟩ .empty) ⟨(-30), 253948, (some ⟨(-212247), (-89733), 0, 0⟩)⟩ (.node .empty ⟨(-28), 267245, (some ⟨(-212347), (-92658), 0, 0⟩)⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-36), 218126, (some ⟨(-212397), (-85639), 2204, 0⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-36), 218126, (some ⟨(-212397), (-85639), 2204, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-41), 168555, (some ⟨(-299919), 80118, 0, (-40970)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-41), 168555, (some ⟨(-299919), 80118, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-60), (-19651), (some ⟨(-163513), 61769, (-7112), (-33858)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-60), (-19651), (some ⟨(-163513), 61769, (-7112), (-33858)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-24), 294748, (some ⟨(-208904), (-100399), 0, 0⟩)⟩ .empty) ⟨(-22), 308368, (some ⟨(-205575), (-104989), 0, 0⟩)⟩ .empty) ⟨(-20), 323405, (some ⟨(-196415), (-106283), (-2255), 0⟩)⟩ (.node (.node .empty ⟨(-18), 337936, (some ⟨(-188538), (-108842), (-3579), 0⟩)⟩ .empty) ⟨(-16), 352808, (some ⟨(-176834), (-107963), (-6504), 0⟩)⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-12), 380876, (some ⟨(-157351), (-108928), (-10110), 0⟩)⟩ .empty) ⟨(-10), 394695, (some ⟨(-146227), (-105471), (-12272), (-758)⟩)⟩ .empty) ⟨(-9), 401508, (some ⟨(-142800), (-94820), (-9917), (-7017)⟩)⟩ (.node .empty ⟨(-8), 407719, (some ⟨(-139823), (-85157), (-7574), (-12690)⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-14), 366586, (some ⟨(-164094), (-104450), (-10121), 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-14), 366586, (some ⟨(-164094), (-104450), (-10121), 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-6), 419878, (some ⟨(-136300), (-59348), (-994), (-26802)⟩)⟩ .empty) ⟨(-5), 424487, (some ⟨(-133023), (-56806), (-847), (-27884)⟩)⟩ .empty) ⟨(-4), 430013, (some ⟨(-128529), (-60324), (-2281), (-25957)⟩)⟩ (.node (.node .empty ⟨(-3), 436089, (some ⟨(-123828), (-63944), (-3780), (-23952)⟩)⟩ .empty) ⟨(-2), 440313, (some ⟨(-123769), (-54322), (-399), (-28938)⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨0, 450154, (some ⟨(-117983), (-52201), (-459), (-29352)⟩)⟩ .empty) ⟨1, 454843, (some ⟨(-114866), (-52117), (-771), (-29119)⟩)⟩ .empty) ⟨2, 459445, (some ⟨(-112069), (-51547), (-918), (-29126)⟩)⟩ (.node .empty ⟨3, 463927, (some ⟨(-109185), (-51304), (-1181), (-28963)⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-1), 445284, (some ⟨(-120663), (-53629), (-549), (-28969)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-1), 445284, (some ⟨(-120663), (-53629), (-549), (-28969)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-7), 414167, (some ⟨(-137530), (-73760), (-4709), (-19098)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-7), 414167, (some ⟨(-137530), (-73760), (-4709), (-19098)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨5, 472511, (some ⟨(-103213), (-51427), (-2009), (-28239)⟩)⟩ .empty) ⟨6, 476668, (some ⟨(-100611), (-51108), (-2230), (-28125)⟩)⟩ .empty) ⟨7, 480717, (some ⟨(-97805), (-51127), (-2652), (-27759)⟩)⟩ (.node (.node .empty ⟨8, 484668, (some ⟨(-95269), (-50938), (-2917), (-27578)⟩)⟩ .empty) ⟨9, 488528, (some ⟨(-92472), (-51093), (-3431), (-27097)⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨11, 495960, (some ⟨(-86685), (-51788), (-4770), (-25762)⟩)⟩ .empty) ⟨12, 499492, (some ⟨(-84028), (-52045), (-5266), (-25279)⟩)⟩ .empty) ⟨13, 503015, (some ⟨(-80962), (-52661), (-6209), (-24297)⟩)⟩ (.node .empty ⟨14, 506296, (some ⟨(-78068), (-53296), (-6914), (-23546)⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨10, 492299, (some ⟨(-89634), (-51350), (-4032), (-26512)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨10, 492299, (some ⟨(-89634), (-51350), (-4032), (-26512)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨16, 512637, (some ⟨(-72202), (-54736), (-8439), (-21904)⟩)⟩ .empty) ⟨17, 516387, (some ⟨(-69271), (-55494), (-9228), (-21049)⟩)⟩ .empty) ⟨18, 520586, (some ⟨(-67411), (-55704), (-8677), (-21604)⟩)⟩ (.node .empty ⟨20, 527814, (some ⟨(-62318), (-57011), (-8739), (-21430)⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨24, 539315, (some ⟨(-51994), (-56141), (-8504), (-22025)⟩)⟩ .empty) ⟨27, 546423, (some ⟨(-47176), (-50587), (-4279), (-27277)⟩)⟩ .empty) ⟨31, 555552, (some ⟨(-36951), (-46049), (-5215), (-27310)⟩)⟩ (.node .empty ⟨39, 570175, (some ⟨(-22469), (-34846), (-5077), (-29617)⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨22, 534110, (some ⟨(-56091), (-58990), (-9847), (-20122)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨22, 534110, (some ⟨(-56091), (-58990), (-9847), (-20122)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨15, 509505, (some ⟨(-75153), (-53984), (-7654), (-22752)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨15, 509505, (some ⟨(-75153), (-53984), (-7654), (-22752)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨4, 468280, (some ⟨(-106283), (-51210), (-1508), (-28712)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨4, 468280, (some ⟨(-106283), (-51210), (-1508), (-28712)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-26), 281120, (some ⟨(-211274), (-96214), 0, 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-26), 281120, (some ⟨(-211274), (-96214), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 8 c d
def g4llll : Staircase := (.node (.node (.node .empty ⟨(-96), (-118596), none⟩ .empty) ⟨(-95), (-115898), none⟩ .empty) ⟨(-94), (-113138), none⟩ (.node .empty ⟨(-93), (-110313), none⟩ .empty))
private theorem g4llll_ok : g4llll.pass checker4 = true := by decide +kernel
def g4lllr : Staircase := (.node (.node (.node .empty ⟨(-91), (-104462), none⟩ .empty) ⟨(-90), (-101433), none⟩ .empty) ⟨(-89), (-98331), none⟩ (.node .empty ⟨(-88), (-95156), none⟩ .empty))
private theorem g4lllr_ok : g4lllr.pass checker4 = true := by decide +kernel
def g4lll : Staircase := .node g4llll ⟨(-92), (-107422), none⟩ g4lllr
private theorem g4lll_point : checker4 ⟨(-92), (-107422), none⟩ = true := by decide +kernel
private theorem g4lll_ok : g4lll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lll_point,g4llll_ok⟩,g4lllr_ok⟩
def g4llr : Staircase := (.node (.node (.node (.node .empty ⟨(-86), (-88575), none⟩ .empty) ⟨(-85), (-85165), none⟩ .empty) ⟨(-84), (-81672), none⟩ (.node .empty ⟨(-83), (-78095), none⟩ .empty)) ⟨(-82), (-74431), none⟩ (.node (.node .empty ⟨(-81), (-70677), none⟩ .empty) ⟨(-80), (-66831), none⟩ (.node .empty ⟨(-79), (-62890), none⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-87), (-91905), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-87), (-91905), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node (.node .empty ⟨(-77), (-54716), none⟩ .empty) ⟨(-76), (-50477), none⟩ .empty) ⟨(-75), (-46132), none⟩ (.node .empty ⟨(-74), (-41680), none⟩ .empty)) ⟨(-73), (-37118), none⟩ (.node (.node .empty ⟨(-72), (-32442), none⟩ .empty) ⟨(-71), (-27649), none⟩ (.node .empty ⟨(-70), (-22738), none⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node (.node .empty ⟨(-68), (-12545), none⟩ .empty) ⟨(-67), (-7257), none⟩ .empty) ⟨(-66), (-1839), none⟩ (.node .empty ⟨(-65), 3714, none⟩ .empty)) ⟨(-64), 9404, none⟩ (.node (.node .empty ⟨(-63), 15235, none⟩ .empty) ⟨(-62), 21209, none⟩ (.node .empty ⟨(-61), 27330, none⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-69), (-17704), none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-69), (-17704), none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-78), (-58853), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-78), (-58853), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node (.node .empty ⟨(-59), 40022, none⟩ .empty) ⟨(-58), 46599, none⟩ .empty) ⟨(-57), 53333, none⟩ (.node .empty ⟨(-56), 60228, none⟩ .empty)) ⟨(-55), 67286, none⟩ (.node (.node .empty ⟨(-54), 74508, none⟩ .empty) ⟨(-48), 81029, (some ⟨(-181666), (-57706), 0, (-8167)⟩)⟩ (.node .empty ⟨(-43), 110370, (some ⟨(-189791), (-63066), 0, (-6665)⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node (.node .empty ⟨(-36), 156277, (some ⟨(-187561), (-71520), (-3303), (-4688)⟩)⟩ .empty) ⟨(-34), 171163, (some ⟨(-185083), (-71614), (-3579), (-6191)⟩)⟩ .empty) ⟨(-32), 185362, (some ⟨(-180576), (-72522), (-5021), (-6369)⟩)⟩ (.node .empty ⟨(-30), 198677, (some ⟨(-178403), (-70513), (-3047), (-10641)⟩)⟩ .empty)) ⟨(-28), 210623, (some ⟨(-172141), (-70587), (-4520), (-10995)⟩)⟩ (.node (.node .empty ⟨(-26), 222123, (some ⟨(-165054), (-68241), (-6252), (-11848)⟩)⟩ .empty) ⟨(-25), 228521, (some ⟨(-162205), (-66701), (-6433), (-12899)⟩)⟩ (.node .empty ⟨(-24), 234928, (some ⟨(-160559), (-61780), (-4688), (-16824)⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-39), 135691, (some ⟨(-190252), (-69046), (-1854), (-4603)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-39), 135691, (some ⟨(-190252), (-69046), (-1854), (-4603)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node (.node .empty ⟨(-22), 249167, (some ⟨(-156389), (-51315), (-2364), (-23384)⟩)⟩ .empty) ⟨(-21), 255729, (some ⟨(-154740), (-45442), (-919), (-26900)⟩)⟩ .empty) ⟨(-20), 262622, (some ⟨(-152916), (-39951), 0, (-29665)⟩)⟩ (.node .empty ⟨(-19), 268508, (some ⟨(-150765), (-40031), 0, (-29946)⟩)⟩ .empty)) ⟨(-18), 273926, (some ⟨(-148633), (-38528), 0, (-30627)⟩)⟩ (.node (.node .empty ⟨(-17), 279471, (some ⟨(-146489), (-38497), 0, (-30904)⟩)⟩ .empty) ⟨(-16), 285137, (some ⟨(-144461), (-37350), 0, (-31440)⟩)⟩ (.node .empty ⟨(-14), 294710, (some ⟨(-140099), (-37985), 0, (-31720)⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node (.node .empty ⟨(-10), 317395, (some ⟨(-132652), (-36023), 0, (-32202)⟩)⟩ .empty) ⟨(-8), 327821, (some ⟨(-129343), (-35185), 0, (-32411)⟩)⟩ .empty) ⟨(-5), 343651, (some ⟨(-124510), (-34696), 0, (-32593)⟩)⟩ (.node .empty ⟨(-2), 359232, (some ⟨(-119076), (-35545), (-377), (-32188)⟩)⟩ .empty)) ⟨2, 383645, (some ⟨(-111925), (-37519), 0, (-32385)⟩)⟩ (.node (.node .empty ⟨7, 412615, (some ⟨(-100491), (-41772), (-302), (-31612)⟩)⟩ .empty) ⟨15, 444726, (some ⟨(-78147), (-46852), (-3952), (-27581)⟩)⟩ (.node .empty ⟨33, 491886, (some ⟨(-43025), (-35887), (-4930), (-29162)⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-12), 306625, (some ⟨(-136159), (-37240), 0, (-31926)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-12), 306625, (some ⟨(-136159), (-37240), 0, (-31926)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-23), 242673, (some ⟨(-158314), (-57646), (-3790), (-19574)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-23), 242673, (some ⟨(-158314), (-57646), (-3790), (-19574)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-60), 33600, none⟩ g4r
private theorem g4_point : checker4 ⟨(-60), 33600, none⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box038
