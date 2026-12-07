module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box018
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-10000),(-5000),12000,14000⟩
def d : ℤ := 24
def c : ℤ := 40970
def checker1 := pointPass box start 0 8 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-384), (-46051), none⟩ .empty) ⟨(-383), (-46034), none⟩ .empty) ⟨(-382), (-46018), none⟩ (.node (.node .empty ⟨(-381), (-46002), none⟩ .empty) ⟨(-380), (-45985), none⟩ .empty))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-378), (-45951), none⟩ .empty) ⟨(-377), (-45934), none⟩ .empty) ⟨(-376), (-45917), none⟩ (.node (.node .empty ⟨(-375), (-45900), none⟩ .empty) ⟨(-374), (-45883), none⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-379), (-45968), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-379), (-45968), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-372), (-45847), none⟩ .empty) ⟨(-371), (-45830), none⟩ .empty) ⟨(-370), (-45812), none⟩ (.node (.node .empty ⟨(-369), (-45794), none⟩ .empty) ⟨(-368), (-45775), none⟩ .empty))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-366), (-45738), none⟩ .empty) ⟨(-365), (-45720), none⟩ .empty) ⟨(-364), (-45701), none⟩ (.node (.node .empty ⟨(-363), (-45682), none⟩ .empty) ⟨(-106), (-45678), (some ⟨(-4699), (-37591), 5043, (-14508)⟩)⟩ .empty))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-367), (-45757), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-367), (-45757), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-373), (-45865), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-373), (-45865), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-84), (-43470), (some ⟨(-6114), (-57556), 6773, 0⟩)⟩ .empty) ⟨(-78), (-40969), (some ⟨(-584), (-56943), 675, 0⟩)⟩ .empty) ⟨(-74), (-37658), (some ⟨0, (-61153), 0, 5622⟩)⟩ (.node (.node .empty ⟨(-71), (-34422), (some ⟨0, (-71240), 0, 13308⟩)⟩ .empty) ⟨(-68), (-30413), (some ⟨0, (-83706), 0, 22806⟩)⟩ .empty))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-64), (-23460), (some ⟨0, (-100742), 0, 37704⟩)⟩ .empty) ⟨(-62), (-19101), (some ⟨0, (-108844), 0, 46105⟩)⟩ .empty) ⟨(-60), (-13974), (some ⟨0, (-123429), 0, 57773⟩)⟩ (.node (.node .empty ⟨(-58), (-7872), (some ⟨0, (-140785), 0, 71658⟩)⟩ .empty) ⟨(-56), (-589), (some ⟨0, (-153673), 0, 85203⟩)⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-66), (-27198), (some ⟨0, (-93699), 0, 30420⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-66), (-27198), (some ⟨0, (-93699), 0, 30420⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node .empty ⟨(-52), 18698, (some ⟨0, (-196089), 0, 124158⟩)⟩ .empty) ⟨(-50), 31594, (some ⟨0, (-205932), 0, 142081⟩)⟩ .empty) ⟨(-49), 39060, (some ⟨0, (-223216), 0, 157444⟩)⟩ (.node (.node .empty ⟨(-48), 47401, (some ⟨0, (-242526), 0, 174609⟩)⟩ .empty) ⟨(-47), 56668, (some ⟨0, (-248894), 0, 186776⟩)⟩ .empty))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-45), 78483, (some ⟨0, (-280145), 0, 222696⟩)⟩ .empty) ⟨(-44), 91340, (some ⟨0, (-271272), 0, 230302⟩)⟩ .empty) ⟨(-43), 105544, (some ⟨7422, (-236201), (-18548), 208213⟩)⟩ (.node .empty ⟨(-42), 120306, (some ⟨15071, (-131304), (-53421), 132452⟩)⟩ .empty))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-46), 66956, (some ⟨0, (-256366), 0, 200315⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-46), 66956, (some ⟨0, (-256366), 0, 200315⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-54), 8125, (some ⟨0, (-168829), 0, 101202⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-54), 8125, (some ⟨0, (-168829), 0, 101202⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-91), (-44935), (some ⟨(-5723), (-45787), 6142, (-8739)⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-91), (-44935), (some ⟨(-5723), (-45787), 6142, (-8739)⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-40), 150002, (some ⟨0, 0, (-86400), 45430⟩)⟩ .empty) ⟨(-39), 164141, (some ⟨(-110715), 88572, (-40970), 0⟩)⟩ .empty) ⟨(-38), 174375, (some ⟨(-186771), 111007, 0, 0⟩)⟩ (.node (.node .empty ⟨(-37), 187752, none⟩ .empty) ⟨(-36), 196990, none⟩ .empty))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-34), 216887, none⟩ .empty) ⟨(-33), 227593, none⟩ .empty) ⟨(-32), 238836, none⟩ (.node (.node .empty ⟨(-31), 250641, none⟩ .empty) ⟨(-30), 263032, none⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-35), 206694, none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-35), 206694, none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨(-28), 289660, none⟩ .empty) ⟨(-27), 303940, none⟩ .empty) ⟨(-26), 312777, (some ⟨(-412807), 112500, 40970, 0⟩)⟩ (.node (.node .empty ⟨(-25), 324524, (some ⟨(-476033), 0, 86388, 45418⟩)⟩ .empty) ⟨(-24), 333855, (some ⟨(-538265), (-134566), 138880, 109124⟩)⟩ .empty))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨(-22), 345635, (some ⟨(-577848), (-220820), 169289, 153084⟩)⟩ .empty) ⟨(-21), 350678, (some ⟨(-577727), (-222927), 163839, 147988⟩)⟩ .empty) ⟨(-20), 355607, (some ⟨(-590498), (-258202), 173975, 166322⟩)⟩ (.node (.node .empty ⟨(-19), 360259, (some ⟨(-601357), (-290811), 182732, 183555⟩)⟩ .empty) ⟨(-18), 364710, (some ⟨(-610917), (-322943), 190739, 200760⟩)⟩ .empty))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨(-23), 340212, (some ⟨(-547012), (-136753), 141137, 111564⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-23), 340212, (some ⟨(-547012), (-136753), 141137, 111564⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-29), 276031, none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-29), 276031, none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨(-16), 373242, (some ⟨(-616058), (-371465), 192978, 219047⟩)⟩ .empty) ⟨(-15), 377463, (some ⟨(-622577), (-399514), 198581, 234318⟩)⟩ .empty) ⟨(-13), 386118, (some ⟨(-634761), (-449597), 208326, 262022⟩)⟩ (.node (.node .empty ⟨(-11), 395337, (some ⟨(-646264), (-502185), 217713, 291528⟩)⟩ .empty) ⟨(-9), 405363, (some ⟨(-644529), (-545130), 214437, 306994⟩)⟩ .empty))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨(-5), 429648, (some ⟨(-654076), (-653138), 219382, 358588⟩)⟩ .empty) ⟨(-3), 445193, (some ⟨(-653456), (-707437), 216257, 379847⟩)⟩ .empty) ⟨(-1), 463956, (some ⟨(-652676), (-773905), 213257, 407398⟩)⟩ (.node (.node .empty ⟨1, 487340, (some ⟨(-634332), (-834566), 197286, 423369⟩)⟩ .empty) ⟨3, 516231, (some ⟨(-618158), (-902071), 183158, 442726⟩)⟩ .empty))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨(-7), 416613, (some ⟨(-643166), (-585699), 210640, 320818⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-7), 416613, (some ⟨(-643166), (-585699), 210640, 320818⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node .empty ⟨6, 570209, (some ⟨(-557021), (-962067), 140958, 437896⟩)⟩ .empty) ⟨7, 590801, (some ⟨(-509340), (-949055), 113672, 415386⟩)⟩ .empty) ⟨8, 612308, (some ⟨(-484159), (-957840), 99802, 408997⟩)⟩ (.node (.node .empty ⟨9, 634418, (some ⟨(-424724), (-916340), 70564, 373934⟩)⟩ .empty) ⟨10, 656604, (some ⟨(-365441), (-846588), 44528, 325680⟩)⟩ .empty))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨12, 697978, (some ⟨(-235078), (-642547), 0, 209780⟩)⟩ .empty) ⟨13, 717501, (some ⟨(-226852), (-619148), 0, 192268⟩)⟩ .empty) ⟨14, 737613, (some ⟨(-212880), (-550012), 0, 153489⟩)⟩ (.node .empty ⟨15, 745673, (some ⟨(-36178), (-109844), 0, 0⟩)⟩ .empty))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨11, 678086, (some ⟨(-304946), (-763487), 21611, 274791⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨11, 678086, (some ⟨(-304946), (-763487), 21611, 274791⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨5, 550846, (some ⟨(-582067), (-953021), 157507, 447020⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨5, 550846, (some ⟨(-582067), (-953021), 157507, 447020⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-17), 369029, (some ⟨(-608991), (-346241), 187445, 205409⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-17), 369029, (some ⟨(-608991), (-346241), 187445, 205409⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-41), 135092, (some ⟨6331, (-25324), (-78346), 57951⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-41), 135092, (some ⟨6331, (-25324), (-78346), 57951⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 8 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-180), (-91378), (some ⟨(-4678), (-37428), 5021, (-14623)⟩)⟩ .empty) ⟨(-131), (-90658), (some ⟨(-4678), (-37428), 5021, (-14623)⟩)⟩ (.node .empty ⟨(-109), (-87980), (some ⟨(-3407), (-29635), 2601, (-18870)⟩)⟩ .empty)) ⟨(-99), (-82911), (some ⟨(-3539), (-28636), 0, (-16363)⟩)⟩ (.node (.node .empty ⟨(-94), (-78065), (some ⟨(-6063), (-35035), 0, (-9141)⟩)⟩ .empty) ⟨(-90), (-73333), (some ⟨(-8997), (-43607), 0, (-467)⟩)⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-84), (-59062), (some ⟨(-11027), (-28670), (-4029), 0⟩)⟩ .empty) ⟨(-82), (-52496), (some ⟨(-12382), (-23948), (-6318), 0⟩)⟩ (.node .empty ⟨(-80), (-44811), (some ⟨(-13790), (-20160), (-9694), 0⟩)⟩ .empty)) ⟨(-78), (-38515), (some ⟨(-38060), (-12950), 0, 0⟩)⟩ (.node (.node .empty ⟨(-76), (-30250), (some ⟨(-44905), (-7949), 0, 0⟩)⟩ .empty) ⟨(-74), (-21275), (some ⟨(-60418), 17666, 0, (-19290)⟩)⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-87), (-67505), (some ⟨(-10163), (-33569), 0, 221⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-87), (-67505), (some ⟨(-10163), (-33569), 0, 221⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-72), (-13921), (some ⟨(-67779), 28060, 0, (-23787)⟩)⟩ .empty) ⟨(-71), (-10272), (some ⟨(-71197), 31322, 0, (-24488)⟩)⟩ (.node .empty ⟨(-70), (-7409), (some ⟨(-76411), 40025, 0, (-29875)⟩)⟩ .empty)) ⟨(-69), (-3605), (some ⟨(-80168), 43125, 0, (-30689)⟩)⟩ (.node (.node .empty ⟨(-68), 328, (some ⟨(-84114), 46372, 0, (-31630)⟩)⟩ .empty) ⟨(-67), 4393, (some ⟨(-88263), 49717, 0, (-32691)⟩)⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-65), 12911, (some ⟨(-97145), 56967, 0, (-35352)⟩)⟩ .empty) ⟨(-64), 17393, (some ⟨(-101692), 62129, 0, (-37575)⟩)⟩ .empty) ⟨(-63), 21813, (some ⟨(-107017), 68248, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-62), 26389, (some ⟨(-112705), 68248, 0, (-40970)⟩)⟩ .empty) ⟨(-61), 31385, (some ⟨(-117767), 69320, 0, (-40970)⟩)⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-66), 8590, (some ⟨(-92584), 53367, 0, (-33979)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-66), 8590, (some ⟨(-92584), 53367, 0, (-33979)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-73), (-17450), (some ⟨(-64408), 25603, 0, (-23477)⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-73), (-17450), (some ⟨(-64408), 25603, 0, (-23477)⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-59), 41679, (some ⟨(-129321), 69320, 0, (-40970)⟩)⟩ .empty) ⟨(-58), 47165, (some ⟨(-135486), 69136, 510, (-40460)⟩)⟩ (.node .empty ⟨(-57), 53181, (some ⟨(-148242), 58601, 6416, (-34554)⟩)⟩ .empty)) ⟨(-56), 58704, (some ⟨(-154955), 57816, 7981, (-32989)⟩)⟩ (.node (.node .empty ⟨(-55), 63627, (some ⟨(-167298), 48265, 14116, (-26854)⟩)⟩ .empty) ⟨(-54), 68146, (some ⟨(-194754), 15020, 33127, (-7843)⟩)⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-52), 77547, (some ⟨(-205573), 12827, 35610, (-5360)⟩)⟩ .empty) ⟨(-51), 83035, (some ⟨(-211101), 11624, 36854, (-4116)⟩)⟩ (.node .empty ⟨(-50), 88041, (some ⟨(-218035), 5760, 39516, 0⟩)⟩ .empty)) ⟨(-49), 93219, (some ⟨(-221593), 35, 37743, 0⟩)⟩ (.node (.node .empty ⟨(-48), 97819, (some ⟨(-226612), 699, 38356, 0⟩)⟩ .empty) ⟨(-47), 102841, (some ⟨(-231753), 1139, 38948, 0⟩)⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-53), 72806, (some ⟨(-200110), 13961, 34347, (-6623)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-53), 72806, (some ⟨(-200110), 13961, 34347, (-6623)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-45), 114274, (some ⟨(-239931), (-4005), 37733, 0⟩)⟩ .empty) ⟨(-44), 120525, (some ⟨(-245355), (-3754), 38392, 0⟩)⟩ (.node .empty ⟨(-43), 126710, (some ⟨(-250922), (-3628), 39085, 0⟩)⟩ .empty)) ⟨(-42), 133010, (some ⟨(-252992), (-9199), 37035, 0⟩)⟩ (.node (.node .empty ⟨(-41), 139857, (some ⟨(-258664), (-9200), 37764, 0⟩)⟩ .empty) ⟨(-40), 146516, (some ⟨(-262202), (-50002), 43017, 22276⟩)⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-38), 159890, (some ⟨(-257902), (-133299), 45766, 63951⟩)⟩ .empty) ⟨(-37), 166235, (some ⟨(-259329), (-138308), 45015, 66748⟩)⟩ .empty) ⟨(-36), 173397, (some ⟨(-260933), (-140337), 43892, 67859⟩)⟩ (.node (.node .empty ⟨(-35), 180343, (some ⟨(-259277), (-157939), 42908, 77704⟩)⟩ .empty) ⟨(-34), 188242, (some ⟨(-259961), (-159844), 41084, 78665⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-39), 153064, (some ⟨(-261897), (-51964), 39345, 19968⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-39), 153064, (some ⟨(-261897), (-51964), 39345, 19968⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-46), 108506, (some ⟨(-237140), 1715, 39670, 0⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-46), 108506, (some ⟨(-237140), 1715, 39670, 0⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-60), 36412, (some ⟨(-123544), 69320, 0, (-40970)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-60), 36412, (some ⟨(-123544), 69320, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-32), 204780, (some ⟨(-260632), (-163818), 36822, 80563⟩)⟩ .empty) ⟨(-31), 213736, (some ⟨(-260456), (-165770), 34266, 81389⟩)⟩ (.node .empty ⟨(-30), 222396, (some ⟨(-253054), (-160767), 25546, 74346⟩)⟩ .empty)) ⟨(-29), 232193, (some ⟨(-245037), (-154762), 17033, 67342⟩)⟩ (.node (.node .empty ⟨(-28), 242530, (some ⟨(-237808), (-149172), 9726, 61780⟩)⟩ .empty) ⟨(-27), 253995, (some ⟨(-231306), (-144010), 3322, 57392⟩)⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-25), 277567, (some ⟨(-238826), (-96256), 0, 26080⟩)⟩ .empty) ⟨(-24), 289543, (some ⟨(-243491), (-80225), 0, 15678⟩)⟩ (.node .empty ⟨(-23), 300840, (some ⟨(-254653), (-56746), 3590, 0⟩)⟩ .empty)) ⟨(-22), 312250, (some ⟨(-253088), (-57112), 1668, 0⟩)⟩ (.node (.node .empty ⟨(-21), 324028, (some ⟨(-252012), (-56904), 0, (-286)⟩)⟩ .empty) ⟨(-20), 336128, (some ⟨(-253917), (-52953), 0, (-3323)⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-26), 265275, (some ⟨(-231685), (-123496), 0, 43614⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-26), 265275, (some ⟨(-231685), (-123496), 0, 43614⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-18), 357981, (some ⟨(-276436), (-25586), 12175, (-26662)⟩)⟩ .empty) ⟨(-17), 368336, (some ⟨(-285138), (-38855), 19687, (-18045)⟩)⟩ (.node .empty ⟨(-16), 378172, (some ⟨(-286965), (-44951), 21294, (-15930)⟩)⟩ .empty)) ⟨(-15), 388121, (some ⟨(-286643), (-48614), 21218, (-15700)⟩)⟩ (.node (.node .empty ⟨(-14), 396883, (some ⟨(-300206), (-75051), 33778, (-937)⟩)⟩ .empty) ⟨(-13), 405920, (some ⟨(-298980), (-81918), 33546, 1⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-11), 423834, (some ⟨(-293235), (-92728), 31624, 0⟩)⟩ .empty) ⟨(-10), 432601, (some ⟨(-289498), (-98113), 30649, 0⟩)⟩ .empty) ⟨(-9), 441190, (some ⟨(-285296), (-103896), 29793, 196⟩)⟩ (.node (.node .empty ⟨(-8), 449738, (some ⟨(-280120), (-108587), 28504, 0⟩)⟩ .empty) ⟨(-7), 458342, (some ⟨(-274394), (-113041), 27141, 0⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-12), 414931, (some ⟨(-296393), (-87326), 32591, 1⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-12), 414931, (some ⟨(-296393), (-87326), 32591, 1⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-19), 347563, (some ⟨(-276815), (-24178), 12526, (-26429)⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-19), 347563, (some ⟨(-276815), (-24178), 12526, (-26429)⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨(-5), 476067, (some ⟨(-268866), (-128732), 31706, 9205⟩)⟩ .empty) ⟨(-4), 483798, (some ⟨(-261647), (-135894), 29942, 10233⟩)⟩ (.node .empty ⟨(-3), 490410, (some ⟨(-259134), (-144485), 33046, 16419⟩)⟩ .empty)) ⟨(-2), 496368, (some ⟨(-268976), (-158992), 47745, 35172⟩)⟩ (.node (.node .empty ⟨(-1), 502153, (some ⟨(-284372), (-178877), 66800, 59817⟩)⟩ .empty) ⟨0, 506838, (some ⟨(-288699), (-189839), 73385, 69991⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨2, 515395, (some ⟨(-280591), (-202716), 69822, 72606⟩)⟩ .empty) ⟨3, 519504, (some ⟨(-279729), (-212676), 71207, 78324⟩)⟩ (.node .empty ⟨4, 523435, (some ⟨(-280438), (-221326), 73483, 84049⟩)⟩ .empty)) ⟨6, 531614, (some ⟨(-280402), (-241866), 76970, 96519⟩)⟩ (.node (.node .empty ⟨8, 543370, (some ⟨(-279942), (-261258), 79335, 107421⟩)⟩ .empty) ⟨10, 554055, (some ⟨(-267961), (-272745), 71764, 107191⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨1, 511313, (some ⟨(-279579), (-193835), 66995, 66394⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨1, 511313, (some ⟨(-279579), (-193835), 66995, 66394⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨14, 577472, (some ⟨(-252353), (-316158), 64699, 123294⟩)⟩ .empty) ⟨16, 591820, (some ⟨(-240461), (-334415), 57975, 126877⟩)⟩ (.node .empty ⟨18, 607277, (some ⟨(-218371), (-340308), 45163, 120727⟩)⟩ .empty)) ⟨20, 624225, (some ⟨(-195924), (-346793), 33774, 116610⟩)⟩ (.node (.node .empty ⟨22, 641694, (some ⟨(-165712), (-337918), 19786, 104452⟩)⟩ .empty) ⟨23, 650358, (some ⟨(-143215), (-311713), 10436, 86788⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨25, 664731, (some ⟨(-111238), (-273059), 0, 62715⟩)⟩ .empty) ⟨26, 672803, (some ⟨(-107898), (-264944), 0, 56239⟩)⟩ .empty) ⟨27, 681311, (some ⟨(-87327), (-208172), (-4073), 27747⟩)⟩ (.node (.node .empty ⟨28, 687321, (some ⟨(-54516), (-142866), (-10202), 0⟩)⟩ .empty) ⟨29, 692797, (some ⟨(-39511), (-110883), 0, 0⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨24, 658191, (some ⟨(-123015), (-287093), 3291, 71694⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨24, 658191, (some ⟨(-123015), (-287093), 3291, 71694⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨12, 564890, (some ⟨(-255437), (-287831), 64512, 109382⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨12, 564890, (some ⟨(-255437), (-287831), 64512, 109382⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-6), 467083, (some ⟨(-269003), (-116649), 26420, 485⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-6), 467083, (some ⟨(-269003), (-116649), 26420, 485⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-33), 195954, (some ⟨(-260588), (-161952), 39210, 79805⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-33), 195954, (some ⟨(-260588), (-161952), 39210, 79805⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 8 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-192), (-111671), none⟩ .empty) ⟨(-191), (-111312), none⟩ (.node .empty ⟨(-190), (-110947), none⟩ .empty)) ⟨(-189), (-110577), none⟩ (.node (.node .empty ⟨(-188), (-110202), none⟩ .empty) ⟨(-187), (-109821), none⟩ (.node .empty ⟨(-186), (-109434), none⟩ .empty)))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-184), (-108643), none⟩ .empty) ⟨(-183), (-108238), none⟩ (.node .empty ⟨(-182), (-107827), none⟩ .empty)) ⟨(-181), (-107409), none⟩ (.node (.node .empty ⟨(-180), (-106985), none⟩ .empty) ⟨(-179), (-106555), none⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-185), (-109041), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-185), (-109041), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-177), (-105673), none⟩ .empty) ⟨(-176), (-105221), none⟩ (.node .empty ⟨(-175), (-104763), none⟩ .empty)) ⟨(-174), (-104297), none⟩ (.node (.node .empty ⟨(-173), (-103823), none⟩ .empty) ⟨(-172), (-103342), none⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-170), (-102356), none⟩ .empty) ⟨(-101), (-101937), (some ⟨(-30047), 8949, 0, (-32919)⟩)⟩ (.node .empty ⟨(-91), (-83460), (some ⟨(-48436), 21801, 0, (-37436)⟩)⟩ .empty)) ⟨(-86), (-72076), (some ⟨(-61337), 22944, 1483, (-36619)⟩)⟩ (.node (.node .empty ⟨(-82), (-62116), (some ⟨(-71988), 21549, 2680, (-34709)⟩)⟩ .empty) ⟨(-78), (-50604), (some ⟨(-90808), (-12724), 13019, (-11954)⟩)⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-171), (-102853), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-171), (-102853), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-178), (-106117), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-178), (-106117), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-72), (-31590), (some ⟨(-102585), (-14625), 11836, (-9334)⟩)⟩ .empty) ⟨(-69), (-19095), (some ⟨(-105296), (-12310), 6882, (-12840)⟩)⟩ (.node .empty ⟨(-66), (-5035), (some ⟨(-108746), (-17371), 3027, (-11445)⟩)⟩ .empty)) ⟨(-64), 5344, (some ⟨(-110083), (-19554), 0, (-10743)⟩)⟩ (.node (.node .empty ⟨(-62), 15152, (some ⟨(-112839), (-23304), 0, (-5881)⟩)⟩ .empty) ⟨(-60), 28546, (some ⟨(-115654), (-24386), 0, (-1765)⟩)⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-56), 52651, (some ⟨(-128682), 7000, 0, (-18894)⟩)⟩ .empty) ⟨(-54), 64683, (some ⟨(-140615), 33441, 0, (-38914)⟩)⟩ (.node .empty ⟨(-52), 76918, (some ⟨(-147357), 35889, 0, (-40970)⟩)⟩ .empty)) ⟨(-50), 89249, (some ⟨(-153803), 35438, 423, (-40547)⟩)⟩ (.node (.node .empty ⟨(-49), 95424, (some ⟨(-157249), 34928, 822, (-40148)⟩)⟩ .empty) ⟨(-48), 101515, (some ⟨(-160963), 34071, 1427, (-39543)⟩)⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-58), 40731, (some ⟨(-121842), 4356, 0, (-17989)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-58), 40731, (some ⟨(-121842), 4356, 0, (-17989)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-46), 113058, (some ⟨(-170394), 28772, 4384, (-36586)⟩)⟩ .empty) ⟨(-45), 119648, (some ⟨(-174548), 26649, 5519, (-35451)⟩)⟩ (.node .empty ⟨(-44), 126265, (some ⟨(-182166), 19379, 9761, (-31209)⟩)⟩ .empty)) ⟨(-43), 132593, (some ⟨(-188553), 13042, 12887, (-28083)⟩)⟩ (.node (.node .empty ⟨(-42), 139189, (some ⟨(-191606), 10827, 13144, (-27826)⟩)⟩ .empty) ⟨(-41), 145976, (some ⟨(-194755), 8339, 13672, (-27298)⟩)⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-39), 159642, (some ⟨(-200813), 2615, 14806, (-26164)⟩)⟩ .empty) ⟨(-38), 166644, (some ⟨(-203640), 621, 15879, (-25091)⟩)⟩ (.node .empty ⟨(-37), 173433, (some ⟨(-206141), (-502), 16976, (-23952)⟩)⟩ .empty)) ⟨(-36), 180225, (some ⟨(-208637), (-1809), 18018, (-22801)⟩)⟩ (.node (.node .empty ⟨(-35), 186476, (some ⟨(-215505), (-7326), 24212, (-16147)⟩)⟩ .empty) ⟨(-34), 192960, (some ⟨(-223734), (-16041), 31151, (-8482)⟩)⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-40), 152757, (some ⟨(-197727), 5643, 14081, (-26889)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-40), 152757, (some ⟨(-197727), 5643, 14081, (-26889)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-47), 107452, (some ⟨(-164754), 32964, 2129, (-38841)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-47), 107452, (some ⟨(-164754), 32964, 2129, (-38841)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-75), (-42217), (some ⟨(-96818), (-13904), 12751, (-10389)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-75), (-42217), (some ⟨(-96818), (-13904), 12751, (-10389)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-32), 204978, (some ⟨(-231255), (-25274), 34662, (-4201)⟩)⟩ .empty) ⟨(-31), 210836, (some ⟨(-234690), (-29503), 36432, (-2079)⟩)⟩ (.node .empty ⟨(-30), 216965, (some ⟨(-235892), (-30469), 36117, (-2313)⟩)⟩ .empty)) ⟨(-29), 223177, (some ⟨(-237455), (-31617), 36386, (-1949)⟩)⟩ (.node (.node .empty ⟨(-27), 235740, (some ⟨(-240291), (-38159), 36485, 0⟩)⟩ .empty) ⟨(-26), 242206, (some ⟨(-241137), (-39666), 36168, 0⟩)⟩ (.node .empty ⟨(-25), 248584, (some ⟨(-240860), (-44182), 34460, 0⟩)⟩ .empty)))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-23), 261826, (some ⟨(-241504), (-47900), 33328, 0⟩)⟩ .empty) ⟨(-22), 268581, (some ⟨(-241317), (-50235), 32462, 0⟩)⟩ (.node .empty ⟨(-21), 275363, (some ⟨(-240760), (-52927), 31349, 0⟩)⟩ .empty)) ⟨(-20), 282233, (some ⟨(-240002), (-55525), 30198, 0⟩)⟩ (.node (.node .empty ⟨(-18), 296266, (some ⟨(-239687), (-58524), 29183, 0⟩)⟩ .empty) ⟨(-16), 310670, (some ⟨(-234411), (-65527), 24813, 0⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-24), 255157, (some ⟨(-241283), (-45994), 33931, 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-24), 255157, (some ⟨(-241283), (-45994), 33931, 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-12), 342284, (some ⟨(-216542), (-78613), 13441, 707⟩)⟩ .empty) ⟨(-10), 359898, (some ⟨(-207191), (-80898), 8056, 0⟩)⟩ (.node .empty ⟨(-9), 368574, (some ⟨(-204811), (-82328), 6614, 0⟩)⟩ .empty)) ⟨(-8), 377606, (some ⟨(-202500), (-83713), 5282, 0⟩)⟩ (.node (.node .empty ⟨(-7), 386615, (some ⟨(-207043), (-87192), 7551, 0⟩)⟩ .empty) ⟨(-6), 395569, (some ⟨(-206300), (-84761), 7445, (-3080)⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-4), 415198, (some ⟨(-210798), (-59791), 11877, (-22642)⟩)⟩ .empty) ⟨(-3), 423038, (some ⟨(-208153), (-59836), 11608, (-23725)⟩)⟩ (.node .empty ⟨(-2), 430759, (some ⟨(-205060), (-61357), 11136, (-23879)⟩)⟩ .empty)) ⟨(-1), 438358, (some ⟨(-200330), (-59669), 10065, (-25133)⟩)⟩ (.node (.node .empty ⟨0, 445829, (some ⟨(-197077), (-61131), 9661, (-25226)⟩)⟩ .empty) ⟨1, 453171, (some ⟨(-193681), (-62629), 9275, (-25291)⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-5), 404711, (some ⟨(-205956), (-82236), 7751, (-6284)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-5), 404711, (some ⟨(-205956), (-82236), 7751, (-6284)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-14), 325999, (some ⟨(-226167), (-72431), 19185, 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-14), 325999, (some ⟨(-226167), (-72431), 19185, 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨3, 467260, (some ⟨(-188935), (-68350), 11568, (-21946)⟩)⟩ .empty) ⟨4, 473596, (some ⟨(-188560), (-78765), 14428, (-16446)⟩)⟩ (.node .empty ⟨5, 479682, (some ⟨(-188536), (-87691), 18824, (-9480)⟩)⟩ .empty)) ⟨6, 485557, (some ⟨(-186655), (-91933), 21309, (-5556)⟩)⟩ (.node (.node .empty ⟨7, 490842, (some ⟨(-184665), (-100934), 23241, (-365)⟩)⟩ .empty) ⟨8, 496479, (some ⟨(-180293), (-101876), 22875, 0⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨10, 507240, (some ⟨(-170238), (-105164), 20544, 0⟩)⟩ .empty) ⟨11, 512551, (some ⟨(-165712), (-105107), 20079, 0⟩)⟩ (.node .empty ⟨12, 517721, (some ⟨(-160896), (-105634), 19289, 0⟩)⟩ .empty)) ⟨13, 522750, (some ⟨(-155534), (-106973), 17988, 0⟩)⟩ (.node (.node .empty ⟨14, 527843, (some ⟨(-150964), (-106641), 17548, 0⟩)⟩ .empty) ⟨15, 532915, (some ⟨(-147050), (-105380), 17659, 0⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨9, 502066, (some ⟨(-175821), (-101934), 22445, 0⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨9, 502066, (some ⟨(-175821), (-101934), 22445, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨19, 551261, (some ⟨(-129700), (-105094), 15334, 0⟩)⟩ .empty) ⟨21, 559631, (some ⟨(-123011), (-104154), 14988, 0⟩)⟩ (.node .empty ⟨23, 567252, (some ⟨(-128291), (-116623), 24634, 14128⟩)⟩ .empty)) ⟨25, 573594, (some ⟨(-122945), (-123360), 23820, 17440⟩)⟩ (.node (.node .empty ⟨28, 582896, (some ⟨(-114740), (-132729), 21598, 20932⟩)⟩ .empty) ⟨30, 590636, (some ⟨(-107490), (-138958), 18831, 22481⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨34, 605293, (some ⟨(-80741), (-130732), 6438, 11147⟩)⟩ .empty) ⟨36, 613728, (some ⟨(-68048), (-125704), 1894, 6711⟩)⟩ (.node .empty ⟨38, 621861, (some ⟨(-60352), (-119468), 0, 1770⟩)⟩ .empty)) ⟨40, 630034, (some ⟨(-56737), (-118936), (-231), 0⟩)⟩ (.node (.node .empty ⟨42, 640121, (some ⟨(-45443), (-112731), 0, 0⟩)⟩ .empty) ⟨44, 648755, (some ⟨(-31429), (-102659), 0, 0⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨32, 597263, (some ⟨(-93765), (-134804), 11892, 16065⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨32, 597263, (some ⟨(-93765), (-134804), 11892, 16065⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨17, 542249, (some ⟨(-137777), (-105828), 16115, 0⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨17, 542249, (some ⟨(-137777), (-105828), 16115, 0⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨2, 460351, (some ⟨(-191745), (-67572), 10334, (-23368)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨2, 460351, (some ⟨(-191745), (-67572), 10334, (-23368)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-33), 198969, (some ⟨(-228155), (-21642), 33422, (-5744)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-33), 198969, (some ⟨(-228155), (-21642), 33422, (-5744)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 8 c d
def g4ll : Staircase := (.node (.node (.node .empty ⟨(-75), (-36956), (some ⟨(-94347), 27606, 949, (-40021)⟩)⟩ .empty) ⟨(-62), 10164, (some ⟨(-132957), 12222, 10058, (-30912)⟩)⟩ (.node .empty ⟨(-53), 52085, (some ⟨(-157606), (-27569), 19807, (-5227)⟩)⟩ .empty)) ⟨(-47), 86211, (some ⟨(-156825), (-26488), 8917, (-12555)⟩)⟩ (.node (.node .empty ⟨(-42), 117748, (some ⟨(-154883), (-17043), 1236, (-21106)⟩)⟩ .empty) ⟨(-38), 144931, (some ⟨(-160711), (-1491), 1070, (-31633)⟩)⟩ (.node .empty ⟨(-35), 165269, (some ⟨(-168311), 4679, 3473, (-37248)⟩)⟩ .empty)))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node .empty ⟨(-30), 195818, (some ⟨(-173396), 1144, 4102, (-36868)⟩)⟩ .empty) ⟨(-28), 209517, (some ⟨(-175334), (-1490), 4576, (-36269)⟩)⟩ (.node .empty ⟨(-26), 222448, (some ⟨(-178055), (-6099), 6269, (-34192)⟩)⟩ .empty)) ⟨(-24), 230851, (some ⟨(-184265), (-16242), 11935, (-27681)⟩)⟩ (.node (.node .empty ⟨(-22), 243170, (some ⟨(-188013), (-25008), 15205, (-23681)⟩)⟩ .empty) ⟨(-20), 257253, (some ⟨(-187997), (-28337), 15561, (-23047)⟩)⟩ (.node .empty ⟨(-18), 270628, (some ⟨(-188298), (-31823), 16888, (-21430)⟩)⟩ .empty)))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-32), 182900, (some ⟨(-171245), 3180, 3651, (-37319)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-32), 182900, (some ⟨(-171245), 3180, 3651, (-37319)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node .empty ⟨(-14), 294483, (some ⟨(-191970), (-41668), 24526, (-11168)⟩)⟩ .empty) ⟨(-12), 305642, (some ⟨(-192109), (-45883), 25666, (-8714)⟩)⟩ (.node .empty ⟨(-10), 317354, (some ⟨(-190810), (-49568), 25214, (-7811)⟩)⟩ .empty)) ⟨(-8), 328708, (some ⟨(-189580), (-56956), 25324, (-4702)⟩)⟩ (.node (.node .empty ⟨(-5), 344830, (some ⟨(-185906), (-64652), 24510, (-1764)⟩)⟩ .empty) ⟨(-2), 362525, (some ⟨(-179935), (-68743), 21934, (-1430)⟩)⟩ (.node .empty ⟨1, 380430, (some ⟨(-170327), (-78051), 16354, 0⟩)⟩ .empty)))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node .empty ⟨7, 420110, (some ⟨(-148290), (-88436), 4231, 0⟩)⟩ .empty) ⟨10, 439139, (some ⟨(-142453), (-73758), 2434, (-12359)⟩)⟩ (.node .empty ⟨13, 456718, (some ⟨(-140562), (-49758), 5320, (-29599)⟩)⟩ .empty)) ⟨17, 476535, (some ⟨(-127876), (-49224), 3939, (-31205)⟩)⟩ (.node (.node .empty ⟨22, 498838, (some ⟨(-115347), (-59883), 6899, (-24315)⟩)⟩ .empty) ⟨30, 528114, (some ⟨(-96573), (-75395), 13532, (-8869)⟩)⟩ (.node .empty ⟨40, 558955, (some ⟨(-68282), (-74580), 9812, (-7579)⟩)⟩ .empty)))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨4, 399676, (some ⟨(-158982), (-84295), 9735, 0⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨4, 399676, (some ⟨(-158982), (-84295), 9735, 0⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-16), 282548, (some ⟨(-188484), (-33689), 18962, (-19003)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-16), 282548, (some ⟨(-188484), (-33689), 18962, (-19003)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box018
