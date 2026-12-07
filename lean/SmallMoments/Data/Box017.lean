module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box017
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-30000),(-10000),12000,14000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1ll : Staircase := (.node (.node (.node (.node .empty ⟨(-76), (-53270), (some ⟨(-25112), (-66966), 29229, 15602⟩)⟩ .empty) ⟨(-47), (-52870), (some ⟨(-27334), (-72891), 31815, 20606⟩)⟩ .empty) ⟨(-40), (-48608), (some ⟨(-46890), (-132555), 55835, 70918⟩)⟩ (.node .empty ⟨(-36), (-43474), (some ⟨(-64901), (-194704), 79099, 123312⟩)⟩ .empty)) ⟨(-34), (-39322), (some ⟨(-84280), (-252840), 102716, 172363⟩)⟩ (.node (.node .empty ⟨(-31), (-29365), (some ⟨(-110914), (-355427), 138579, 259064⟩)⟩ .empty) ⟨(-29), (-18567), (some ⟨(-130236), (-446522), 166919, 336310⟩)⟩ (.node .empty ⟨(-27), (-1842), (some ⟨(-127323), (-509294), 172471, 391345⟩)⟩ .empty)))
private theorem g1ll_ok : g1ll.pass checker1 = true := by decide +kernel
def g1lr : Staircase := (.node (.node (.node .empty ⟨(-24), 42645, (some ⟨(-92308), (-553846), 142308, 439799⟩)⟩ .empty) ⟨(-23), 64972, (some ⟨(-64879), (-519035), 107976, 418748⟩)⟩ (.node .empty ⟨(-22), 91234, (some ⟨(-15102), (-362456), 30275, 302539⟩)⟩ .empty)) ⟨(-21), 121941, (some ⟨0, (-284767), 0, 264137⟩)⟩ (.node (.node .empty ⟨(-20), 162601, none⟩ .empty) ⟨(-19), 178955, none⟩ (.node .empty ⟨(-18), 187214, (some ⟨(-411429), 0, 154286, 113316⟩)⟩ .empty)))
private theorem g1lr_ok : g1lr.pass checker1 = true := by decide +kernel
def g1l : Staircase := .node g1ll ⟨(-25), 24437, (some ⟨(-122198), (-586551), 175976, 461253⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-25), 24437, (some ⟨(-122198), (-586551), 175976, 461253⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rl : Staircase := (.node (.node (.node (.node .empty ⟨(-14), 199432, (some ⟨(-728214), (-400150), 437848, 467492⟩)⟩ .empty) ⟨(-11), 204292, (some ⟨(-791398), (-523011), 503226, 572363⟩)⟩ .empty) ⟨(-8), 210101, (some ⟨(-850169), (-634576), 562881, 668352⟩)⟩ (.node .empty ⟨(-6), 215399, (some ⟨(-903177), (-750692), 620201, 766904⟩)⟩ .empty)) ⟨(-4), 222945, (some ⟨(-975484), (-884182), 692570, 882256⟩)⟩ (.node (.node .empty ⟨(-2), 234841, (some ⟨(-1086688), (-1117120), 810060, 1081106⟩)⟩ .empty) ⟨(-1), 243858, (some ⟨(-1172433), (-1281865), 897322, 1222897⟩)⟩ (.node .empty ⟨0, 256643, (some ⟨(-1285714), (-1542857), 1022143, 1444030⟩)⟩ .empty)))
private theorem g1rl_ok : g1rl.pass checker1 = true := by decide +kernel
def g1rr : Staircase := (.node (.node (.node .empty ⟨2, 301640, (some ⟨(-1565620), (-2211232), 1217757, 1873405⟩)⟩ .empty) ⟨3, 341749, (some ⟨(-1690357), (-2604667), 1238964, 2037018⟩)⟩ (.node .empty ⟨4, 404739, (some ⟨(-2150323), (-3608228), 1648163, 2792445⟩)⟩ .empty)) ⟨5, 502396, (some ⟨(-2067692), (-3810462), 1382400, 2617492⟩)⟩ (.node (.node .empty ⟨6, 635914, (some ⟨(-1447059), (-2991176), 726824, 1708677⟩)⟩ .empty) ⟨7, 737614, (some ⟨(-212778), (-549751), 0, 153397⟩)⟩ (.node .empty ⟨128, 745074, (some ⟨(-22177), (-44355), 25562, 0⟩)⟩ .empty)))
private theorem g1rr_ok : g1rr.pass checker1 = true := by decide +kernel
def g1r : Staircase := .node g1rl ⟨1, 274773, (some ⟨(-1339153), (-1738965), 1000118, 1494036⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨1, 274773, (some ⟨(-1339153), (-1738965), 1000118, 1494036⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-16), 195541, (some ⟨(-665607), (-296021), 376709, 377547⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-16), 195541, (some ⟨(-665607), (-296021), 376709, 377547⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-144), (-87369), none⟩ .empty) ⟨(-143), (-87217), none⟩ .empty) ⟨(-142), (-87062), none⟩ (.node (.node .empty ⟨(-141), (-86904), none⟩ .empty) ⟨(-140), (-86743), none⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-138), (-86409), none⟩ .empty) ⟨(-137), (-86237), none⟩ .empty) ⟨(-136), (-86062), none⟩ (.node .empty ⟨(-135), (-85882), none⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-139), (-86578), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-139), (-86578), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-133), (-85511), none⟩ .empty) ⟨(-132), (-85319), none⟩ .empty) ⟨(-131), (-85123), none⟩ (.node (.node .empty ⟨(-130), (-84923), none⟩ .empty) ⟨(-129), (-84718), none⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-127), (-84293), none⟩ .empty) ⟨(-126), (-84074), none⟩ .empty) ⟨(-125), (-83849), none⟩ (.node .empty ⟨(-124), (-83619), none⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-128), (-84508), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-128), (-84508), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-134), (-85699), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-134), (-85699), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-122), (-83142), none⟩ .empty) ⟨(-121), (-82894), none⟩ .empty) ⟨(-120), (-82641), none⟩ (.node (.node .empty ⟨(-119), (-82382), none⟩ .empty) ⟨(-118), (-82116), none⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-116), (-81564), none⟩ .empty) ⟨(-115), (-81277), none⟩ .empty) ⟨(-114), (-80983), none⟩ (.node .empty ⟨(-113), (-80682), none⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-117), (-81843), none⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-117), (-81843), none⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-111), (-80055), none⟩ .empty) ⟨(-110), (-79729), none⟩ .empty) ⟨(-109), (-79394), none⟩ (.node (.node .empty ⟨(-108), (-79050), none⟩ .empty) ⟨(-107), (-78697), none⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-105), (-77962), none⟩ .empty) ⟨(-104), (-77578), none⟩ .empty) ⟨(-103), (-77184), none⟩ (.node .empty ⟨(-102), (-76779), none⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-106), (-78334), none⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-106), (-78334), none⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-112), (-80372), none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-112), (-80372), none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-123), (-83383), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-123), (-83383), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-100), (-75932), none⟩ .empty) ⟨(-99), (-75491), none⟩ .empty) ⟨(-98), (-75036), none⟩ (.node (.node .empty ⟨(-97), (-74568), none⟩ .empty) ⟨(-96), (-74085), none⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-45), (-73080), (some ⟨(-13815), (-58957), 9554, 18794⟩)⟩ .empty) ⟨(-39), (-37064), (some ⟨(-89620), 2249, 30947, 0⟩)⟩ .empty) ⟨(-35), (-23653), (some ⟨(-199044), (-124412), 118629, 114096⟩)⟩ (.node .empty ⟨(-31), (-14696), (some ⟨(-255116), (-227187), 174973, 202581⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-95), (-73588), none⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-95), (-73588), none⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-25), 8629, (some ⟨(-282441), (-337379), 213198, 295042⟩)⟩ .empty) ⟨(-23), 25076, (some ⟨(-275740), (-365076), 208740, 312914⟩)⟩ .empty) ⟨(-22), 37911, (some ⟨(-278070), (-400352), 210868, 335016⟩)⟩ (.node (.node .empty ⟨(-21), 49776, (some ⟨(-280324), (-442703), 213201, 361684⟩)⟩ .empty) ⟨(-20), 69562, (some ⟨(-251078), (-424544), 175111, 330207⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-18), 109741, (some ⟨(-199800), (-440946), 98340, 291863⟩)⟩ .empty) ⟨(-17), 134638, (some ⟨(-187693), (-497482), 85066, 321202⟩)⟩ .empty) ⟨(-16), 171052, (some ⟨(-153988), (-518181), 44740, 315973⟩)⟩ (.node .empty ⟨(-15), 217778, (some ⟨(-126975), (-469824), 0, 268340⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-19), 87612, (some ⟨(-211212), (-396121), 114548, 274586⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-19), 87612, (some ⟨(-211212), (-396121), 114548, 274586⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-28), (-6248), (some ⟨(-264091), (-265452), 187680, 234870⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-28), (-6248), (some ⟨(-264091), (-265452), 187680, 234870⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨(-13), 278134, (some ⟨(-282535), (-16928), 39559, 0⟩)⟩ .empty) ⟨(-12), 295057, (some ⟨(-272188), (-244), 40950, 1⟩)⟩ .empty) ⟨(-11), 304869, (some ⟨(-419518), (-149875), 223039, 198857⟩)⟩ (.node (.node .empty ⟨(-9), 311890, (some ⟨(-457216), (-203341), 258767, 246516⟩)⟩ .empty) ⟨(-7), 317213, (some ⟨(-496680), (-272923), 298635, 305828⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨(-1), 334195, (some ⟨(-557037), (-428906), 343414, 404250⟩)⟩ .empty) ⟨0, 338349, (some ⟨(-570024), (-464671), 355438, 429442⟩)⟩ .empty) ⟨2, 348449, (some ⟨(-602282), (-537835), 382400, 480765⟩)⟩ (.node .empty ⟨3, 354266, (some ⟨(-622111), (-596882), 401819, 522818⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨(-4), 325420, (some ⟨(-521941), (-344935), 309665, 341313⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-4), 325420, (some ⟨(-521941), (-344935), 309665, 341313⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨5, 373210, (some ⟨(-679189), (-734856), 449243, 617595⟩)⟩ .empty) ⟨6, 378732, (some ⟨(-714011), (-848756), 479705, 692556⟩)⟩ .empty) ⟨7, 395439, (some ⟨(-761658), (-981011), 513174, 773210⟩)⟩ (.node (.node .empty ⟨8, 418832, (some ⟨(-830843), (-1165970), 568202, 893919⟩)⟩ .empty) ⟨9, 452556, (some ⟨(-848338), (-1301424), 543896, 921694⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨11, 556790, (some ⟨(-708178), (-1321808), 331528, 734300⟩)⟩ .empty) ⟨12, 621645, (some ⟨(-640461), (-1334095), 262190, 678002⟩)⟩ .empty) ⟨13, 682143, (some ⟨(-143316), (-359064), 0, 85458⟩)⟩ (.node .empty ⟨93, 690148, (some ⟨(-22177), (-44355), 25562, 0⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨10, 498691, (some ⟨(-889254), (-1509681), 537090, 993282⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨10, 498691, (some ⟨(-889254), (-1509681), 537090, 993282⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨4, 363995, (some ⟨(-647370), (-657615), 423078, 564906⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨4, 363995, (some ⟨(-647370), (-657615), 423078, 564906⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-14), 257049, (some ⟨(-232009), (-49655), 0, 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-14), 257049, (some ⟨(-232009), (-49655), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-101), (-76362), none⟩ g2r
private theorem g2_point : checker2 ⟨(-101), (-76362), none⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 7 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-96), (-111671), none⟩ .empty) ⟨(-95), (-110947), none⟩ .empty) ⟨(-94), (-110202), none⟩ (.node .empty ⟨(-93), (-109434), none⟩ .empty))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-91), (-107827), none⟩ .empty) ⟨(-90), (-106985), none⟩ .empty) ⟨(-89), (-106117), none⟩ (.node .empty ⟨(-88), (-105221), none⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-92), (-108643), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-92), (-108643), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-86), (-103342), none⟩ .empty) ⟨(-85), (-102356), none⟩ .empty) ⟨(-84), (-101338), none⟩ (.node .empty ⟨(-83), (-100285), none⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-81), (-98071), none⟩ .empty) ⟨(-80), (-96906), none⟩ .empty) ⟨(-79), (-95701), none⟩ (.node .empty ⟨(-78), (-94453), none⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-82), (-99196), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-82), (-99196), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-87), (-104297), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-87), (-104297), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-76), (-91821), none⟩ .empty) ⟨(-75), (-90434), none⟩ .empty) ⟨(-74), (-88995), none⟩ (.node .empty ⟨(-73), (-87502), none⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-71), (-84345), none⟩ .empty) ⟨(-70), (-82675), none⟩ .empty) ⟨(-69), (-80940), none⟩ (.node .empty ⟨(-68), (-79137), none⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-72), (-85953), none⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-72), (-85953), none⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrr : Staircase := (.node (.node (.node (.node .empty ⟨(-66), (-75311), none⟩ .empty) ⟨(-65), (-73281), none⟩ .empty) ⟨(-64), (-71166), none⟩ (.node .empty ⟨(-63), (-68964), none⟩ .empty)) ⟨(-62), (-66668), none⟩ (.node (.node .empty ⟨(-61), (-64275), none⟩ .empty) ⟨(-60), (-61777), none⟩ (.node .empty ⟨(-59), (-59171), none⟩ .empty)))
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by decide +kernel
def g3lr : Staircase := .node g3lrl ⟨(-67), (-77262), none⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-67), (-77262), none⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-77), (-93160), none⟩ g3lr
private theorem g3l_point : checker3 ⟨(-77), (-93160), none⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-57), (-53604), none⟩ .empty) ⟨(-56), (-50631), none⟩ .empty) ⟨(-55), (-47520), none⟩ (.node .empty ⟨(-54), (-44266), none⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-52), (-37287), none⟩ .empty) ⟨(-51), (-33545), none⟩ .empty) ⟨(-50), (-29620), none⟩ (.node .empty ⟨(-49), (-25501), none⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-53), (-40858), none⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-53), (-40858), none⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-33), 3919, (some ⟨(-133438), (-4739), 28605, 0⟩)⟩ .empty) ⟨(-29), 25895, (some ⟨(-191616), (-25183), 74758, 40193⟩)⟩ .empty) ⟨(-22), 50522, (some ⟨(-326492), (-255882), 214380, 245401⟩)⟩ (.node .empty ⟨(-19), 67870, (some ⟨(-332884), (-296935), 225519, 277862⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-14), 118158, (some ⟨(-303048), (-399705), 161133, 280283⟩)⟩ .empty) ⟨(-13), 142045, (some ⟨(-309253), (-464369), 166466, 319130⟩)⟩ .empty) ⟨(-12), 165709, (some ⟨(-313678), (-540817), 168939, 362929⟩)⟩ (.node .empty ⟨(-11), 196227, (some ⟨(-280957), (-568724), 123914, 347796⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-15), 103317, (some ⟨(-298696), (-348801), 157957, 250929⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-15), 103317, (some ⟨(-298696), (-348801), 157957, 250929⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-37), (-23928), (some ⟨(-52873), (-105857), 4016, 48964⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-37), (-23928), (some ⟨(-52873), (-105857), 4016, 48964⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨(-9), 277606, (some ⟨(-220771), (-603230), 51552, 328365⟩)⟩ .empty) ⟨(-8), 314770, (some ⟨(-204520), (-135188), 0, 26438⟩)⟩ .empty) ⟨(-7), 330624, (some ⟨(-244297), (-72251), 28552, 0⟩)⟩ (.node .empty ⟨(-6), 346916, (some ⟨(-237993), (-55041), 36383, 0⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨(-4), 369284, (some ⟨(-295924), (-113230), 148980, 121644⟩)⟩ .empty) ⟨(-2), 376762, (some ⟨(-328302), (-163851), 191872, 177236⟩)⟩ .empty) ⟨3, 390452, (some ⟨(-352315), (-240012), 200892, 211881⟩)⟩ (.node .empty ⟨7, 402038, (some ⟨(-377393), (-314076), 224331, 261932⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨(-5), 360632, (some ⟨(-241491), (-56025), 62774, 26473⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨(-5), 360632, (some ⟨(-241491), (-56025), 62774, 26473⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrr : Staircase := (.node (.node (.node (.node .empty ⟨12, 438411, (some ⟨(-437320), (-512613), 273076, 384673⟩)⟩ .empty) ⟨13, 451267, (some ⟨(-460040), (-585197), 289697, 427601⟩)⟩ .empty) ⟨14, 464889, (some ⟨(-485182), (-673474), 305442, 475640⟩)⟩ (.node .empty ⟨15, 488038, (some ⟨(-465812), (-707745), 259739, 445970⟩)⟩ .empty)) ⟨16, 514584, (some ⟨(-489969), (-826412), 267353, 498151⟩)⟩ (.node (.node .empty ⟨17, 551212, (some ⟨(-401986), (-747226), 170960, 380642⟩)⟩ .empty) ⟨18, 591290, (some ⟨(-344346), (-713767), 122132, 325348⟩)⟩ (.node .empty ⟨58, 635222, (some ⟨(-22177), (-44355), 25562, 0⟩)⟩ .empty)))
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by decide +kernel
def g3rr : Staircase := .node g3rrl ⟨10, 418469, (some ⟨(-406770), (-406253), 247672, 318846⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨10, 418469, (some ⟨(-406770), (-406253), 247672, 318846⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-10), 233993, (some ⟨(-293322), (-651148), 126577, 395040⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-10), 233993, (some ⟨(-293322), (-651148), 126577, 395040⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-58), (-56448), none⟩ g3r
private theorem g3_point : checker3 ⟨(-58), (-56448), none⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 7 c d
def g4ll : Staircase := (.node (.node (.node .empty ⟨(-48), (-36656), none⟩ .empty) ⟨(-47), (-31198), none⟩ .empty) ⟨(-46), (-25482), none⟩ (.node .empty ⟨(-45), (-19493), none⟩ .empty))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node .empty ⟨(-43), (-6635), none⟩ .empty) ⟨(-42), 268, none⟩ .empty) ⟨(-41), 7509, none⟩ (.node .empty ⟨(-33), 9990, (some ⟨(-114901), (-148770), 37720, 79945⟩)⟩ .empty))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-44), (-13216), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-44), (-13216), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node .empty ⟨(-16), 109385, (some ⟨(-322152), (-224343), 204535, 220452⟩)⟩ .empty) ⟨(-9), 175445, (some ⟨(-307980), (-323148), 160469, 231034⟩)⟩ .empty) ⟨(-5), 239580, (some ⟨(-304590), (-517205), 131211, 305906⟩)⟩ (.node .empty ⟨(-3), 308974, (some ⟨(-242160), (-509422), 58480, 253353⟩)⟩ .empty))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node .empty ⟨0, 368710, (some ⟨(-193199), (-69711), 31335, 0⟩)⟩ .empty) ⟨3, 399851, (some ⟨(-207067), (-83378), 99495, 69152⟩)⟩ .empty) ⟨13, 431037, (some ⟨(-246772), (-199770), 139257, 147531⟩)⟩ (.node .empty ⟨21, 493795, (some ⟨(-277573), (-415279), 141051, 232884⟩)⟩ .empty))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨(-2), 345314, (some ⟨(-171505), (-158994), 0, 31390⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-2), 345314, (some ⟨(-171505), (-158994), 0, 31390⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-26), 64851, (some ⟨(-165579), (-13114), 34083, 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-26), 64851, (some ⟨(-165579), (-13114), 34083, 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box017
