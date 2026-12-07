module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box001
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-5000),0,10000,11000⟩
def d : ℤ := 96
def c : ℤ := 40970
def checker1 := pointPass box start 0 10 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-320), (-40970), (some ⟨0, (-57498), 0, (-2638)⟩)⟩ .empty) ⟨(-302), (-40350), (some ⟨0, (-68200), 0, 5714⟩)⟩ .empty) ⟨(-290), (-39558), (some ⟨0, (-78757), 0, 13228⟩)⟩ (.node (.node .empty ⟨(-280), (-38775), (some ⟨0, (-90082), 0, 21022⟩)⟩ .empty) ⟨(-272), (-38030), (some ⟨0, (-100784), 0, 28387⟩)⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-260), (-36665), (some ⟨0, (-120322), 0, 41832⟩)⟩ .empty) ⟨(-255), (-35993), (some ⟨0, (-128590), 0, 48003⟩)⟩ .empty) ⟨(-250), (-35244), (some ⟨0, (-139194), 0, 55340⟩)⟩ (.node .empty ⟨(-246), (-34580), (some ⟨0, (-148548), 0, 61812⟩)⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-265), (-37275), (some ⟨0, (-111607), 0, 35835⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-265), (-37275), (some ⟨0, (-111607), 0, 35835⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-238), (-33074), (some ⟨0, (-168069), 0, 75948⟩)⟩ .empty) ⟨(-233), (-31978), (some ⟨0, (-183429), 0, 86633⟩)⟩ .empty) ⟨(-227), (-30475), (some ⟨0, (-204494), 0, 101287⟩)⟩ (.node (.node .empty ⟨(-220), (-28411), (some ⟨0, (-230587), 0, 120320⟩)⟩ .empty) ⟨(-216), (-27053), (some ⟨0, (-249395), 0, 133476⟩)⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-209), (-24294), (some ⟨0, (-283997), 0, 158764⟩)⟩ .empty) ⟨(-204), (-21960), (some ⟨0, (-315891), 0, 181195⟩)⟩ .empty) ⟨(-198), (-18669), (some ⟨0, (-356014), 0, 210805⟩)⟩ (.node .empty ⟨(-194), (-16115), (some ⟨0, (-385036), 0, 232834⟩)⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-213), (-25935), (some ⟨0, (-261568), 0, 142990⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-213), (-25935), (some ⟨0, (-261568), 0, 142990⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-242), (-33863), (some ⟨0, (-157013), 0, 68257⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-242), (-33863), (some ⟨0, (-157013), 0, 68257⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-187), (-10782), (some ⟨0, (-455968), 0, 283274⟩)⟩ .empty) ⟨(-184), (-8083), (some ⟨0, (-484488), 0, 305490⟩)⟩ .empty) ⟨(-181), (-5097), (some ⟨0, (-515693), 0, 329866⟩)⟩ (.node (.node .empty ⟨(-178), (-1781), (some ⟨0, (-558475), 0, 360630⟩)⟩ .empty) ⟨(-175), 1925, (some ⟨0, (-606293), 0, 395016⟩)⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-169), 10712, (some ⟨0, (-696397), 0, 465500⟩)⟩ .empty) ⟨(-166), 15943, (some ⟨0, (-761724), 0, 513011⟩)⟩ .empty) ⟨(-164), 19800, (some ⟨0, (-795830), 0, 541142⟩)⟩ (.node .empty ⟨(-162), 23985, (some ⟨0, (-832355), 0, 571337⟩)⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-172), 6068, (some ⟨0, (-649074), 0, 428432⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-172), 6068, (some ⟨0, (-649074), 0, 428432⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-158), 33510, (some ⟨0, (-929696), 0, 646920⟩)⟩ .empty) ⟨(-156), 38924, (some ⟨0, (-975378), 0, 684893⟩)⟩ .empty) ⟨(-154), 44841, (some ⟨0, (-1044090), 0, 736028⟩)⟩ (.node (.node .empty ⟨(-152), 51336, (some ⟨0, (-1097776), 0, 780785⟩)⟩ .empty) ⟨(-150), 58445, (some ⟨0, (-1155807), 0, 829284⟩)⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-146), 74873, (some ⟨0, (-1285469), 0, 938435⟩)⟩ .empty) ⟨(-144), 84374, (some ⟨0, (-1358029), 0, 999951⟩)⟩ .empty) ⟨(-142), 94843, (some ⟨0, (-1437016), 0, 1067091⟩)⟩ (.node .empty ⟨(-140), 106449, (some ⟨0, (-1522293), 0, 1140004⟩)⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-148), 66274, (some ⟨0, (-1218008), 0, 881577⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-148), 66274, (some ⟨0, (-1218008), 0, 881577⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-160), 28536, (some ⟨0, (-887223), 0, 611700⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-160), 28536, (some ⟨0, (-887223), 0, 611700⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-190), (-13220), (some ⟨0, (-423544), 0, 260217⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-190), (-13220), (some ⟨0, (-423544), 0, 260217⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-136), 133519, (some ⟨0, (-1677794), 0, 1284694⟩)⟩ .empty) ⟨(-134), 149326, (some ⟨0, (-1743721), 0, 1354007⟩)⟩ .empty) ⟨(-132), 166886, (some ⟨0, (-1813573), 0, 1428253⟩)⟩ (.node (.node .empty ⟨(-131), 176395, (some ⟨0, (-1849747), 0, 1467165⟩)⟩ .empty) ⟨(-130), 186392, (some ⟨0, (-1887665), 0, 1507883⟩)⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-128), 208065, (some ⟨0, (-1966346), 0, 1593395⟩)⟩ .empty) ⟨(-127), 219771, (some ⟨0, (-1958452), 0, 1608253⟩)⟩ .empty) ⟨(-126), 232046, (some ⟨26514, (-1696874), (-44657), 1427870⟩)⟩ (.node .empty ⟨(-125), 243130, (some ⟨75867, (-693642), (-172984), 679140⟩)⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-129), 196955, (some ⟨0, (-1926064), 0, 1549652⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-129), 196955, (some ⟨0, (-1926064), 0, 1549652⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-123), 258090, (some ⟨(-230544), 147548, (-40970), 0⟩)⟩ .empty) ⟨(-122), 261443, (some ⟨(-291360), 136906, 0, 0⟩)⟩ .empty) ⟨(-121), 264795, (some ⟨(-295190), 137784, 0, 0⟩)⟩ (.node (.node .empty ⟨(-120), 268179, (some ⟨(-299584), 137462, 0, 0⟩)⟩ .empty) ⟨(-119), 271595, (some ⟨(-303446), 138331, 0, 0⟩)⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-117), 278521, (some ⟨(-311736), 138837, 0, 0⟩)⟩ .empty) ⟨(-116), 282032, (some ⟨(-315657), 139695, 0, 0⟩)⟩ .empty) ⟨(-115), 285574, (some ⟨(-319604), 140550, 0, 0⟩)⟩ (.node .empty ⟨(-114), 289149, (some ⟨(-324009), 140152, 0, 0⟩)⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-118), 275041, (some ⟨(-307335), 139197, 0, 0⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-118), 275041, (some ⟨(-307335), 139197, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-124), 251894, (some ⟨13806, (-42754), (-191589), 179279⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-124), 251894, (some ⟨13806, (-42754), (-191589), 179279⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-112), 297854, none⟩ .empty) ⟨(-111), 301362, none⟩ .empty) ⟨(-110), 304912, none⟩ (.node (.node .empty ⟨(-109), 308502, none⟩ .empty) ⟨(-108), 312134, none⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-106), 319523, none⟩ .empty) ⟨(-105), 323281, none⟩ .empty) ⟨(-104), 327082, none⟩ (.node .empty ⟨(-103), 330925, none⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-107), 315808, none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-107), 315808, none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-101), 338739, none⟩ .empty) ⟨(-100), 342711, none⟩ .empty) ⟨(-99), 346726, none⟩ (.node (.node .empty ⟨(-98), 350784, none⟩ .empty) ⟨(-97), 354886, none⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-95), 363219, none⟩ .empty) ⟨(-94), 367451, none⟩ .empty) ⟨(-93), 369062, (some ⟨(-450667), 91754, 40970, 0⟩)⟩ (.node .empty ⟨(-92), 372445, (some ⟨(-453790), 89788, 40970, 0⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-96), 359030, none⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-96), 359030, none⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-102), 334810, none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-102), 334810, none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-113), 292758, (some ⟨(-327986), 140999, 0, 0⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-113), 292758, (some ⟨(-327986), 140999, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-138), 119291, (some ⟨0, (-1615506), 0, 1219912⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-138), 119291, (some ⟨0, (-1615506), 0, 1219912⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-90), 377733, (some ⟨(-523366), (-130841), 114808, 84742⟩)⟩ .empty) ⟨(-89), 379360, (some ⟨(-542190), (-206698), 135551, 117736⟩)⟩ .empty) ⟨(-88), 380576, (some ⟨(-543864), (-207834), 136086, 118425⟩)⟩ (.node (.node .empty ⟨(-87), 381756, (some ⟨(-547585), (-231507), 140088, 128208⟩)⟩ .empty) ⟨(-86), 382797, (some ⟨(-553243), (-261284), 146257, 142502⟩)⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-84), 384502, (some ⟨(-558911), (-308099), 153045, 164332⟩)⟩ .empty) ⟨(-83), 385227, (some ⟨(-561648), (-328269), 156175, 174666⟩)⟩ .empty) ⟨(-82), 385897, (some ⟨(-563839), (-345971), 158702, 183893⟩)⟩ (.node .empty ⟨(-81), 386500, (some ⟨(-565644), (-362067), 160817, 192411⟩)⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-85), 383708, (some ⟨(-557606), (-286802), 151066, 155084⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-85), 383708, (some ⟨(-557606), (-286802), 151066, 155084⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-77), 388547, (some ⟨(-570339), (-414521), 166533, 220993⟩)⟩ .empty) ⟨(-75), 389414, (some ⟨(-571745), (-436153), 168374, 233140⟩)⟩ .empty) ⟨(-73), 390213, (some ⟨(-572767), (-455540), 169782, 244199⟩)⟩ (.node (.node .empty ⟨(-70), 391313, (some ⟨(-573883), (-479937), 171302, 258315⟩)⟩ .empty) ⟨(-67), 392334, (some ⟨(-571827), (-500365), 169997, 268668⟩)⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-59), 394872, (some ⟨(-572514), (-552881), 171527, 300131⟩)⟩ .empty) ⟨(-55), 396109, (some ⟨(-569769), (-572841), 169412, 310543⟩)⟩ .empty) ⟨(-51), 397362, (some ⟨(-569727), (-595682), 169629, 324506⟩)⟩ (.node .empty ⟨(-47), 398653, (some ⟨(-569595), (-618594), 169731, 338603⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-63), 393623, (some ⟨(-572316), (-527547), 170937, 284844⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-63), 393623, (some ⟨(-572316), (-527547), 170937, 284844⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-79), 387586, (some ⟨(-568402), (-390643), 164144, 207828⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-79), 387586, (some ⟨(-568402), (-390643), 164144, 207828⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨(-39), 401427, (some ⟨(-569054), (-666393), 169623, 368255⟩)⟩ .empty) ⟨(-35), 402942, (some ⟨(-565564), (-687577), 166744, 379657⟩)⟩ .empty) ⟨(-31), 404567, (some ⟨(-565515), (-712829), 166774, 395228⟩)⟩ (.node (.node .empty ⟨(-27), 406326, (some ⟨(-561377), (-737880), 163368, 409186⟩)⟩ .empty) ⟨(-23), 408241, (some ⟨(-560846), (-768022), 162994, 427958⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨(-17), 411491, (some ⟨(-560425), (-817397), 162703, 458514⟩)⟩ .empty) ⟨(-14), 413315, (some ⟨(-556520), (-839943), 159430, 470587⟩)⟩ .empty) ⟨(-11), 415297, (some ⟨(-556016), (-870096), 159035, 489306⟩)⟩ (.node .empty ⟨(-8), 417457, (some ⟨(-551685), (-897177), 155418, 504184⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-20), 409804, (some ⟨(-560669), (-791735), 162876, 442619⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-20), 409804, (some ⟨(-560669), (-791735), 162876, 442619⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨(-4), 420678, (some ⟨(-550895), (-945330), 154778, 533954⟩)⟩ .empty) ⟨(-2), 422458, (some ⟨(-547198), (-964119), 151706, 543238⟩)⟩ .empty) ⟨0, 424364, (some ⟨(-545972), (-993639), 150694, 561820⟩)⟩ (.node (.node .empty ⟨3, 427478, (some ⟨(-540590), (-1033343), 146244, 584492⟩)⟩ .empty) ⟨6, 430937, (some ⟨(-540332), (-1082841), 146031, 614520⟩)⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨12, 438942, (some ⟨(-529276), (-1182561), 136986, 671385⟩)⟩ .empty) ⟨15, 443555, (some ⟨(-519723), (-1228086), 129349, 694317⟩)⟩ .empty) ⟨17, 446867, (some ⟨(-516777), (-1277717), 126881, 725421⟩)⟩ (.node .empty ⟨19, 450403, (some ⟨(-511274), (-1316325), 122528, 746390⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨9, 434750, (some ⟨(-531726), (-1120323), 139035, 632768⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨9, 434750, (some ⟨(-531726), (-1120323), 139035, 632768⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-6), 419015, (some ⟨(-550771), (-921533), 154675, 519518⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-6), 419015, (some ⟨(-550771), (-921533), 154675, 519518⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-43), 400002, (some ⟨(-569469), (-641601), 169793, 352800⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-43), 400002, (some ⟨(-569469), (-641601), 169793, 352800⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨22, 456118, (some ⟨(-504791), (-1384463), 117406, 785040⟩)⟩ .empty) ⟨23, 458153, (some ⟨(-504053), (-1412810), 116806, 802094⟩)⟩ .empty) ⟨24, 460246, (some ⟨(-498649), (-1429100), 112617, 809464⟩)⟩ (.node (.node .empty ⟨26, 464625, (some ⟨(-492186), (-1476225), 107599, 835284⟩)⟩ .empty) ⟨28, 469299, (some ⟨(-485408), (-1526088), 102385, 862679⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨32, 479548, (some ⟨(-462738), (-1622353), 84935, 914477⟩)⟩ .empty) ⟨34, 485173, (some ⟨(-459403), (-1697682), 82280, 959361⟩)⟩ .empty) ⟨37, 494302, (some ⟨(-438941), (-1765143), 67191, 991856⟩)⟩ (.node .empty ⟨39, 500872, (some ⟨(-425675), (-1836232), 56895, 1033624⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨30, 474258, (some ⟨(-475232), (-1582617), 94316, 895704⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨30, 474258, (some ⟨(-475232), (-1582617), 94316, 895704⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨43, 515324, (some ⟨(-394759), (-1938736), 34714, 1084087⟩)⟩ .empty) ⟨45, 523251, (some ⟨(-378296), (-1993233), 23119, 1111121⟩)⟩ .empty) ⟨47, 531678, (some ⟨(-361108), (-2050039), 11155, 1139431⟩)⟩ (.node (.node .empty ⟨49, 540640, (some ⟨(-344548), (-2107779), 0, 1167370⟩)⟩ .empty) ⟨51, 550375, (some ⟨(-343280), (-2210807), 0, 1222027⟩)⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨54, 566810, (some ⟨(-339133), (-2322624), 0, 1270111⟩)⟩ .empty) ⟨55, 572834, (some ⟨(-338602), (-2383934), 0, 1302697⟩)⟩ .empty) ⟨56, 579128, (some ⟨(-336790), (-2413189), 0, 1312065⟩)⟩ (.node .empty ⟨57, 585741, (some ⟨(-335006), (-2442250), 0, 1321090⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨53, 561080, (some ⟨(-340970), (-2295885), 0, 1261998⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨53, 561080, (some ⟨(-340970), (-2295885), 0, 1261998⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨41, 507871, (some ⟨(-410538), (-1886437), 45964, 1058272⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨41, 507871, (some ⟨(-410538), (-1886437), 45964, 1058272⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨59, 599898, (some ⟨(-332205), (-2525440), 0, 1355961⟩)⟩ .empty) ⟨60, 607482, (some ⟨(-331007), (-2573585), 0, 1377426⟩)⟩ .empty) ⟨61, 615419, (some ⟨(-330329), (-2641159), 0, 1411839⟩)⟩ (.node (.node .empty ⟨62, 623704, (some ⟨(-327690), (-2644683), 0, 1402190⟩)⟩ .empty) ⟨63, 632388, (some ⟨(-325922), (-2676442), 0, 1411681⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨65, 650894, (some ⟨(-321615), (-2712381), 0, 1411812⟩)⟩ .empty) ⟨66, 660741, (some ⟨(-320672), (-2774696), 0, 1440953⟩)⟩ .empty) ⟨67, 670989, (some ⟨(-318169), (-2778141), 0, 1431219⟩)⟩ (.node .empty ⟨68, 681651, (some ⟨(-315695), (-2781466), 0, 1421559⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨64, 641439, (some ⟨(-324173), (-2708977), 0, 1421481⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨64, 641439, (some ⟨(-324173), (-2708977), 0, 1421481⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨70, 704190, (some ⟨(-309369), (-2728659), 0, 1365081⟩)⟩ .empty) ⟨71, 716036, (some ⟨(-307024), (-2731775), 0, 1356050⟩)⟩ .empty) ⟨72, 728232, (some ⟨(-303274), (-2676978), 0, 1311319⟩)⟩ (.node (.node .empty ⟨73, 740779, (some ⟨(-299631), (-2624098), 0, 1268670⟩)⟩ .empty) ⟨74, 752543, (some ⟨(-107517), (-1275740), (-69359), 529139⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨78, 756391, (some ⟨(-5986), (-77974), 0, 0⟩)⟩ .empty) ⟨80, 756993, (some ⟨(-4529), (-75508), 0, 0⟩)⟩ .empty) ⟨82, 757507, (some ⟨(-3400), (-73467), 0, 0⟩)⟩ (.node .empty ⟨85, 758122, (some ⟨(-1981), (-70332), 0, 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨76, 755692, (some ⟨(-7662), (-80499), 0, 0⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨76, 755692, (some ⟨(-7662), (-80499), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨69, 692721, (some ⟨(-312916), (-2770840), 0, 1403122⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨69, 692721, (some ⟨(-312916), (-2770840), 0, 1403122⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨58, 592654, (some ⟨(-334493), (-2509252), 0, 1356421⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨58, 592654, (some ⟨(-334493), (-2509252), 0, 1356421⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨21, 454153, (some ⟨(-505504), (-1357081), 117986, 768568⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨21, 454153, (some ⟨(-505504), (-1357081), 117986, 768568⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-91), 375484, (some ⟨(-485053), 0, 73036, 32066⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-91), 375484, (some ⟨(-485053), 0, 73036, 32066⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 10 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-429), (-81940), (some ⟨0, (-61455), 0, 0⟩)⟩ .empty) ⟨(-389), (-80567), (some ⟨(-639), (-59849), 0, 0⟩)⟩ (.node .empty ⟨(-371), (-79870), (some ⟨(-1365), (-58996), 0, 0⟩)⟩ .empty)) ⟨(-362), (-79474), (some ⟨(-1715), (-56556), 0, 40⟩)⟩ (.node (.node .empty ⟨(-354), (-78325), (some ⟨(-2177), (-63325), 0, 5411⟩)⟩ .empty) ⟨(-346), (-77054), (some ⟨(-2758), (-73288), 0, 12537⟩)⟩ (.node .empty ⟨(-337), (-75079), (some ⟨(-3477), (-84230), 0, 21285⟩)⟩ .empty)))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-317), (-68398), (some ⟨(-5764), (-121321), 0, 50234⟩)⟩ .empty) ⟨(-305), (-62959), (some ⟨(-7765), (-154764), 0, 76730⟩)⟩ (.node .empty ⟨(-294), (-55325), (some ⟨(-10212), (-196271), 0, 110290⟩)⟩ .empty)) ⟨(-285), (-48158), (some ⟨(-12731), (-237428), 0, 145470⟩)⟩ (.node (.node .empty ⟨(-280), (-43212), (some ⟨(-14507), (-268650), 0, 171341⟩)⟩ .empty) ⟨(-275), (-36542), (some ⟨(-16390), (-298383), 0, 198423⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-327), (-71874), (some ⟨(-4494), (-100534), 0, 33929⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-327), (-71874), (some ⟨(-4494), (-100534), 0, 33929⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-267), (-22775), (some ⟨(-20050), (-357785), 0, 252997⟩)⟩ .empty) ⟨(-263), (-14188), (some ⟨(-22007), (-384673), 0, 281497⟩)⟩ (.node .empty ⟨(-260), (-6787), (some ⟨(-23670), (-408899), 0, 306489⟩)⟩ .empty)) ⟨(-257), 1651, (some ⟨(-25485), (-435335), 0, 334072⟩)⟩ (.node (.node .empty ⟨(-254), 10856, (some ⟨(-27473), (-464226), 0, 364569⟩)⟩ .empty) ⟨(-252), 16345, (some ⟨(-6202), (-282714), (-33616), 235651⟩)⟩ (.node .empty ⟨(-250), 22271, (some ⟨773, (-132647), (-55378), 126439⟩)⟩ .empty)))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-246), 29501, (some ⟨(-105195), 18549, 0, 0⟩)⟩ .empty) ⟨(-245), 30918, (some ⟨(-106839), 18825, 0, 0⟩)⟩ (.node .empty ⟨(-244), 32327, (some ⟨(-108755), 18503, 0, 0⟩)⟩ .empty)) ⟨(-243), 33752, (some ⟨(-110399), 18766, 0, 0⟩)⟩ (.node (.node .empty ⟨(-242), 35180, (some ⟨(-112050), 19022, 0, 0⟩)⟩ .empty) ⟨(-241), 36613, (some ⟨(-113948), 18662, 0, 0⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-248), 25862, (some ⟨(-25531), 16340, (-53097), 12127⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-248), 25862, (some ⟨(-25531), 16340, (-53097), 12127⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-271), (-30243), (some ⟨(-18010), (-322114), 0, 221669⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-271), (-30243), (some ⟨(-18010), (-322114), 0, 221669⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-239), 39499, (some ⟨(-117303), 18997, 0, 0⟩)⟩ .empty) ⟨(-238), 40953, (some ⟨(-119127), 18741, 0, 0⟩)⟩ (.node .empty ⟨(-237), 42415, (some ⟨(-120779), 18963, 0, 0⟩)⟩ .empty)) ⟨(-236), 43884, (some ⟨(-122436), 19177, 0, 0⟩)⟩ (.node (.node .empty ⟨(-235), 45359, (some ⟨(-124285), 18742, 0, 0⟩)⟩ .empty) ⟨(-234), 46843, (some ⟨(-126116), 18293, 0, 0⟩)⟩ (.node .empty ⟨(-233), 48332, (some ⟨(-127762), 18483, 0, 0⟩)⟩ .empty)))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-231), 51330, (some ⟨(-131211), 18181, 0, 0⟩)⟩ .empty) ⟨(-230), 53025, (some ⟨(-132990), 17680, 0, 0⟩)⟩ (.node .empty ⟨(-229), 54740, (some ⟨(-134660), 17647, 0, 0⟩)⟩ .empty)) ⟨(-228), 56361, (some ⟨(-136268), 17994, 0, 0⟩)⟩ (.node (.node .empty ⟨(-227), 58033, (some ⟨(-137913), 18148, 0, 0⟩)⟩ .empty) ⟨(-226), 59746, (some ⟨(-139573), 18164, 0, 0⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-232), 49829, (some ⟨(-129568), 18008, 0, 0⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-232), 49829, (some ⟨(-129568), 18008, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-224), 62951, (some ⟨(-142697), 19525, 0, 0⟩)⟩ .empty) ⟨(-223), 64564, (some ⟨(-144271), 20273, 0, 0⟩)⟩ (.node .empty ⟨(-222), 66204, (some ⟨(-145878), 20917, 0, 0⟩)⟩ .empty)) ⟨(-221), 67859, (some ⟨(-147503), 21537, 0, 0⟩)⟩ (.node (.node .empty ⟨(-220), 69520, (some ⟨(-149128), 22246, 0, 0⟩)⟩ .empty) ⟨(-219), 71200, (some ⟨(-150757), 22995, 0, 0⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-217), 74586, (some ⟨(-154134), 24193, 0, 0⟩)⟩ .empty) ⟨(-216), 76309, (some ⟨(-155813), 24937, 0, 0⟩)⟩ (.node .empty ⟨(-215), 78044, (some ⟨(-157514), 25673, 0, 0⟩)⟩ .empty)) ⟨(-214), 79793, (some ⟨(-159240), 26360, 0, 0⟩)⟩ (.node (.node .empty ⟨(-213), 81550, (some ⟨(-160998), 26925, 0, 0⟩)⟩ .empty) ⟨(-212), 83326, (some ⟨(-162762), 27531, 0, 0⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-218), 72883, (some ⟨(-152417), 23731, 0, 0⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-218), 72883, (some ⟨(-152417), 23731, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-225), 61353, (some ⟨(-141141), 18771, 0, 0⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-225), 61353, (some ⟨(-141141), 18771, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-240), 38052, (some ⟨(-115597), 18904, 0, 0⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-240), 38052, (some ⟨(-115597), 18904, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-210), 86923, (some ⟨(-166332), 28814, 0, 0⟩)⟩ .empty) ⟨(-209), 88756, (some ⟨(-168128), 29541, 0, 0⟩)⟩ (.node .empty ⟨(-208), 90594, (some ⟨(-169953), 30169, 0, 0⟩)⟩ .empty)) ⟨(-207), 92431, (some ⟨(-171806), 30695, 0, 0⟩)⟩ (.node (.node .empty ⟨(-206), 94289, (some ⟨(-173668), 31262, 0, 0⟩)⟩ .empty) ⟨(-205), 96161, (some ⟨(-175545), 31822, 0, 0⟩)⟩ (.node .empty ⟨(-204), 98082, (some ⟨(-177418), 32536, 0, 0⟩)⟩ .empty)))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-202), 101890, (some ⟨(-181254), 33582, 0, 0⟩)⟩ .empty) ⟨(-201), 103810, (some ⟨(-183195), 34071, 0, 0⟩)⟩ (.node .empty ⟨(-200), 105774, (some ⟨(-185139), 34670, 0, 0⟩)⟩ .empty)) ⟨(-199), 107756, (some ⟨(-187096), 35255, 0, 0⟩)⟩ (.node (.node .empty ⟨(-198), 109712, (some ⟨(-189086), 35717, 0, 0⟩)⟩ .empty) ⟨(-197), 111724, (some ⟨(-191076), 36301, 0, 0⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-203), 99973, (some ⟨(-179332), 33038, 0, 0⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-203), 99973, (some ⟨(-179332), 33038, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-195), 115419, (some ⟨(-195202), 35095, 0, 0⟩)⟩ .empty) ⟨(-194), 117482, (some ⟨(-197227), 34472, 0, 0⟩)⟩ (.node .empty ⟨(-193), 119658, (some ⟨(-199226), 70657, 0, (-23867)⟩)⟩ .empty)) ⟨(-192), 122290, (some ⟨(-218758), 16115, 17911, 0⟩)⟩ (.node (.node .empty ⟨(-191), 123996, (some ⟨(-221049), 16842, 18564, 0⟩)⟩ .empty) ⟨(-190), 125716, (some ⟨(-222885), 17082, 18757, 0⟩)⟩ (.node .empty ⟨(-189), 127446, (some ⟨(-224885), 17454, 19107, 0⟩)⟩ .empty)))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-187), 128957, (some ⟨(-249232), (-2725), 40743, 1⟩)⟩ .empty) ⟨(-186), 130271, (some ⟨(-250273), (-4499), 40595, 0⟩)⟩ (.node .empty ⟨(-185), 131591, (some ⟨(-251267), (-6277), 40447, 1⟩)⟩ .empty)) ⟨(-184), 132915, (some ⟨(-252213), (-8058), 40298, 0⟩)⟩ (.node (.node .empty ⟨(-183), 134243, (some ⟨(-253111), (-9843), 40150, 1⟩)⟩ .empty) ⟨(-182), 135569, (some ⟨(-254236), (-12667), 40325, 411⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-188), 128315, (some ⟨(-235070), 8860, 27818, 0⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-188), 128315, (some ⟨(-235070), 8860, 27818, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-196), 113396, (some ⟨(-193152), 35705, 0, 0⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-196), 113396, (some ⟨(-193152), 35705, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-180), 138459, (some ⟨(-257293), (-13904), 41020, 1209⟩)⟩ .empty) ⟨(-179), 139848, (some ⟨(-258804), (-14524), 41343, 1584⟩)⟩ (.node .empty ⟨(-178), 141198, (some ⟨(-260228), (-15118), 41589, 1879⟩)⟩ .empty)) ⟨(-177), 142494, (some ⟨(-262033), (-15860), 42161, 2513⟩)⟩ (.node (.node .empty ⟨(-176), 143717, (some ⟨(-266214), (-41920), 46552, 15686⟩)⟩ .empty) ⟨(-174), 145540, (some ⟨(-280485), (-160539), 65444, 75614⟩)⟩ (.node .empty ⟨(-171), 147968, (some ⟨(-286022), (-198671), 71312, 95383⟩)⟩ .empty)))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-165), 150826, (some ⟨(-291891), (-246450), 77598, 120602⟩)⟩ .empty) ⟨(-161), 152495, (some ⟨(-293558), (-264653), 79258, 130572⟩)⟩ (.node .empty ⟨(-156), 154645, (some ⟨(-294559), (-280360), 80074, 139645⟩)⟩ .empty)) ⟨(-149), 157261, (some ⟨(-294542), (-295571), 79657, 148989⟩)⟩ (.node (.node .empty ⟨(-141), 160319, (some ⟨(-293473), (-310472), 78113, 158637⟩)⟩ .empty) ⟨(-132), 164480, (some ⟨(-288805), (-327270), 73259, 168103⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-168), 149398, (some ⟨(-289869), (-229595), 75614, 111498⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-168), 149398, (some ⟨(-289869), (-229595), 75614, 111498⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-113), 175895, (some ⟨(-278761), (-376099), 62396, 199143⟩)⟩ .empty) ⟨(-103), 185607, (some ⟨(-272585), (-412578), 55350, 223698⟩)⟩ (.node .empty ⟨(-98), 191118, (some ⟨(-265611), (-429484), 48191, 233979⟩)⟩ .empty)) ⟨(-94), 196021, (some ⟨(-253737), (-435920), 37101, 235466⟩)⟩ (.node (.node .empty ⟨(-90), 203368, (some ⟨(-240011), (-450799), 24868, 241026⟩)⟩ .empty) ⟨(-87), 209218, (some ⟨(-232316), (-470237), 17775, 251524⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-81), 222125, (some ⟨(-216171), (-514221), 2778, 276663⟩)⟩ .empty) ⟨(-78), 231825, (some ⟨(-214955), (-563112), 0, 307368⟩)⟩ (.node .empty ⟨(-75), 242072, (some ⟨(-217808), (-632647), 0, 351622⟩)⟩ .empty)) ⟨(-72), 252458, (some ⟨(-220814), (-713152), 0, 402903⟩)⟩ (.node (.node .empty ⟨(-69), 263037, (some ⟨(-223927), (-808576), 0, 463592⟩)⟩ .empty) ⟨(-66), 277556, (some ⟨(-227043), (-922782), 0, 536489⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-84), 215051, (some ⟨(-223144), (-487713), 9518, 260915⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-84), 215051, (some ⟨(-223144), (-487713), 9518, 260915⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-123), 169754, (some ⟨(-286188), (-349834), 70110, 183060⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-123), 169754, (some ⟨(-286188), (-349834), 70110, 183060⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-181), 136999, (some ⟨(-255406), (-13151), 40360, 486⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-181), 136999, (some ⟨(-255406), (-13151), 40360, 486⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-211), 85116, (some ⟨(-164540), 28176, 0, 0⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-211), 85116, (some ⟨(-164540), 28176, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-61), 308459, (some ⟨(-232161), (-1165627), 0, 691916⟩)⟩ .empty) ⟨(-59), 321976, (some ⟨(-234610), (-1283539), 0, 767322⟩)⟩ (.node .empty ⟨(-57), 337474, (some ⟨(-237462), (-1415964), 0, 851582⟩)⟩ .empty)) ⟨(-55), 356671, (some ⟨(-241267), (-1549915), 0, 935386⟩)⟩ (.node (.node .empty ⟨(-54), 366763, (some ⟨(-232082), (-1563824), (-9495), 942238⟩)⟩ .empty) ⟨(-53), 375753, (some ⟨(-167186), (-1291242), (-62726), 767589⟩)⟩ (.node .empty ⟨(-52), 386395, (some ⟨(-132029), (-1152783), (-90328), 682103⟩)⟩ .empty)))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-50), 399447, (some ⟨(-263090), (-259753), (-4934), 89100⟩)⟩ .empty) ⟨(-49), 403082, (some ⟨(-259387), (-144362), 0, 27339⟩)⟩ (.node .empty ⟨(-48), 406270, (some ⟨(-258999), (-143600), 0, 26464⟩)⟩ .empty)) ⟨(-47), 409427, (some ⟨(-258578), (-142903), 0, 25626⟩)⟩ (.node (.node .empty ⟨(-46), 412553, (some ⟨(-258123), (-142269), 0, 24822⟩)⟩ .empty) ⟨(-45), 415649, (some ⟨(-257635), (-141697), 0, 24053⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-51), 393913, (some ⟨(-84573), (-730225), (-121579), 426295⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-51), 393913, (some ⟨(-84573), (-730225), (-121579), 426295⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-43), 421750, (some ⟨(-256559), (-140718), 0, 22603⟩)⟩ .empty) ⟨(-42), 424757, (some ⟨(-255972), (-140308), 0, 21921⟩)⟩ (.node .empty ⟨(-41), 427737, (some ⟨(-255353), (-139948), 0, 21267⟩)⟩ .empty)) ⟨(-40), 430687, (some ⟨(-254701), (-139636), 0, 20637⟩)⟩ (.node (.node .empty ⟨(-39), 433609, (some ⟨(-254017), (-139367), 0, 20030⟩)⟩ .empty) ⟨(-38), 436504, (some ⟨(-253301), (-139144), 0, 19447⟩)⟩ (.node .empty ⟨(-37), 439371, (some ⟨(-252554), (-138963), 0, 18885⟩)⟩ .empty)))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-35), 445023, (some ⟨(-250962), (-138718), 0, 17823⟩)⟩ .empty) ⟨(-34), 447807, (some ⟨(-250118), (-138651), 0, 17319⟩)⟩ (.node .empty ⟨(-33), 450565, (some ⟨(-249242), (-138622), 0, 16835⟩)⟩ .empty)) ⟨(-32), 453295, (some ⟨(-248334), (-138627), 0, 16368⟩)⟩ (.node (.node .empty ⟨(-31), 455997, (some ⟨(-247394), (-138666), 0, 15916⟩)⟩ .empty) ⟨(-30), 458671, (some ⟨(-246421), (-138736), 0, 15480⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-36), 442211, (some ⟨(-251774), (-138821), 0, 18344⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-36), 442211, (some ⟨(-251774), (-138821), 0, 18344⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-44), 418714, (some ⟨(-257113), (-141181), 0, 23314⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-44), 418714, (some ⟨(-257113), (-141181), 0, 23314⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨(-28), 463938, (some ⟨(-244380), (-138970), 0, 14653⟩)⟩ .empty) ⟨(-27), 466280, (some ⟨(-256076), (-128230), 11553, 0⟩)⟩ (.node .empty ⟨(-26), 468615, (some ⟨(-254486), (-128943), 11324, 0⟩)⟩ .empty)) ⟨(-25), 470933, (some ⟨(-252878), (-129660), 11100, 0⟩)⟩ (.node (.node .empty ⟨(-24), 473233, (some ⟨(-251253), (-130382), 10881, 0⟩)⟩ .empty) ⟨(-23), 475513, (some ⟨(-249608), (-131109), 10666, 0⟩)⟩ (.node .empty ⟨(-22), 477604, (some ⟨(-254988), (-137703), 17403, 0⟩)⟩ .empty)))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨(-20), 481812, (some ⟨(-250838), (-139142), 16472, 0⟩)⟩ .empty) ⟨(-19), 483900, (some ⟨(-248728), (-139833), 15999, 0⟩)⟩ (.node .empty ⟨(-18), 485979, (some ⟨(-246596), (-140504), 15522, 0⟩)⟩ .empty)) ⟨(-17), 488047, (some ⟨(-244441), (-141154), 15040, 0⟩)⟩ (.node (.node .empty ⟨(-16), 490105, (some ⟨(-242266), (-141784), 14554, 0⟩)⟩ .empty) ⟨(-15), 492153, (some ⟨(-240070), (-142392), 14063, 0⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨(-21), 479713, (some ⟨(-252925), (-138432), 16940, 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-21), 479713, (some ⟨(-252925), (-138432), 16940, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨(-13), 496220, (some ⟨(-235622), (-143543), 13070, 0⟩)⟩ .empty) ⟨(-12), 498238, (some ⟨(-233370), (-144085), 12568, 0⟩)⟩ (.node .empty ⟨(-11), 500247, (some ⟨(-231102), (-144604), 12062, 0⟩)⟩ .empty)) ⟨(-10), 502246, (some ⟨(-228818), (-145101), 11553, 0⟩)⟩ (.node (.node .empty ⟨(-9), 504234, (some ⟨(-226518), (-145574), 11040, 0⟩)⟩ .empty) ⟨(-8), 506215, (some ⟨(-224205), (-146023), 10524, 0⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨(-6), 510120, (some ⟨(-219626), (-150245), 9723, 1852⟩)⟩ .empty) ⟨(-5), 512070, (some ⟨(-217227), (-150244), 9144, 1645⟩)⟩ (.node .empty ⟨(-4), 514013, (some ⟨(-214830), (-150270), 8573, 1466⟩)⟩ .empty)) ⟨(-3), 515940, (some ⟨(-212421), (-151277), 8048, 1840⟩)⟩ (.node (.node .empty ⟨(-2), 517868, (some ⟨(-210017), (-150909), 7464, 1473⟩)⟩ .empty) ⟨(-1), 519788, (some ⟨(-207612), (-150845), 6898, 1287⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨(-7), 508172, (some ⟨(-221955), (-148383), 10163, 1053⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨(-7), 508172, (some ⟨(-221955), (-148383), 10163, 1053⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨(-14), 494191, (some ⟨(-237855), (-142978), 13569, 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-14), 494191, (some ⟨(-237855), (-142978), 13569, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-29), 461319, (some ⟨(-245417), (-138838), 0, 15059⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-29), 461319, (some ⟨(-245417), (-138838), 0, 15059⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨1, 523594, (some ⟨(-202763), (-151451), 5786, 1359⟩)⟩ .empty) ⟨2, 525487, (some ⟨(-200322), (-151878), 5227, 1485⟩)⟩ (.node .empty ⟨3, 527380, (some ⟨(-197952), (-152336), 4736, 1698⟩)⟩ .empty)) ⟨4, 529273, (some ⟨(-195730), (-152127), 4335, 1614⟩)⟩ (.node (.node .empty ⟨5, 531165, (some ⟨(-193727), (-151064), 4065, 1138⟩)⟩ .empty) ⟨6, 533655, (some ⟨(-200945), (-160408), 11889, 12334⟩)⟩ (.node .empty ⟨7, 535322, (some ⟨(-198487), (-160066), 11115, 11882⟩)⟩ .empty)))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨9, 538654, (some ⟨(-193556), (-159879), 9601, 11338⟩)⟩ .empty) ⟨10, 539522, (some ⟨(-199320), (-168221), 16025, 21016⟩)⟩ (.node .empty ⟨12, 541240, (some ⟨(-230587), (-203588), 45342, 62558⟩)⟩ .empty)) ⟨14, 542750, (some ⟨(-239787), (-217653), 54512, 77408⟩)⟩ (.node (.node .empty ⟨16, 544022, (some ⟨(-245058), (-227575), 60001, 87206⟩)⟩ .empty) ⟨19, 545561, (some ⟨(-249552), (-239286), 64914, 97684⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨8, 536988, (some ⟨(-196031), (-159810), 10354, 11503⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨8, 536988, (some ⟨(-196031), (-159810), 10354, 11503⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨27, 548722, (some ⟨(-253505), (-263938), 70151, 116404⟩)⟩ .empty) ⟨34, 551333, (some ⟨(-250874), (-279988), 69013, 125759⟩)⟩ (.node .empty ⟨41, 553865, (some ⟨(-249901), (-298882), 69150, 137769⟩)⟩ .empty)) ⟨48, 556239, (some ⟨(-248249), (-319079), 68656, 150306⟩)⟩ (.node (.node .empty ⟨55, 558732, (some ⟨(-243346), (-337331), 65396, 159906⟩)⟩ .empty) ⟨61, 561406, (some ⟨(-241099), (-358434), 64305, 172641⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨72, 566868, (some ⟨(-232950), (-401261), 59107, 196718⟩)⟩ .empty) ⟨77, 570105, (some ⟨(-229428), (-429189), 57003, 213706⟩)⟩ (.node .empty ⟨82, 573352, (some ⟨(-223476), (-454263), 52999, 226644⟩)⟩ .empty)) ⟨87, 577401, (some ⟨(-216131), (-483943), 47995, 242616⟩)⟩ (.node (.node .empty ⟨91, 581073, (some ⟨(-208852), (-509115), 42984, 255996⟩)⟩ .empty) ⟨94, 584110, (some ⟨(-205806), (-534372), 41218, 270638⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨67, 564142, (some ⟨(-238375), (-383112), 62879, 187577⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨67, 564142, (some ⟨(-238375), (-383112), 62879, 187577⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨22, 546990, (some ⟨(-251964), (-249573), 67800, 105968⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨22, 546990, (some ⟨(-251964), (-249573), 67800, 105968⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨98, 588494, (some ⟨(-198310), (-562724), 36285, 285281⟩)⟩ .empty) ⟨100, 590790, (some ⟨(-192843), (-573356), 32571, 289663⟩)⟩ (.node .empty ⟨102, 592815, (some ⟨(-188932), (-594517), 29958, 302438⟩)⟩ .empty)) ⟨104, 595067, (some ⟨(-183040), (-605928), 26020, 307246⟩)⟩ (.node (.node .empty ⟨106, 597790, (some ⟨(-179719), (-627070), 24024, 319276⟩)⟩ .empty) ⟨109, 602104, (some ⟨(-168864), (-640542), 16855, 323551⟩)⟩ (.node .empty ⟨112, 607511, (some ⟨(-158965), (-666442), 10316, 337414⟩)⟩ .empty)))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨118, 618177, (some ⟨(-141649), (-716438), 0, 361332⟩)⟩ .empty) ⟨121, 624258, (some ⟨(-139274), (-749930), 0, 376607⟩)⟩ (.node .empty ⟨124, 631063, (some ⟨(-136879), (-787275), 0, 393995⟩)⟩ .empty)) ⟨127, 638599, (some ⟨(-134309), (-823371), 0, 409666⟩)⟩ (.node (.node .empty ⟨130, 646941, (some ⟨(-131544), (-854106), 0, 420744⟩)⟩ .empty) ⟨133, 655184, (some ⟨(-128967), (-899047), 0, 441188⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨115, 612785, (some ⟨(-149756), (-691702), 4580, 350041⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨115, 612785, (some ⟨(-149756), (-691702), 4580, 350041⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨138, 672137, (some ⟨(-124180), (-945924), 0, 454160⟩)⟩ .empty) ⟨140, 679930, (some ⟨(-122263), (-962073), 0, 457260⟩)⟩ (.node .empty ⟨142, 688159, (some ⟨(-120292), (-968193), 0, 453643⟩)⟩ .empty)) ⟨143, 692487, (some ⟨(-119315), (-968842), 0, 450292⟩)⟩ (.node (.node .empty ⟨144, 696948, (some ⟨(-118354), (-969488), 0, 446984⟩)⟩ .empty) ⟨145, 701532, (some ⟨(-117405), (-970113), 0, 443710⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨147, 710036, (some ⟨(-44931), (-502812), (-29619), 180932⟩)⟩ .empty) ⟨149, 712407, (some ⟨(-11017), (-83039), 0, 0⟩)⟩ (.node .empty ⟨152, 713564, (some ⟨(-8184), (-78867), 0, 0⟩)⟩ .empty)) ⟨156, 714771, (some ⟨(-5528), (-74375), 0, 0⟩)⟩ (.node (.node .empty ⟨161, 715821, (some ⟨(-3637), (-71064), 0, 0⟩)⟩ .empty) ⟨169, 717244, (some ⟨(-1842), (-68058), 0, 0⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨146, 706233, (some ⟨(-116467), (-970686), 0, 440454⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨146, 706233, (some ⟨(-116467), (-970686), 0, 440454⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨136, 664735, (some ⟨(-126131), (-930911), 0, 451693⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨136, 664735, (some ⟨(-126131), (-930911), 0, 451693⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨96, 586187, (some ⟨(-200690), (-544271), 37680, 274645⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨96, 586187, (some ⟨(-200690), (-544271), 37680, 274645⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨0, 521694, (some ⟨(-205181), (-151406), 6348, 1458⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨0, 521694, (some ⟨(-205181), (-151406), 6348, 1458⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-63), 295347, (some ⟨(-230066), (-1060100), 0, 624356⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-63), 295347, (some ⟨(-230066), (-1060100), 0, 624356⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 10 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-768), (-87089), none⟩ .empty) ⟨(-767), (-86999), none⟩ (.node .empty ⟨(-766), (-86910), none⟩ .empty)) ⟨(-765), (-86820), none⟩ (.node (.node .empty ⟨(-764), (-86730), none⟩ .empty) ⟨(-763), (-86639), none⟩ (.node .empty ⟨(-762), (-86548), none⟩ .empty)))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-760), (-86365), none⟩ .empty) ⟨(-759), (-86273), none⟩ (.node .empty ⟨(-758), (-86181), none⟩ .empty)) ⟨(-757), (-86088), none⟩ (.node (.node .empty ⟨(-756), (-85995), none⟩ .empty) ⟨(-755), (-85902), none⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-761), (-86457), none⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-761), (-86457), none⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-753), (-85714), none⟩ .empty) ⟨(-752), (-85620), none⟩ (.node .empty ⟨(-751), (-85525), none⟩ .empty)) ⟨(-750), (-85430), none⟩ (.node (.node .empty ⟨(-749), (-85335), none⟩ .empty) ⟨(-748), (-85239), none⟩ (.node .empty ⟨(-747), (-85143), none⟩ .empty)))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-745), (-84949), none⟩ .empty) ⟨(-744), (-84852), none⟩ (.node .empty ⟨(-743), (-84754), none⟩ .empty)) ⟨(-742), (-84656), none⟩ (.node (.node .empty ⟨(-741), (-84558), none⟩ .empty) ⟨(-740), (-84459), none⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-746), (-85046), none⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-746), (-85046), none⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-754), (-85808), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-754), (-85808), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-738), (-84261), none⟩ .empty) ⟨(-737), (-84161), none⟩ (.node .empty ⟨(-736), (-84061), none⟩ .empty)) ⟨(-735), (-83960), none⟩ (.node (.node .empty ⟨(-734), (-83859), none⟩ .empty) ⟨(-733), (-83758), none⟩ (.node .empty ⟨(-732), (-83656), none⟩ .empty)))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-730), (-83451), none⟩ .empty) ⟨(-729), (-83348), none⟩ (.node .empty ⟨(-728), (-83245), none⟩ .empty)) ⟨(-727), (-83141), none⟩ (.node (.node .empty ⟨(-726), (-83037), none⟩ .empty) ⟨(-725), (-82932), none⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-731), (-83554), none⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-731), (-83554), none⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-723), (-82722), none⟩ .empty) ⟨(-722), (-82616), none⟩ (.node .empty ⟨(-721), (-82510), none⟩ .empty)) ⟨(-720), (-82403), none⟩ (.node (.node .empty ⟨(-719), (-82296), none⟩ .empty) ⟨(-718), (-82189), none⟩ (.node .empty ⟨(-717), (-82081), none⟩ .empty)))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-332), (-58017), (some ⟨(-63315), (-25388), 0, 0⟩)⟩ .empty) ⟨(-312), (-42033), (some ⟨(-79152), (-18875), 0, 0⟩)⟩ (.node .empty ⟨(-302), (-32921), (some ⟨(-88140), (-15214), 0, 0⟩)⟩ .empty)) ⟨(-296), (-26938), (some ⟨(-93924), (-13165), 0, 0⟩)⟩ (.node (.node .empty ⟨(-292), (-22846), (some ⟨(-97950), (-12711), 0, 0⟩)⟩ .empty) ⟨(-289), (-19496), (some ⟨(-109111), 16525, 8295, (-25434)⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-372), (-81990), (some ⟨(-11333), (-22449), (-15624), 0⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-372), (-81990), (some ⟨(-11333), (-22449), (-15624), 0⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-724), (-82827), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-724), (-82827), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-739), (-84360), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-739), (-84360), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-283), (-14960), (some ⟨(-125753), (-22624), 20386, (-5259)⟩)⟩ .empty) ⟨(-280), (-12916), (some ⟨(-128257), (-24391), 20970, (-3914)⟩)⟩ (.node .empty ⟨(-277), (-10930), (some ⟨(-130138), (-30889), 20926, 0⟩)⟩ .empty)) ⟨(-274), (-8806), (some ⟨(-132497), (-30577), 21339, 0⟩)⟩ (.node (.node .empty ⟨(-271), (-6908), (some ⟨(-134760), (-31467), 21682, 0⟩)⟩ .empty) ⟨(-268), (-4632), (some ⟨(-136226), (-31898), 21216, 0⟩)⟩ (.node .empty ⟨(-265), (-2249), (some ⟨(-137232), (-33103), 20372, 0⟩)⟩ .empty)))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-258), 3158, (some ⟨(-141511), (-61935), 22043, 14343⟩)⟩ .empty) ⟨(-251), 7118, (some ⟨(-147920), (-152662), 31097, 63662⟩)⟩ (.node .empty ⟨(-240), 13538, (some ⟨(-147583), (-185604), 30129, 84013⟩)⟩ .empty)) ⟨(-225), 22942, (some ⟨(-141209), (-211464), 22219, 102163⟩)⟩ (.node (.node .empty ⟨(-211), 35433, (some ⟨(-132596), (-232143), 11061, 119981⟩)⟩ .empty) ⟨(-199), 49343, (some ⟨(-125150), (-253865), 0, 142210⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-262), 115, (some ⟨(-137795), (-34793), 19242, 0⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-262), 115, (some ⟨(-137795), (-34793), 19242, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-184), 86978, (some ⟨(-123169), (-557207), 0, 356636⟩)⟩ .empty) ⟨(-180), 105249, (some ⟨(-110689), (-619212), (-14681), 398401⟩)⟩ (.node .empty ⟨(-177), 118479, (some ⟨(-72935), (-414349), (-57009), 259208⟩)⟩ .empty)) ⟨(-174), 125862, (some ⟨(-152380), (-46359), (-12708), 4294⟩)⟩ (.node (.node .empty ⟨(-171), 130840, (some ⟨(-164744), (-36498), (-554), 4787⟩)⟩ .empty) ⟨(-169), 134968, (some ⟨(-167688), (-32888), 0, 1698⟩)⟩ (.node .empty ⟨(-167), 139076, (some ⟨(-169422), (-32009), 0, 912⟩)⟩ .empty)))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-163), 147275, (some ⟨(-172741), (-31180), 0, 0⟩)⟩ .empty) ⟨(-161), 151360, (some ⟨(-174296), (-31356), 0, 0⟩)⟩ (.node .empty ⟨(-159), 155436, (some ⟨(-175840), (-31587), 0, 0⟩)⟩ .empty)) ⟨(-157), 159504, (some ⟨(-177370), (-31870), 0, 0⟩)⟩ (.node (.node .empty ⟨(-155), 163569, (some ⟨(-178887), (-32204), 0, 0⟩)⟩ .empty) ⟨(-153), 167629, (some ⟨(-180385), (-32590), 0, 0⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-165), 143178, (some ⟨(-171177), (-31057), 0, 0⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-165), 143178, (some ⟨(-171177), (-31057), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-191), 64874, (some ⟨(-123887), (-375597), 0, 229843⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-191), 64874, (some ⟨(-123887), (-375597), 0, 229843⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-149), 175885, (some ⟨(-183311), (-33520), 0, 0⟩)⟩ .empty) ⟨(-148), 177970, (some ⟨(-184025), (-33786), 0, 0⟩)⟩ (.node .empty ⟨(-147), 180056, (some ⟨(-184731), (-34066), 0, 0⟩)⟩ .empty)) ⟨(-146), 182145, (some ⟨(-185431), (-34357), 0, 0⟩)⟩ (.node (.node .empty ⟨(-145), 184235, (some ⟨(-186121), (-34660), 0, 0⟩)⟩ .empty) ⟨(-144), 186327, (some ⟨(-186803), (-34975), 0, 0⟩)⟩ (.node .empty ⟨(-143), 188417, (some ⟨(-187475), (-35306), 0, 0⟩)⟩ .empty)))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-141), 192603, (some ⟨(-188792), (-36001), 0, 0⟩)⟩ .empty) ⟨(-140), 194700, (some ⟨(-189439), (-36367), 0, 0⟩)⟩ (.node .empty ⟨(-139), 196795, (some ⟨(-190069), (-36744), 0, 0⟩)⟩ .empty)) ⟨(-138), 198893, (some ⟨(-190693), (-37132), 0, 0⟩)⟩ (.node (.node .empty ⟨(-137), 200986, (some ⟨(-191301), (-37537), 0, 0⟩)⟩ .empty) ⟨(-136), 203084, (some ⟨(-191902), (-37952), 0, 0⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-142), 190512, (some ⟨(-188141), (-35646), 0, 0⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-142), 190512, (some ⟨(-188141), (-35646), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-134), 207279, (some ⟨(-193062), (-38814), 0, 0⟩)⟩ .empty) ⟨(-133), 209373, (some ⟨(-193620), (-39266), 0, 0⟩)⟩ (.node .empty ⟨(-132), 211471, (some ⟨(-194167), (-39724), 0, 0⟩)⟩ .empty)) ⟨(-131), 213565, (some ⟨(-194697), (-40197), 0, 0⟩)⟩ (.node (.node .empty ⟨(-130), 215651, (some ⟨(-195206), (-40686), 0, 0⟩)⟩ .empty) ⟨(-129), 217731, (some ⟨(-195695), (-41190), 0, 0⟩)⟩ (.node .empty ⟨(-128), 219805, (some ⟨(-196161), (-41705), 0, 0⟩)⟩ .empty)))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-126), 223952, (some ⟨(-197967), (-43477), 904, 0⟩)⟩ .empty) ⟨(-125), 226001, (some ⟨(-199356), (-44795), 1907, 0⟩)⟩ (.node .empty ⟨(-124), 228026, (some ⟨(-199403), (-45170), 1607, 0⟩)⟩ .empty)) ⟨(-123), 230039, (some ⟨(-201002), (-46725), 2881, 0⟩)⟩ (.node (.node .empty ⟨(-122), 232048, (some ⟨(-201494), (-47505), 3064, 0⟩)⟩ .empty) ⟨(-121), 234062, (some ⟨(-201735), (-48117), 3012, 0⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-127), 221870, (some ⟨(-196606), (-42237), 0, 0⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-127), 221870, (some ⟨(-196606), (-42237), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-135), 205180, (some ⟨(-192486), (-38378), 0, 0⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-135), 205180, (some ⟨(-192486), (-38378), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-151), 171719, (some ⟨(-181862), (-33027), 0, 0⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-151), 171719, (some ⟨(-181862), (-33027), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-286), (-16859), (some ⟨(-112762), 26515, 9427, (-31543)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-286), (-16859), (some ⟨(-112762), 26515, 9427, (-31543)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-119), 238030, (some ⟨(-204658), (-51715), 5452, 0⟩)⟩ .empty) ⟨(-118), 239969, (some ⟨(-205683), (-48921), 6306, (-2963)⟩)⟩ (.node .empty ⟨(-117), 241911, (some ⟨(-205765), (-47718), 6232, (-4227)⟩)⟩ .empty)) ⟨(-116), 243832, (some ⟨(-206377), (-55006), 6699, 0⟩)⟩ (.node (.node .empty ⟨(-115), 245779, (some ⟨(-206452), (-55797), 6642, 0⟩)⟩ .empty) ⟨(-114), 247719, (some ⟨(-206429), (-56332), 6502, 0⟩)⟩ (.node .empty ⟨(-113), 249667, (some ⟨(-206587), (-57144), 6554, 0⟩)⟩ .empty)))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-111), 253575, (some ⟨(-206459), (-58338), 6258, 0⟩)⟩ .empty) ⟨(-110), 255528, (some ⟨(-206365), (-58911), 6101, 0⟩)⟩ (.node .empty ⟨(-109), 257490, (some ⟨(-206324), (-59603), 6008, 0⟩)⟩ .empty)) ⟨(-108), 259447, (some ⟨(-206099), (-60078), 5746, 0⟩)⟩ (.node (.node .empty ⟨(-107), 261419, (some ⟨(-206062), (-60824), 5682, 0⟩)⟩ .empty) ⟨(-106), 263393, (some ⟨(-205957), (-61521), 5565, 0⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-112), 251620, (some ⟨(-206388), (-57621), 6266, 0⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-112), 251620, (some ⟨(-206388), (-57621), 6266, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-104), 267351, (some ⟨(-205648), (-62855), 5275, 0⟩)⟩ .empty) ⟨(-103), 269302, (some ⟨(-205494), (-63395), 5151, 0⟩)⟩ (.node .empty ⟨(-102), 271288, (some ⟨(-205165), (-63903), 4864, 0⟩)⟩ .empty)) ⟨(-101), 273277, (some ⟨(-204944), (-64525), 4695, 0⟩)⟩ (.node (.node .empty ⟨(-100), 275245, (some ⟨(-204805), (-65047), 4620, 0⟩)⟩ .empty) ⟨(-99), 277259, (some ⟨(-204602), (-65333), 4490, 0⟩)⟩ (.node .empty ⟨(-98), 279267, (some ⟨(-204580), (-65811), 4546, 0⟩)⟩ .empty)))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-96), 283256, (some ⟨(-213660), (-57311), 13432, 0⟩)⟩ .empty) ⟨(-95), 285062, (some ⟨(-213648), (-57788), 13333, 0⟩)⟩ (.node .empty ⟨(-94), 286870, (some ⟨(-214002), (-58457), 13608, 0⟩)⟩ .empty)) ⟨(-93), 288589, (some ⟨(-218530), (-54923), 17983, 0⟩)⟩ (.node (.node .empty ⟨(-92), 290153, (some ⟨(-228221), (-52130), 27403, 0⟩)⟩ .empty) ⟨(-90), 293164, (some ⟨(-229655), (-53491), 28463, 0⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-97), 281454, (some ⟨(-213590), (-57144), 13456, 0⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-97), 281454, (some ⟨(-213590), (-57144), 13456, 0⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-105), 265370, (some ⟨(-205787), (-62165), 5398, 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-105), 265370, (some ⟨(-205787), (-62165), 5398, 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-86), 298983, (some ⟨(-233879), (-57349), 32129, 0⟩)⟩ .empty) ⟨(-84), 301839, (some ⟨(-233585), (-58631), 31677, 0⟩)⟩ (.node .empty ⟨(-82), 304699, (some ⟨(-233162), (-60060), 31148, 0⟩)⟩ .empty)) ⟨(-80), 307571, (some ⟨(-232821), (-61205), 30728, 0⟩)⟩ (.node (.node .empty ⟨(-78), 310468, (some ⟨(-233412), (-60627), 31072, 0⟩)⟩ .empty) ⟨(-75), 314744, (some ⟨(-236482), (-56772), 33052, 0⟩)⟩ (.node .empty ⟨(-70), 319587, (some ⟨(-259768), (-184089), 60369, 75334⟩)⟩ .empty)))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-46), 333717, (some ⟨(-264494), (-257799), 66842, 120329⟩)⟩ .empty) ⟨(-33), 342314, (some ⟨(-258222), (-276676), 60903, 130900⟩)⟩ (.node .empty ⟨(-21), 353599, (some ⟨(-232136), (-293394), 38942, 134324⟩)⟩ .empty)) ⟨(-12), 367221, (some ⟨(-217217), (-357322), 26325, 170911⟩)⟩ (.node (.node .empty ⟨(-4), 381610, (some ⟨(-199808), (-420333), 11846, 207408⟩)⟩ .empty) ⟨3, 398211, (some ⟨(-185058), (-474529), 0, 236422⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-59), 326748, (some ⟨(-267706), (-238106), 69628, 108828⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-59), 326748, (some ⟨(-267706), (-238106), 69628, 108828⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨13, 428270, (some ⟨(-190195), (-683209), 0, 355804⟩)⟩ .empty) ⟨17, 445543, (some ⟨(-193725), (-794693), 0, 419181⟩)⟩ (.node .empty ⟨20, 461803, (some ⟨(-196890), (-883305), 0, 468286⟩)⟩ .empty)) ⟨23, 474417, (some ⟨(-167148), (-251534), (-11425), 81471⟩)⟩ (.node (.node .empty ⟨26, 479700, (some ⟨(-176466), (-159696), 0, 25770⟩)⟩ .empty) ⟨29, 486029, (some ⟨(-172863), (-148356), 0, 18923⟩)⟩ (.node .empty ⟨32, 492100, (some ⟨(-169513), (-141502), 0, 14398⟩)⟩ .empty)))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨37, 501777, (some ⟨(-163681), (-132202), 0, 8153⟩)⟩ .empty) ⟨39, 505559, (some ⟨(-161327), (-129501), 0, 6199⟩)⟩ (.node .empty ⟨41, 509312, (some ⟨(-158971), (-127460), 0, 4570⟩)⟩ .empty)) ⟨43, 513007, (some ⟨(-156397), (-123910), 0, 2345⟩)⟩ (.node (.node .empty ⟨45, 516524, (some ⟨(-153890), (-121308), 0, 567⟩)⟩ .empty) ⟨47, 519878, (some ⟨(-151622), (-121570), 0, 0⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨35, 497861, (some ⟨(-165984), (-135144), 0, 10259⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨35, 497861, (some ⟨(-165984), (-135144), 0, 10259⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨9, 414839, (some ⟨(-187392), (-578938), 0, 294915⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨9, 414839, (some ⟨(-187392), (-578938), 0, 294915⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-88), 296155, (some ⟨(-230146), (-53858), 28615, 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-88), 296155, (some ⟨(-230146), (-53858), 28615, 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨51, 525933, (some ⟨(-146917), (-123561), 0, 0⟩)⟩ .empty) ⟨53, 529335, (some ⟨(-144348), (-123543), 0, 0⟩)⟩ (.node .empty ⟨55, 532565, (some ⟨(-141682), (-122793), 0, 0⟩)⟩ .empty)) ⟨56, 534144, (some ⟨(-140353), (-122355), 0, 0⟩)⟩ (.node (.node .empty ⟨57, 535704, (some ⟨(-139081), (-122231), 0, 0⟩)⟩ .empty) ⟨58, 537238, (some ⟨(-137751), (-121673), 0, 0⟩)⟩ (.node .empty ⟨59, 538750, (some ⟨(-136465), (-121340), 0, 0⟩)⟩ .empty)))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨61, 541712, (some ⟨(-133892), (-120441), 0, 0⟩)⟩ .empty) ⟨62, 543149, (some ⟨(-132655), (-120310), 0, 0⟩)⟩ (.node .empty ⟨63, 544586, (some ⟨(-131373), (-119608), 0, 0⟩)⟩ .empty)) ⟨64, 545996, (some ⟨(-130120), (-118919), 0, 0⟩)⟩ (.node (.node .empty ⟨65, 547378, (some ⟨(-128896), (-118243), 0, 0⟩)⟩ .empty) ⟨66, 548736, (some ⟨(-127699), (-117579), 0, 0⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨60, 540235, (some ⟨(-135206), (-121155), 0, 0⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨60, 540235, (some ⟨(-135206), (-121155), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨68, 551320, (some ⟨(-128258), (-113805), 2832, 0⟩)⟩ .empty) ⟨69, 552531, (some ⟨(-127390), (-113513), 3056, 0⟩)⟩ (.node .empty ⟨70, 553734, (some ⟨(-126315), (-113249), 3066, 0⟩)⟩ .empty)) ⟨71, 554911, (some ⟨(-125320), (-113008), 3152, 0⟩)⟩ (.node (.node .empty ⟨72, 556082, (some ⟨(-126697), (-110474), 5603, 0⟩)⟩ .empty) ⟨73, 557231, (some ⟨(-126681), (-109090), 6611, 0⟩)⟩ (.node .empty ⟨74, 558275, (some ⟨(-125694), (-109066), 6618, 0⟩)⟩ .empty)))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨76, 560387, (some ⟨(-123435), (-108926), 6345, 0⟩)⟩ .empty) ⟨77, 561387, (some ⟨(-122525), (-108829), 6426, 0⟩)⟩ (.node .empty ⟨78, 562430, (some ⟨(-121306), (-108760), 6196, 0⟩)⟩ .empty)) ⟨79, 563465, (some ⟨(-120378), (-108495), 6256, 0⟩)⟩ (.node (.node .empty ⟨80, 564469, (some ⟨(-119193), (-108643), 6052, 0⟩)⟩ .empty) ⟨81, 565516, (some ⟨(-118101), (-108356), 5945, 0⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨75, 559329, (some ⟨(-124635), (-108971), 6553, 0⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨75, 559329, (some ⟨(-124635), (-108971), 6553, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨67, 550070, (some ⟨(-128999), (-114435), 2469, 0⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨67, 550070, (some ⟨(-128999), (-114435), 2469, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨83, 567494, (some ⟨(-115980), (-108215), 5783, 0⟩)⟩ .empty) ⟨84, 568498, (some ⟨(-114732), (-108243), 5511, 0⟩)⟩ (.node .empty ⟨86, 570543, (some ⟨(-112722), (-107908), 5450, 0⟩)⟩ .empty)) ⟨88, 572538, (some ⟨(-110611), (-107647), 5275, 0⟩)⟩ (.node (.node .empty ⟨90, 574515, (some ⟨(-108252), (-107510), 4841, 0⟩)⟩ .empty) ⟨92, 576712, (some ⟨(-106093), (-107273), 4602, 0⟩)⟩ (.node .empty ⟨94, 578830, (some ⟨(-103768), (-107054), 4190, 0⟩)⟩ .empty)))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨98, 582849, (some ⟨(-98890), (-106245), 3104, 0⟩)⟩ .empty) ⟨100, 584897, (some ⟨(-99851), (-102493), 5925, 0⟩)⟩ (.node .empty ⟨102, 586589, (some ⟨(-98217), (-101591), 5982, 0⟩)⟩ .empty)) ⟨105, 589042, (some ⟨(-96888), (-99358), 7103, 0⟩)⟩ (.node (.node .empty ⟨108, 591147, (some ⟨(-95965), (-97373), 8358, 0⟩)⟩ .empty) ⟨112, 593800, (some ⟨(-94374), (-96293), 9219, 0⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨96, 580837, (some ⟨(-101104), (-106868), 3426, 0⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨96, 580837, (some ⟨(-101104), (-106868), 3426, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨135, 602781, (some ⟨(-108811), (-150902), 26600, 46546⟩)⟩ .empty) ⟨153, 608794, (some ⟨(-101065), (-184214), 22438, 65590⟩)⟩ (.node .empty ⟨167, 614900, (some ⟨(-91823), (-221121), 16925, 85950⟩)⟩ .empty)) ⟨178, 620966, (some ⟨(-80569), (-253052), 9937, 102342⟩)⟩ (.node (.node .empty ⟨187, 627641, (some ⟨(-68592), (-281665), 2587, 116770⟩)⟩ .empty) ⟨195, 634793, (some ⟨(-62140), (-311403), 0, 129952⟩)⟩ .empty))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨207, 648326, (some ⟨(-56882), (-364025), 0, 150734⟩)⟩ .empty) ⟨212, 655407, (some ⟨(-54630), (-383420), 0, 156504⟩)⟩ (.node .empty ⟨216, 661930, (some ⟨(-52854), (-397073), 0, 159527⟩)⟩ .empty)) ⟨219, 667579, (some ⟨(-51565), (-397954), 0, 155625⟩)⟩ (.node (.node .empty ⟨223, 670707, (some ⟨(-12411), (-83582), 0, 0⟩)⟩ .empty) ⟨232, 673705, (some ⟨(-5831), (-72961), 0, 0⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨202, 642131, (some ⟨(-59083), (-340204), 0, 141210⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨202, 642131, (some ⟨(-59083), (-340204), 0, 141210⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨120, 597317, (some ⟨(-109661), (-126200), 25011, 29545⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨120, 597317, (some ⟨(-109661), (-126200), 25011, 29545⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨82, 566495, (some ⟨(-117040), (-108382), 5864, 0⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨82, 566495, (some ⟨(-117040), (-108382), 5864, 0⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨49, 523197, (some ⟨(-149417), (-123222), 0, 0⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨49, 523197, (some ⟨(-149417), (-123222), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-120), 236071, (some ⟨(-202157), (-48883), 3161, 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-120), 236071, (some ⟨(-202157), (-48883), 3161, 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 10 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-307), (-42475), (some ⟨(-70468), (-178335), 0, 97676⟩)⟩ .empty) ⟨(-262), 14331, (some ⟨(-109011), (-28998), 0, 0⟩)⟩ (.node .empty ⟨(-232), 49478, (some ⟨(-129814), (-30509), 0, 0⟩)⟩ .empty)) ⟨(-211), 75673, (some ⟨(-143771), (-36954), 1609, 0⟩)⟩ (.node (.node .empty ⟨(-192), 94454, (some ⟨(-162132), (-39377), 10730, 0⟩)⟩ .empty) ⟨(-174), 117122, (some ⟨(-183465), (-46810), 25109, 0⟩)⟩ (.node .empty ⟨(-154), 141496, (some ⟨(-196248), (-79043), 31430, 20815⟩)⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-117), 180775, (some ⟨(-173231), (-270860), 13001, 137868⟩)⟩ .empty) ⟨(-107), 207065, (some ⟨(-161108), (-422128), 0, 233135⟩)⟩ (.node .empty ⟨(-98), 223022, (some ⟨(-166992), (-70551), (-2333), 3863⟩)⟩ .empty)) ⟨(-91), 236559, (some ⟨(-170951), (-65794), 0, 0⟩)⟩ (.node (.node .empty ⟨(-84), 250479, (some ⟨(-171329), (-66810), 0, 0⟩)⟩ .empty) ⟨(-79), 260204, (some ⟨(-171490), (-67999), 0, 0⟩)⟩ (.node .empty ⟨(-74), 269601, (some ⟨(-171389), (-69162), 0, 0⟩)⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-132), 163318, (some ⟨(-194076), (-244627), 33857, 120262⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-132), 163318, (some ⟨(-194076), (-244627), 33857, 120262⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-66), 284006, (some ⟨(-170775), (-71285), 0, 0⟩)⟩ .empty) ⟨(-63), 289199, (some ⟨(-170399), (-72155), 0, 0⟩)⟩ (.node .empty ⟨(-60), 294730, (some ⟨(-169888), (-72705), 0, 0⟩)⟩ .empty)) ⟨(-57), 300357, (some ⟨(-169350), (-73217), 0, 0⟩)⟩ (.node (.node .empty ⟨(-54), 305824, (some ⟨(-168749), (-73687), 0, 0⟩)⟩ .empty) ⟨(-52), 309386, (some ⟨(-168380), (-74343), 0, 0⟩)⟩ (.node .empty ⟨(-50), 313084, (some ⟨(-167934), (-74758), 0, 0⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-46), 320223, (some ⟨(-167015), (-75997), 0, 0⟩)⟩ .empty) ⟨(-44), 323701, (some ⟨(-166465), (-76317), 0, 0⟩)⟩ (.node .empty ⟨(-42), 327099, (some ⟨(-165902), (-76716), 0, 0⟩)⟩ .empty)) ⟨(-40), 330426, (some ⟨(-165314), (-77107), 0, 0⟩)⟩ (.node (.node .empty ⟨(-38), 333681, (some ⟨(-164702), (-77515), 0, 0⟩)⟩ .empty) ⟨(-36), 336859, (some ⟨(-164065), (-77991), 0, 0⟩)⟩ (.node .empty ⟨(-35), 338563, (some ⟨(-163730), (-78191), 0, 0⟩)⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-48), 316708, (some ⟨(-167459), (-75172), 0, 0⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-48), 316708, (some ⟨(-167459), (-75172), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-70), 276904, (some ⟨(-171154), (-70183), 0, 0⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-70), 276904, (some ⟨(-171154), (-70183), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-33), 342016, (some ⟨(-163046), (-78551), 0, 0⟩)⟩ .empty) ⟨(-32), 343727, (some ⟨(-162698), (-78662), 0, 0⟩)⟩ (.node .empty ⟨(-31), 346701, (some ⟨(-162340), (-38496), 0, (-26197)⟩)⟩ .empty)) ⟨(-30), 348349, (some ⟨(-162447), (-37457), 458, (-27089)⟩)⟩ (.node (.node .empty ⟨(-29), 350050, (some ⟨(-163704), (-35185), 2094, (-29468)⟩)⟩ .empty) ⟨(-28), 351699, (some ⟨(-163585), (-34963), 2357, (-29895)⟩)⟩ (.node .empty ⟨(-27), 353331, (some ⟨(-163489), (-34502), 2650, (-30429)⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-24), 356823, (some ⟨(-165096), (-31560), 5457, (-32882)⟩)⟩ .empty) ⟨(-22), 360122, (some ⟨(-165141), (-38161), 6335, (-29020)⟩)⟩ (.node .empty ⟨(-20), 363157, (some ⟨(-164086), (-40197), 6132, (-27955)⟩)⟩ .empty)) ⟨(-18), 366422, (some ⟨(-163049), (-41296), 5972, (-27612)⟩)⟩ (.node (.node .empty ⟨(-16), 369696, (some ⟨(-162034), (-42738), 5856, (-27065)⟩)⟩ .empty) ⟨(-14), 372779, (some ⟨(-160940), (-46556), 5683, (-24915)⟩)⟩ (.node .empty ⟨(-12), 376014, (some ⟨(-159692), (-44529), 5380, (-26594)⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-26), 354929, (some ⟨(-163141), (-34532), 2696, (-30569)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-26), 354929, (some ⟨(-163141), (-34532), 2696, (-30569)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-8), 382078, (some ⟨(-157322), (-54950), 4965, (-20362)⟩)⟩ .empty) ⟨(-6), 385220, (some ⟨(-155812), (-47176), 4464, (-25749)⟩)⟩ (.node .empty ⟨(-3), 389827, (some ⟨(-158563), (-46579), 8757, (-23404)⟩)⟩ .empty)) ⟨0, 393921, (some ⟨(-156779), (-54035), 8256, (-18701)⟩)⟩ (.node (.node .empty ⟨4, 399413, (some ⟨(-164362), (-57109), 17319, (-12997)⟩)⟩ .empty) ⟨9, 405683, (some ⟨(-165286), (-77608), 19897, 0⟩)⟩ (.node .empty ⟨16, 413941, (some ⟨(-163661), (-80258), 20834, 0⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨46, 440387, (some ⟨(-177420), (-165012), 40960, 60318⟩)⟩ .empty) ⟨69, 461663, (some ⟨(-144535), (-221403), 15441, 85833⟩)⟩ (.node .empty ⟨88, 493161, (some ⟨(-123581), (-334833), 0, 145468⟩)⟩ .empty)) ⟨109, 525862, (some ⟨(-106836), (-107200), 0, 0⟩)⟩ (.node (.node .empty ⟨138, 555234, (some ⟨(-81121), (-98205), 0, 0⟩)⟩ .empty) ⟨168, 576634, (some ⟨(-61576), (-87732), 1203, 0⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨26, 424955, (some ⟨(-158722), (-80757), 19545, 0⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨26, 424955, (some ⟨(-158722), (-80757), 19545, 0⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-10), 378782, (some ⟨(-158562), (-59169), 5215, (-17246)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-10), 378782, (some ⟨(-158562), (-59169), 5215, (-17246)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-34), 340295, (some ⟨(-163393), (-78342), 0, 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-34), 340295, (some ⟨(-163393), (-78342), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box001
