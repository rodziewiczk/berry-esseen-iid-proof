module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box002
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨0,1250,10000,11000⟩
def d : ℤ := 96
def c : ℤ := 40970
def checker1 := pointPass box start 0 10 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-375), (-40970), (some ⟨0, (-32244), 0, (-19474)⟩)⟩ .empty) ⟨(-315), (-40969), (some ⟨0, (-60982), 0, (-315)⟩)⟩ .empty) ⟨(-288), (-39961), (some ⟨5349, (-66270), (-5674), 4895⟩)⟩ (.node (.node .empty ⟨(-276), (-39084), (some ⟨6392, (-76705), (-6822), 12313⟩)⟩ .empty) ⟨(-269), (-38478), (some ⟨7169, (-83430), (-7698), 17198⟩)⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-257), (-37230), (some ⟨8527, (-99229), (-9156), 28213⟩)⟩ .empty) ⟨(-251), (-36486), (some ⟨9493, (-107220), (-10259), 34067⟩)⟩ .empty) ⟨(-246), (-35785), (some ⟨10422, (-114348), (-11332), 39357⟩)⟩ (.node (.node .empty ⟨(-241), (-35017), (some ⟨11588, (-123604), (-12543), 45706⟩)⟩ .empty) ⟨(-236), (-34161), (some ⟨12580, (-134187), (-13617), 53128⟩)⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-263), (-37885), (some ⟨7808, (-90867), (-8384), 22383⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-263), (-37885), (some ⟨7808, (-90867), (-8384), 22383⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-224), (-31643), (some ⟨15874, (-160415), (-17403), 72398⟩)⟩ .empty) ⟨(-220), (-30646), (some ⟨17066, (-172452), (-18709), 80906⟩)⟩ .empty) ⟨(-217), (-29827), (some ⟨18240, (-179583), (-20129), 86452⟩)⟩ (.node (.node .empty ⟨(-214), (-28941), (some ⟨19498, (-187184), (-21656), 92377⟩)⟩ .empty) ⟨(-211), (-27981), (some ⟨20652, (-198261), (-22937), 100268⟩)⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-205), (-25835), (some ⟨23465, (-219752), (-26235), 116220⟩)⟩ .empty) ⟨(-202), (-24625), (some ⟨25149, (-229935), (-28303), 124180⟩)⟩ .empty) ⟨(-199), (-23311), (some ⟨26765, (-244713), (-30122), 134794⟩)⟩ (.node (.node .empty ⟨(-196), (-21880), (some ⟨28527, (-260816), (-32104), 146360⟩)⟩ .empty) ⟨(-193), (-20322), (some ⟨30662, (-273799), (-34741), 156513⟩)⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-208), (-26955), (some ⟨21901, (-210249), (-24324), 108809⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-208), (-26955), (some ⟨21901, (-210249), (-24324), 108809⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-229), (-32784), (some ⟨14360, (-149022), (-15644), 63938⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-229), (-32784), (some ⟨14360, (-149022), (-15644), 63938⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-188), (-17402), (some ⟨34500, (-301089), (-39350), 177111⟩)⟩ .empty) ⟨(-186), (-16106), (some ⟨36311, (-309835), (-41701), 184416⟩)⟩ .empty) ⟨(-184), (-14728), (some ⟨38217, (-319032), (-44188), 192110⟩)⟩ (.node (.node .empty ⟨(-182), (-13264), (some ⟨40062, (-334430), (-46321), 203360⟩)⟩ .empty) ⟨(-180), (-11701), (some ⟨42031, (-350863), (-48597), 215366⟩)⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-174), (-6367), (some ⟨49080, (-392643), (-57539), 248441⟩)⟩ .empty) ⟨(-171), (-3281), (some ⟨53199, (-408571), (-63253), 262933⟩)⟩ .empty) ⟨(-168), 141, (some ⟨57597, (-433648), (-68978), 283094⟩)⟩ (.node (.node .empty ⟨(-165), 3932, (some ⟨62444, (-461125), (-75316), 305241⟩)⟩ .empty) ⟨(-162), 8154, (some ⟨67782, (-491076), (-82357), 329499⟩)⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-177), (-9162), (some ⟨45534, (-364270), (-53381), 227528⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-177), (-9162), (some ⟨45534, (-364270), (-53381), 227528⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-156), 18101, (some ⟨80040, (-548846), (-99420), 379190⟩)⟩ .empty) ⟨(-153), 23974, (some ⟨86923, (-575487), (-109610), 404064⟩)⟩ .empty) ⟨(-150), 30553, (some ⟨94401, (-604169), (-120884), 431127⟩)⟩ (.node (.node .empty ⟨(-147), 37945, (some ⟨102544, (-635109), (-133381), 460632⟩)⟩ .empty) ⟨(-144), 46260, (some ⟨110646, (-653635), (-147430), 483914⟩)⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-138), 66162, (some ⟨130952, (-708279), (-181109), 544101⟩)⟩ .empty) ⟨(-135), 78039, (some ⟨139277, (-713124), (-199434), 563017⟩)⟩ .empty) ⟨(-132), 91418, (some ⟨147620, (-717573), (-219165), 583086⟩)⟩ (.node .empty ⟨(-129), 106460, (some ⟨153904, (-703560), (-239593), 592927⟩)⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-141), 55617, (some ⟨120668, (-671573), (-164093), 507173⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-141), 55617, (some ⟨120668, (-671573), (-164093), 507173⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-159), 12857, (some ⟨73556, (-513526), (-90695), 350218⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-159), 12857, (some ⟨73556, (-513526), (-90695), 350218⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-190), (-18624), (some ⟨32977, (-287798), (-37613), 167485⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-190), (-18624), (some ⟨32977, (-287798), (-37613), 167485⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-124), 135609, (some ⟨160154, (-647336), (-275211), 590095⟩)⟩ .empty) ⟨(-122), 148793, (some ⟨158501, (-608642), (-288008), 579327⟩)⟩ .empty) ⟨(-120), 162877, (some ⟨155953, (-570324), (-300759), 569006⟩)⟩ (.node (.node .empty ⟨(-118), 177842, (some ⟨146954, (-503843), (-309968), 539512⟩)⟩ .empty) ⟨(-116), 193657, (some ⟨134093, (-429097), (-316824), 503649⟩)⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-114), 210248, (some ⟨117638, (-350170), (-321266), 463813⟩)⟩ .empty) ⟨(-113), 218800, (some ⟨108429, (-308428), (-322852), 441510⟩)⟩ .empty) ⟨(-112), 227502, (some ⟨96041, (-261564), (-322000), 415231⟩)⟩ (.node (.node .empty ⟨(-111), 236338, (some ⟨83895, (-219160), (-321220), 391713⟩)⟩ .empty) ⟨(-110), 245280, (some ⟨67710, (-166671), (-317316), 359681⟩)⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-115), 201859, (some ⟨127340, (-394344), (-320059), 487245⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-115), 201859, (some ⟨127340, (-394344), (-320059), 487245⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-108), 263406, (some ⟨34501, (-76141), (-308165), 304252⟩)⟩ .empty) ⟨(-107), 272556, (some ⟨16626, (-34142), (-302262), 277525⟩)⟩ .empty) ⟨(-106), 281779, (some ⟨2058, (-3892), (-298824), 259653⟩)⟩ (.node (.node .empty ⟨(-105), 291212, (some ⟨0, 0, (-305707), 264737⟩)⟩ .empty) ⟨(-104), 301006, (some ⟨0, 0, (-314611), 273641⟩)⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-102), 321765, (some ⟨0, 0, (-333483), 292513⟩)⟩ .empty) ⟨(-101), 332769, (some ⟨0, 0, (-343486), 302516⟩)⟩ .empty) ⟨(-100), 339263, (some ⟨(-338955), 176846, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-99), 344146, (some ⟨(-343972), 177534, (-40970), 0⟩)⟩ .empty) ⟨(-98), 350784, none⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-103), 311184, (some ⟨0, 0, (-323864), 282894⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-103), 311184, (some ⟨0, 0, (-323864), 282894⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-109), 254310, (some ⟨52285, (-122424), (-313757), 333274⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-109), 254310, (some ⟨52285, (-122424), (-313757), 333274⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-96), 359030, none⟩ .empty) ⟨(-95), 363219, none⟩ .empty) ⟨(-94), 367451, none⟩ (.node (.node .empty ⟨(-93), 371726, none⟩ .empty) ⟨(-92), 376044, none⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-90), 384810, none⟩ .empty) ⟨(-89), 389257, none⟩ .empty) ⟨(-88), 391267, (some ⟨(-465102), 78185, 40970, 0⟩)⟩ (.node (.node .empty ⟨(-87), 394727, (some ⟨(-467866), 76151, 40970, 0⟩)⟩ .empty) ⟨(-86), 397870, (some ⟨(-488136), 0, 65488, 24518⟩)⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-91), 380406, none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-91), 380406, none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-84), 401568, (some ⟨(-529262), (-204226), 120577, 102619⟩)⟩ .empty) ⟨(-83), 402895, (some ⟨(-532622), (-221188), 124082, 110161⟩)⟩ .empty) ⟨(-82), 404008, (some ⟨(-537240), (-256962), 130488, 126391⟩)⟩ (.node (.node .empty ⟨(-81), 404949, (some ⟨(-538467), (-286046), 133607, 138867⟩)⟩ .empty) ⟨(-80), 405786, (some ⟨(-540673), (-311470), 137000, 151198⟩)⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-77), 407793, (some ⟨(-541890), (-368641), 141265, 178939⟩)⟩ .empty) ⟨(-75), 408845, (some ⟨(-542713), (-398297), 143302, 194692⟩)⟩ .empty) ⟨(-73), 409761, (some ⟨(-542979), (-423111), 144525, 208244⟩)⟩ (.node .empty ⟨(-71), 410574, (some ⟨(-542905), (-444609), 145236, 220254⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-79), 406527, (some ⟨(-542248), (-333810), 139589, 162328⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-79), 406527, (some ⟨(-542248), (-333810), 139589, 162328⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-85), 400050, (some ⟨(-515973), (-128993), 102426, 72206⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-85), 400050, (some ⟨(-515973), (-128993), 102426, 72206⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-97), 354886, none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-97), 354886, none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-126), 123306, (some ⟨160999, (-686930), (-262403), 601643⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-126), 123306, (some ⟨160999, (-686930), (-262403), 601643⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-66), 412335, (some ⟨(-542065), (-487621), 145786, 244971⟩)⟩ .empty) ⟨(-63), 413278, (some ⟨(-541241), (-509811), 145618, 258071⟩)⟩ .empty) ⟨(-60), 414173, (some ⟨(-537724), (-527005), 143194, 267026⟩)⟩ (.node (.node .empty ⟨(-57), 415038, (some ⟨(-536808), (-545066), 142711, 277924⟩)⟩ .empty) ⟨(-54), 415895, (some ⟨(-535779), (-562706), 142087, 288685⟩)⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-48), 417617, (some ⟨(-530900), (-593200), 138483, 306119⟩)⟩ .empty) ⟨(-45), 418500, (some ⟨(-529594), (-610425), 137518, 316861⟩)⟩ .empty) ⟨(-42), 419411, (some ⟨(-528440), (-626984), 136636, 327168⟩)⟩ (.node (.node .empty ⟨(-39), 420357, (some ⟨(-527527), (-642865), 135921, 336971⟩)⟩ .empty) ⟨(-36), 421346, (some ⟨(-525955), (-661369), 134662, 348688⟩)⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-51), 416752, (some ⟨(-534712), (-579827), 141378, 299214⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-51), 416752, (some ⟨(-534712), (-579827), 141378, 299214⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-30), 423482, (some ⟨(-520235), (-694382), 130112, 368067⟩)⟩ .empty) ⟨(-27), 424641, (some ⟨(-519165), (-712777), 129225, 379432⟩)⟩ .empty) ⟨(-24), 425876, (some ⟨(-517262), (-734337), 127617, 393153⟩)⟩ (.node (.node .empty ⟨(-21), 427195, (some ⟨(-512771), (-751144), 124066, 402178⟩)⟩ .empty) ⟨(-18), 428612, (some ⟨(-511150), (-773915), 122692, 416388⟩)⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-12), 431805, (some ⟨(-507278), (-825467), 119379, 448712⟩)⟩ .empty) ⟨(-9), 433611, (some ⟨(-500714), (-851383), 114016, 464111⟩)⟩ .empty) ⟨(-6), 435584, (some ⟨(-495815), (-875467), 110205, 477220⟩)⟩ (.node (.node .empty ⟨(-4), 437005, (some ⟨(-494589), (-896855), 109186, 490266⟩)⟩ .empty) ⟨(-2), 438523, (some ⟨(-492041), (-921968), 106954, 506342⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-15), 430143, (some ⟨(-508446), (-800541), 120350, 433536⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-15), 430143, (some ⟨(-508446), (-800541), 120350, 433536⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-33), 422385, (some ⟨(-524676), (-679279), 133619, 359916⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-33), 422385, (some ⟨(-524676), (-679279), 133619, 359916⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨2, 441895, (some ⟨(-484208), (-968696), 100613, 534101⟩)⟩ .empty) ⟨4, 443760, (some ⟨(-478949), (-989874), 96569, 545397⟩)⟩ .empty) ⟨6, 445746, (some ⟨(-476924), (-1019784), 94881, 563680⟩)⟩ (.node (.node .empty ⟨8, 447867, (some ⟨(-473131), (-1054306), 91545, 585814⟩)⟩ .empty) ⟨9, 448981, (some ⟨(-471946), (-1071164), 90552, 596150⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨11, 451306, (some ⟨(-465893), (-1098216), 85900, 610991⟩)⟩ .empty) ⟨12, 452521, (some ⟨(-459198), (-1110699), 80536, 618038⟩)⟩ .empty) ⟨13, 453770, (some ⟨(-457731), (-1129485), 79310, 629550⟩)⟩ (.node (.node .empty ⟨14, 455060, (some ⟨(-456215), (-1148889), 78044, 641441⟩)⟩ .empty) ⟨16, 457767, (some ⟨(-449413), (-1180188), 72841, 658854⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨10, 450125, (some ⟨(-467190), (-1080435), 86982, 600109⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨10, 450125, (some ⟨(-467190), (-1080435), 86982, 600109⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨20, 463667, (some ⟨(-438536), (-1258322), 64300, 704818⟩)⟩ .empty) ⟨22, 466900, (some ⟨(-430795), (-1295486), 58420, 725685⟩)⟩ .empty) ⟨24, 470319, (some ⟨(-420168), (-1337869), 49861, 751322⟩)⟩ (.node (.node .empty ⟨26, 473954, (some ⟨(-415282), (-1391470), 45827, 784051⟩)⟩ .empty) ⟨28, 477801, (some ⟨(-402480), (-1422770), 36492, 799400⟩)⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨32, 486226, (some ⟨(-382974), (-1517093), 21855, 852983⟩)⟩ .empty) ⟨34, 490833, (some ⟨(-369227), (-1572015), 10882, 886567⟩)⟩ .empty) ⟨37, 498280, (some ⟨(-354778), (-1661480), 0, 938445⟩)⟩ (.node .empty ⟨39, 503755, (some ⟨(-353446), (-1730212), 0, 975429⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨30, 481891, (some ⟨(-396744), (-1482291), 31795, 835628⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨30, 481891, (some ⟨(-396744), (-1482291), 31795, 835628⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨18, 460631, (some ⟨(-442299), (-1213161), 67416, 677238⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨18, 460631, (some ⟨(-442299), (-1213161), 67416, 677238⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨0, 440153, (some ⟨(-489266), (-948880), 104514, 523607⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨0, 440153, (some ⟨(-489266), (-948880), 104514, 523607⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨43, 516435, (some ⟨(-350351), (-1875330), 0, 1051614⟩)⟩ .empty) ⟨45, 523748, (some ⟨(-348266), (-1945420), 0, 1085930⟩)⟩ .empty) ⟨47, 531793, (some ⟨(-346882), (-2033640), 0, 1132615⟩)⟩ (.node (.node .empty ⟨49, 540630, (some ⟨(-343146), (-2109275), (-1207), 1169077⟩)⟩ .empty) ⟨51, 550130, (some ⟨(-319892), (-2145533), (-16641), 1182906⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨53, 560179, (some ⟨(-296029), (-2182446), (-32187), 1197206⟩)⟩ .empty) ⟨54, 565426, (some ⟨(-285965), (-2214522), (-38836), 1213402⟩)⟩ .empty) ⟨55, 570809, (some ⟨(-271570), (-2220198), (-47819), 1212115⟩)⟩ (.node (.node .empty ⟨56, 576335, (some ⟨(-261073), (-2252948), (-54660), 1228662⟩)⟩ .empty) ⟨57, 582001, (some ⟨(-246461), (-2258637), (-63590), 1227498⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨52, 555082, (some ⟨(-310212), (-2176784), (-23146), 1198622⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨52, 555082, (some ⟨(-310212), (-2176784), (-23146), 1198622⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨59, 593752, (some ⟨(-211625), (-2275186), (-85950), 1231838⟩)⟩ .empty) ⟨60, 599831, (some ⟨(-193598), (-2253073), (-96017), 1213235⟩)⟩ .empty) ⟨61, 606034, (some ⟨(-178958), (-2258445), (-104457), 1212429⟩)⟩ (.node (.node .empty ⟨62, 612362, (some ⟨(-161389), (-2236367), (-113871), 1194367⟩)⟩ .empty) ⟨63, 618800, (some ⟨(-146843), (-2241538), (-121997), 1193723⟩)⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨65, 631988, (some ⟨(-112984), (-2197997), (-139173), 1159261⟩)⟩ .empty) ⟨66, 638714, (some ⟨(-94494), (-2150937), (-147571), 1126884⟩)⟩ .empty) ⟨67, 645500, (some ⟨(-78581), (-2130280), (-155097), 1111114⟩)⟩ (.node (.node .empty ⟨68, 652334, (some ⟨(-61341), (-2085388), (-162352), 1080868⟩)⟩ .empty) ⟨69, 659197, (some ⟨(-39506), (-2046438), (-173642), 1057762⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨64, 625350, (some ⟨(-129751), (-2219669), (-130771), 1176292⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨64, 625350, (some ⟨(-129751), (-2219669), (-130771), 1176292⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨58, 587808, (some ⟨(-226354), (-2269605), (-77176), 1232821⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨58, 587808, (some ⟨(-226354), (-2269605), (-77176), 1232821⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨71, 672908, (some ⟨(-6696), (-1920159), (-184360), 977499⟩)⟩ .empty) ⟨72, 679705, (some ⟨8237, (-1861519), (-188660), 940814⟩)⟩ .empty) ⟨73, 686428, (some ⟨22797, (-1786586), (-191694), 895063⟩)⟩ (.node (.node .empty ⟨74, 693041, (some ⟨36859, (-1681384), (-192529), 832370⟩)⟩ .empty) ⟨75, 699511, (some ⟨49078, (-1601454), (-193293), 785062⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨77, 711865, (some ⟨69615, (-1392408), (-188711), 664542⟩)⟩ .empty) ⟨78, 717676, (some ⟨77380, (-1286585), (-184325), 604823⟩)⟩ .empty) ⟨79, 723188, (some ⟨83199, (-1173199), (-177927), 541794⟩)⟩ (.node (.node .empty ⟨80, 728356, (some ⟨86676, (-1049883), (-169037), 474336⟩)⟩ .empty) ⟨81, 733147, (some ⟨88184, (-932106), (-158978), 410941⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨76, 705797, (some ⟨60160, (-1498274), (-191748), 725139⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨76, 705797, (some ⟨60160, (-1498274), (-191748), 725139⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨83, 741440, (some ⟨84020, (-692052), (-133016), 285052⟩)⟩ .empty) ⟨84, 744880, (some ⟨78099, (-571799), (-117060), 223806⟩)⟩ .empty) ⟨85, 747811, (some ⟨71396, (-458682), (-101134), 168412⟩)⟩ (.node (.node .empty ⟨86, 750215, (some ⟨60985, (-351345), (-82706), 116052⟩)⟩ .empty) ⟨87, 752117, (some ⟨48684, (-251546), (-63439), 68723⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨89, 754747, (some ⟨42103, (-189713), (-51076), 40848⟩)⟩ .empty) ⟨90, 755475, (some ⟨21915, (-94251), (-25718), 0⟩)⟩ .empty) ⟨92, 756707, (some ⟨23652, (-92260), (-26086), 0⟩)⟩ (.node .empty ⟨94, 757892, (some ⟨25285, (-90264), (-26453), 1⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨88, 753481, (some ⟨40358, (-188529), (-50519), 40130⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨88, 753481, (some ⟨40358, (-188529), (-50519), 40130⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨82, 737519, (some ⟨87281, (-811577), (-146869), 347157⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨82, 737519, (some ⟨87281, (-811577), (-146869), 347157⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨70, 666061, (some ⟨(-22581), (-1981688), (-179385), 1016390⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨70, 666061, (some ⟨(-22581), (-1981688), (-179385), 1016390⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨41, 509788, (some ⟨(-352029), (-1802465), 0, 1013921⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨41, 509788, (some ⟨(-352029), (-1802465), 0, 1013921⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-69), 411317, (some ⟨(-542616), (-463636), 145604, 231084⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-69), 411317, (some ⟨(-542616), (-463636), 145604, 231084⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 10 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-415), (-80984), (some ⟨(-1), (-29629), 0, (-21217)⟩)⟩ .empty) ⟨(-370), (-80371), (some ⟨498, (-59354), (-1567), 0⟩)⟩ (.node .empty ⟨(-350), (-79243), (some ⟨138, (-58447), (-2252), 0⟩)⟩ .empty)) ⟨(-340), (-78358), (some ⟨2485, (-56153), (-5448), 0⟩)⟩ (.node (.node .empty ⟨(-330), (-76849), (some ⟨4492, (-55126), (-8678), 970⟩)⟩ .empty) ⟨(-319), (-74143), (some ⟨5112, (-63219), (-10712), 7899⟩)⟩ (.node .empty ⟨(-310), (-72217), (some ⟨5732, (-71312), (-12794), 14876⟩)⟩ .empty)))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-301), (-69878), (some ⟨6342, (-83700), (-15068), 24743⟩)⟩ .empty) ⟨(-297), (-68450), (some ⟨6871, (-85841), (-16707), 27569⟩)⟩ (.node .empty ⟨(-292), (-66394), (some ⟨7278, (-95638), (-18276), 35166⟩)⟩ .empty)) ⟨(-287), (-64121), (some ⟨8015, (-99882), (-20725), 40059⟩)⟩ (.node (.node .empty ⟨(-282), (-61490), (some ⟨8754, (-105901), (-23350), 46243⟩)⟩ .empty) ⟨(-277), (-58506), (some ⟨9572, (-111314), (-26414), 52462⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-305), (-70952), (some ⟨6059, (-77777), (-14005), 20047⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-305), (-70952), (some ⟨6059, (-77777), (-14005), 20047⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-266), (-50498), (some ⟨11572, (-128021), (-34470), 70410⟩)⟩ .empty) ⟨(-259), (-43692), (some ⟨13043, (-140436), (-40979), 84274⟩)⟩ (.node .empty ⟨(-252), (-35470), (some ⟨14312, (-143017), (-49203), 93743⟩)⟩ .empty)) ⟨(-245), (-25442), (some ⟨15559, (-150122), (-58756), 107386⟩)⟩ (.node (.node .empty ⟨(-238), (-13313), (some ⟨16103, (-145674), (-70307), 115588⟩)⟩ .empty) ⟨(-233), (-3035), (some ⟨15470, (-139712), (-79252), 120995⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-224), 19089, (some ⟨10015, (-106802), (-96200), 118692⟩)⟩ .empty) ⟨(-220), 30526, (some ⟨4383, (-82476), (-102959), 111968⟩)⟩ (.node .empty ⟨(-216), 42924, (some ⟨(-5273), (-46703), (-107648), 97141⟩)⟩ .empty)) ⟨(-213), 52833, (some ⟨(-15298), (-16585), (-109382), 83054⟩)⟩ (.node (.node .empty ⟨(-210), 63116, (some ⟨(-26582), 11717, (-110241), 69384⟩)⟩ .empty) ⟨(-208), 70709, (some ⟨(-27812), 12251, (-115997), 75027⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-228), 8588, (some ⟨13073, (-121506), (-88633), 119376⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-228), 8588, (some ⟨13073, (-121506), (-88633), 119376⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-272), (-55052), (some ⟨10401, (-122724), (-29501), 62463⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-272), (-55052), (some ⟨10401, (-122724), (-29501), 62463⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-204), 88053, (some ⟨(-30365), 12995, (-128833), 87863⟩)⟩ .empty) ⟨(-203), 92680, (some ⟨(-31079), 13227, (-132296), 91326⟩)⟩ (.node .empty ⟨(-202), 95135, (some ⟨(-114924), 57151, (-59133), 18163⟩)⟩ .empty)) ⟨(-201), 97963, (some ⟨(-137730), 68428, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-200), 100737, (some ⟨(-140488), 69116, (-40970), 0⟩)⟩ .empty) ⟨(-199), 103524, (some ⟨(-143247), 69786, (-40970), 0⟩)⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-197), 109151, (some ⟨(-148769), 71107, (-40970), 0⟩)⟩ .empty) ⟨(-196), 112741, (some ⟨(-169432), 82673, (-22711), (-18259)⟩)⟩ (.node .empty ⟨(-195), 115234, (some ⟨(-171984), 60191, (-22596), (-3110)⟩)⟩ .empty)) ⟨(-194), 117751, (some ⟨(-174734), 85026, (-22291), (-18679)⟩)⟩ (.node (.node .empty ⟨(-193), 120272, (some ⟨(-177216), 85694, (-22279), (-18691)⟩)⟩ .empty) ⟨(-192), 121497, (some ⟨(-200210), 64459, (-1341), (-17717)⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-198), 106329, (some ⟨(-146008), 70443, (-40970), 0⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-198), 106329, (some ⟨(-146008), 70443, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-190), 125746, (some ⟨(-204704), 65534, (-1008), (-17743)⟩)⟩ .empty) ⟨(-189), 127798, (some ⟨(-207675), 71978, (-128), (-21261)⟩)⟩ (.node .empty ⟨(-188), 129999, (some ⟨(-209918), 99388, 0, (-39726)⟩)⟩ .empty)) ⟨(-187), 132156, (some ⟨(-212008), 38838, 0, 0⟩)⟩ (.node (.node .empty ⟨(-186), 134355, (some ⟨(-214070), 38175, 0, 0⟩)⟩ .empty) ⟨(-185), 136561, (some ⟨(-216104), 37499, 0, 0⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-183), 141022, (some ⟨(-220087), 36108, 0, 0⟩)⟩ .empty) ⟨(-182), 143289, (some ⟨(-222083), 35785, 0, 0⟩)⟩ (.node .empty ⟨(-181), 146207, (some ⟨(-239619), 15047, 17873, 0⟩)⟩ .empty)) ⟨(-180), 148065, (some ⟨(-241661), 15248, 18205, 0⟩)⟩ (.node (.node .empty ⟨(-179), 149926, (some ⟨(-243840), 15326, 18681, 0⟩)⟩ .empty) ⟨(-178), 151121, (some ⟨(-252786), 6177, 26981, 0⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-184), 138775, (some ⟨(-218110), 36810, 0, 0⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-184), 138775, (some ⟨(-218110), 36810, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-191), 123600, (some ⟨(-202907), 69148, (-715), (-20190)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-191), 123600, (some ⟨(-202907), 69148, (-715), (-20190)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-206), 79155, (some ⟨(-29045), 12603, (-122206), 81236⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-206), 79155, (some ⟨(-29045), 12603, (-122206), 81236⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-176), 153690, (some ⟨(-266582), (-11161), 40040, 1⟩)⟩ .empty) ⟨(-175), 155124, (some ⟨(-267380), (-12962), 39890, 1⟩)⟩ (.node .empty ⟨(-174), 156560, (some ⟨(-268129), (-14766), 39740, 1⟩)⟩ .empty)) ⟨(-173), 157997, (some ⟨(-268828), (-16572), 39589, 0⟩)⟩ (.node (.node .empty ⟨(-172), 159468, (some ⟨(-272733), (-28129), 43200, 4575⟩)⟩ .empty) ⟨(-171), 160949, (some ⟨(-274361), (-28854), 43647, 5082⟩)⟩ (.node .empty ⟨(-170), 162315, (some ⟨(-274542), (-29046), 42969, 4420⟩)⟩ .empty)))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-168), 165124, (some ⟨(-277412), (-30379), 43552, 5114⟩)⟩ .empty) ⟨(-166), 167250, (some ⟨(-284705), (-129467), 56644, 52722⟩)⟩ (.node .empty ⟨(-164), 168702, (some ⟨(-288686), (-176120), 62828, 75677⟩)⟩ .empty)) ⟨(-161), 170771, (some ⟨(-291568), (-219933), 67768, 97154⟩)⟩ (.node (.node .empty ⟨(-157), 172537, (some ⟨(-293506), (-250094), 70709, 112505⟩)⟩ .empty) ⟨(-153), 174073, (some ⟨(-294305), (-265367), 71652, 120765⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-169), 163739, (some ⟨(-275914), (-29686), 43214, 4718⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-169), 163739, (some ⟨(-275914), (-29686), 43214, 4718⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-143), 177454, (some ⟨(-294186), (-289243), 71376, 134610⟩)⟩ .empty) ⟨(-137), 179626, (some ⟨(-293562), (-300623), 70425, 141687⟩)⟩ (.node .empty ⟨(-132), 181631, (some ⟨(-289809), (-308076), 67016, 144976⟩)⟩ .empty)) ⟨(-126), 184478, (some ⟨(-288816), (-321468), 65639, 153544⟩)⟩ (.node (.node .empty ⟨(-120), 187356, (some ⟨(-287261), (-336072), 63715, 162875⟩)⟩ .empty) ⟨(-114), 190829, (some ⟨(-282475), (-349160), 59120, 170183⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-104), 197110, (some ⟨(-276627), (-385628), 52484, 195110⟩)⟩ .empty) ⟨(-99), 201013, (some ⟨(-269622), (-402284), 45678, 205656⟩)⟩ (.node .empty ⟨(-95), 204727, (some ⟨(-266539), (-419558), 42025, 217620⟩)⟩ .empty)) ⟨(-91), 208664, (some ⟨(-262514), (-439742), 37381, 231879⟩)⟩ (.node (.node .empty ⟨(-88), 212304, (some ⟨(-256752), (-449446), 31834, 237490⟩)⟩ .empty) ⟨(-85), 216065, (some ⟨(-253581), (-466658), 28039, 249503⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-109), 193848, (some ⟨(-280253), (-365189), 56491, 180872⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-109), 193848, (some ⟨(-280253), (-365189), 56491, 180872⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-148), 175840, (some ⟨(-294348), (-279529), 71786, 128640⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-148), 175840, (some ⟨(-294348), (-279529), 71786, 128640⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-77), 227941, (some ⟨(-237295), (-509439), 11470, 277647⟩)⟩ .empty) ⟨(-73), 235804, (some ⟨(-227098), (-537835), 1072, 297082⟩)⟩ (.node .empty ⟨(-69), 246666, (some ⟨(-228380), (-579649), 0, 322712⟩)⟩ .empty)) ⟨(-65), 257163, (some ⟨(-221827), (-640639), (-8473), 364825⟩)⟩ (.node (.node .empty ⟨(-61), 269288, (some ⟨(-202146), (-677111), (-27566), 390703⟩)⟩ .empty) ⟨(-58), 279599, (some ⟨(-187482), (-712304), (-42494), 416621⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-52), 303555, (some ⟨(-155112), (-755372), (-75067), 449255⟩)⟩ .empty) ⟨(-49), 316196, (some ⟨(-141801), (-773642), (-89211), 462508⟩)⟩ (.node .empty ⟨(-47), 324559, (some ⟨(-132823), (-782388), (-98685), 469064⟩)⟩ .empty)) ⟨(-45), 334228, (some ⟨(-122501), (-778637), (-108780), 467448⟩)⟩ (.node (.node .empty ⟨(-43), 344662, (some ⟨(-113910), (-780143), (-117729), 469221⟩)⟩ .empty) ⟨(-41), 355490, (some ⟨(-106233), (-780770), (-125931), 470253⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-55), 291117, (some ⟨(-170316), (-735438), (-59499), 434317⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-55), 291117, (some ⟨(-170316), (-735438), (-59499), 434317⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-38), 372391, (some ⟨(-95514), (-765979), (-136849), 461317⟩)⟩ .empty) ⟨(-37), 378053, (some ⟨(-92300), (-751686), (-139706), 452160⟩)⟩ (.node .empty ⟨(-36), 383889, (some ⟨(-90621), (-750214), (-141938), 450847⟩)⟩ .empty)) ⟨(-35), 389638, (some ⟨(-88864), (-740781), (-143805), 444418⟩)⟩ (.node (.node .empty ⟨(-34), 395562, (some ⟨(-88149), (-734730), (-144964), 439718⟩)⟩ .empty) ⟨(-33), 401532, (some ⟨(-87898), (-728341), (-145689), 434600⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-31), 413316, (some ⟨(-88691), (-697045), (-144938), 412098⟩)⟩ .empty) ⟨(-30), 419159, (some ⟨(-89856), (-669058), (-143157), 392977⟩)⟩ (.node .empty ⟨(-29), 424848, (some ⟨(-92049), (-640764), (-140421), 373390⟩)⟩ .empty)) ⟨(-28), 430527, (some ⟨(-95475), (-613398), (-136629), 353929⟩)⟩ (.node (.node .empty ⟨(-27), 435699, (some ⟨(-99888), (-586654), (-131958), 334491⟩)⟩ .empty) ⟨(-26), 440853, (some ⟨(-105221), (-550066), (-125843), 308988⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-32), 407490, (some ⟨(-88004), (-713737), (-145637), 424099⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-32), 407490, (some ⟨(-88004), (-713737), (-145637), 424099⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-39), 366683, (some ⟨(-98322), (-766539), (-133626), 461600⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-39), 366683, (some ⟨(-98322), (-766539), (-133626), 461600⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-81), 221572, (some ⟨(-245533), (-486508), 19887, 262691⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-81), 221572, (some ⟨(-245533), (-486508), 19887, 262691⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-177), 152259, (some ⟨(-265736), (-9363), 40190, 1⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-177), 152259, (some ⟨(-265736), (-9363), 40190, 1⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-24), 451919, (some ⟨(-119672), (-473518), (-109895), 254866⟩)⟩ .empty) ⟨(-23), 456970, (some ⟨(-115500), (-436574), (-111288), 236515⟩)⟩ (.node .empty ⟨(-22), 462117, (some ⟨(-125150), (-395213), (-100765), 207289⟩)⟩ .empty)) ⟨(-21), 466636, (some ⟨(-134895), (-382872), (-91827), 193546⟩)⟩ (.node (.node .empty ⟨(-20), 470952, (some ⟨(-145118), (-370371), (-82285), 179247⟩)⟩ .empty) ⟨(-19), 475054, (some ⟨(-155747), (-357787), (-72192), 164467⟩)⟩ (.node .empty ⟨(-18), 478932, (some ⟨(-166711), (-345191), (-61600), 149277⟩)⟩ .empty)))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-16), 485384, (some ⟨(-189721), (-284624), (-36565), 99805⟩)⟩ .empty) ⟨(-15), 488063, (some ⟨(-203099), (-233349), (-20832), 63817⟩)⟩ (.node .empty ⟨(-14), 490984, (some ⟨(-204196), (-218770), (-17780), 54545⟩)⟩ .empty)) ⟨(-13), 493627, (some ⟨(-214935), (-207866), (-6732), 40114⟩)⟩ (.node (.node .empty ⟨(-12), 496128, (some ⟨(-214894), (-206476), (-5249), 37698⟩)⟩ .empty) ⟨(-11), 498617, (some ⟨(-212522), (-207106), (-5837), 37871⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-17), 482574, (some ⟨(-177744), (-332813), (-50736), 133961⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-17), 482574, (some ⟨(-177744), (-332813), (-50736), 133961⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-9), 503491, (some ⟨(-208486), (-199331), (-5791), 33561⟩)⟩ .empty) ⟨(-8), 505956, (some ⟨(-206171), (-199906), (-6338), 33722⟩)⟩ (.node .empty ⟨(-7), 508519, (some ⟨(-207950), (-156787), (-486), 11513⟩)⟩ .empty)) ⟨(-6), 510800, (some ⟨(-206424), (-149863), 0, 8120⟩)⟩ (.node (.node .empty ⟨(-5), 513012, (some ⟨(-204644), (-146431), 0, 6487⟩)⟩ .empty) ⟨(-4), 515187, (some ⟨(-202915), (-143269), 0, 4982⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-2), 519434, (some ⟨(-199592), (-137640), 0, 2301⟩)⟩ .empty) ⟨(-1), 521527, (some ⟨(-198356), (-133036), 423, 0⟩)⟩ (.node .empty ⟨0, 523500, (some ⟨(-198041), (-136954), 1543, 0⟩)⟩ .empty)) ⟨1, 525260, (some ⟨(-200194), (-147923), 5313, 0⟩)⟩ (.node (.node .empty ⟨2, 527142, (some ⟨(-197966), (-147936), 4903, 0⟩)⟩ .empty) ⟨3, 529010, (some ⟨(-195742), (-147931), 4494, 0⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-3), 517327, (some ⟨(-201233), (-140348), 0, 3592⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-3), 517327, (some ⟨(-201233), (-140348), 0, 3592⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-10), 501095, (some ⟨(-210149), (-207731), (-6421), 38046⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-10), 501095, (some ⟨(-210149), (-207731), (-6421), 38046⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨5, 532701, (some ⟨(-191308), (-147867), 3678, 0⟩)⟩ .empty) ⟨6, 534523, (some ⟨(-189099), (-147809), 3272, 0⟩)⟩ (.node .empty ⟨7, 536333, (some ⟨(-186897), (-147735), 2866, 0⟩)⟩ .empty)) ⟨8, 538127, (some ⟨(-184701), (-147643), 2462, 0⟩)⟩ (.node (.node .empty ⟨9, 539906, (some ⟨(-182513), (-147536), 2059, 0⟩)⟩ .empty) ⟨10, 541671, (some ⟨(-180333), (-147411), 1657, 0⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨12, 545158, (some ⟨(-176000), (-147115), 858, 0⟩)⟩ .empty) ⟨13, 546895, (some ⟨(-174222), (-146595), 761, 0⟩)⟩ (.node .empty ⟨14, 548689, (some ⟨(-175516), (-143272), 3048, 0⟩)⟩ .empty)) ⟨15, 550325, (some ⟨(-173217), (-143389), 2474, 0⟩)⟩ (.node (.node .empty ⟨16, 551954, (some ⟨(-170915), (-143480), 1898, 0⟩)⟩ .empty) ⟨17, 553566, (some ⟨(-168702), (-143465), 1394, 0⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨11, 543422, (some ⟨(-178162), (-147271), 1257, 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨11, 543422, (some ⟨(-178162), (-147271), 1257, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨19, 556021, (some ⟨(-172073), (-136810), 6127, 0⟩)⟩ .empty) ⟨20, 557211, (some ⟨(-172414), (-134795), 7359, 0⟩)⟩ (.node .empty ⟨21, 558398, (some ⟨(-192179), (-145576), 23592, 17560⟩)⟩ .empty)) ⟨23, 560277, (some ⟨(-210853), (-168382), 39834, 41627⟩)⟩ (.node (.node .empty ⟨25, 561614, (some ⟨(-212984), (-178118), 42631, 49159⟩)⟩ .empty) ⟨28, 563271, (some ⟨(-219971), (-194955), 49313, 63551⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨42, 567832, (some ⟨(-224137), (-238133), 55349, 94593⟩)⟩ .empty) ⟨48, 569280, (some ⟨(-222831), (-251264), 55030, 103069⟩)⟩ (.node .empty ⟨55, 571030, (some ⟨(-217408), (-266823), 51503, 112193⟩)⟩ .empty)) ⟨62, 573073, (some ⟨(-214367), (-284816), 49756, 123432⟩)⟩ (.node (.node .empty ⟨68, 575002, (some ⟨(-211328), (-301103), 47927, 133485⟩)⟩ .empty) ⟨74, 577152, (some ⟨(-205681), (-315207), 44151, 140976⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨34, 565437, (some ⟨(-224319), (-216916), 54228, 80216⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨34, 565437, (some ⟨(-224319), (-216916), 54228, 80216⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨18, 554644, (some ⟨(-172675), (-138016), 5543, 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨18, 554644, (some ⟨(-172675), (-138016), 5543, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨4, 530863, (some ⟨(-193523), (-147908), 4085, 0⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨4, 530863, (some ⟨(-193523), (-147908), 4085, 0⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨84, 581545, (some ⟨(-196116), (-348226), 37833, 159998⟩)⟩ .empty) ⟨88, 583650, (some ⟨(-192457), (-366336), 35457, 170987⟩)⟩ (.node .empty ⟨92, 586012, (some ⟨(-186081), (-382092), 31104, 179483⟩)⟩ .empty)) ⟨96, 588629, (some ⟨(-181156), (-404532), 27816, 193084⟩)⟩ (.node (.node .empty ⟨99, 590821, (some ⟨(-175443), (-416990), 24041, 199273⟩)⟩ .empty) ⟨102, 593184, (some ⟨(-171510), (-436086), 21554, 210514⟩)⟩ (.node .empty ⟨105, 595729, (some ⟨(-165120), (-450216), 17392, 217624⟩)⟩ .empty)))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨111, 600609, (some ⟨(-150325), (-482228), 7630, 234628⟩)⟩ .empty) ⟨114, 603689, (some ⟨(-141764), (-499858), 1898, 244446⟩)⟩ (.node .empty ⟨117, 607107, (some ⟨(-137562), (-521541), 0, 255404⟩)⟩ .empty)) ⟨120, 610906, (some ⟨(-135263), (-542300), 0, 264256⟩)⟩ (.node (.node .empty ⟨122, 613748, (some ⟨(-133726), (-557364), 0, 270794⟩)⟩ .empty) ⟨124, 616779, (some ⟨(-132354), (-576921), 0, 280561⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨108, 598267, (some ⟨(-157542), (-466546), 12244, 226616⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨108, 598267, (some ⟨(-157542), (-466546), 12244, 226616⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨128, 623174, (some ⟨(-119658), (-595185), (-7150), 287054⟩)⟩ .empty) ⟨130, 626416, (some ⟨(-112775), (-606894), (-11119), 292354⟩)⟩ (.node .empty ⟨132, 630436, (some ⟨(-105772), (-619235), (-15111), 298059⟩)⟩ .empty)) ⟨134, 634205, (some ⟨(-96855), (-620481), (-20099), 296426⟩)⟩ (.node (.node .empty ⟨136, 637999, (some ⟨(-87497), (-618330), (-25164), 292735⟩)⟩ .empty) ⟨137, 639960, (some ⟨(-81471), (-619058), (-28843), 292907⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨139, 644067, (some ⟨(-72576), (-619756), (-33472), 291315⟩)⟩ .empty) ⟨140, 646187, (some ⟨(-68238), (-620998), (-35697), 291134⟩)⟩ (.node .empty ⟨141, 648552, (some ⟨(-63177), (-614992), (-38136), 286425⟩)⟩ .empty)) ⟨142, 650787, (some ⟨(-58672), (-614010), (-40338), 284927⟩)⟩ (.node (.node .empty ⟨143, 653024, (some ⟨(-54195), (-613055), (-42491), 283487⟩)⟩ .empty) ⟨144, 655282, (some ⟨(-49743), (-612113), (-44601), 282090⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨138, 641974, (some ⟨(-76911), (-618499), (-31222), 291513⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨138, 641974, (some ⟨(-76911), (-618499), (-31222), 291513⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨126, 619771, (some ⟨(-128109), (-592484), (-2134), 287946⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨126, 619771, (some ⟨(-128109), (-592484), (-2134), 287946⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨146, 659892, (some ⟨(-40780), (-608450), (-48716), 278309⟩)⟩ .empty) ⟨147, 662248, (some ⟨(-35944), (-600526), (-50712), 272779⟩)⟩ (.node .empty ⟨148, 664532, (some ⟨(-29738), (-593987), (-53897), 269050⟩)⟩ .empty)) ⟨149, 666747, (some ⟨(-25146), (-586164), (-55657), 263737⟩)⟩ (.node (.node .empty ⟨150, 668975, (some ⟨(-20303), (-569818), (-57140), 253428⟩)⟩ .empty) ⟨151, 671193, (some ⟨(-15733), (-554490), (-58432), 243868⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨154, 677946, (some ⟨(-3625), (-533452), (-62341), 230333⟩)⟩ .empty) ⟨155, 680212, (some ⟨383, (-512070), (-62773), 217669⟩)⟩ (.node .empty ⟨156, 682899, (some ⟨4064, (-491173), (-62963), 205455⟩)⟩ .empty)) ⟨157, 684965, (some ⟨7472, (-477002), (-63342), 197190⟩)⟩ (.node (.node .empty ⟨158, 687103, (some ⟨10818, (-471889), (-64216), 194096⟩)⟩ .empty) ⟨159, 689039, (some ⟨13655, (-440226), (-63052), 176231⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨152, 673441, (some ⟨(-11550), (-545160), (-59734), 237947⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨152, 673441, (some ⟨(-11550), (-545160), (-59734), 237947⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨161, 692922, (some ⟨18932, (-409576), (-62510), 159099⟩)⟩ .empty) ⟨162, 694773, (some ⟨20763, (-380291), (-60693), 143081⟩)⟩ (.node .empty ⟨163, 696447, (some ⟨21752, (-344365), (-57790), 123735⟩)⟩ .empty)) ⟨165, 699851, (some ⟨24443, (-306919), (-54893), 103930⟩)⟩ (.node (.node .empty ⟨167, 702894, (some ⟨25671, (-265858), (-50766), 82658⟩)⟩ .empty) ⟨168, 704084, (some ⟨23234, (-217258), (-44290), 57919⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨171, 707008, (some ⟨16983, (-113896), (-29127), 6786⟩)⟩ .empty) ⟨173, 708593, (some ⟨18945, (-114415), (-29560), 7265⟩)⟩ (.node .empty ⟨175, 710181, (some ⟨21254, (-115093), (-30296), 8066⟩)⟩ .empty)) ⟨177, 711594, (some ⟨18992, (-97550), (-25835), 728⟩)⟩ (.node (.node .empty ⟨180, 713521, (some ⟨21242, (-93127), (-25891), 0⟩)⟩ .empty) ⟨184, 716429, (some ⟨14335, (-55752), (-16476), (-15500)⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨169, 705355, (some ⟨25453, (-217053), (-45151), 58333⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨169, 705355, (some ⟨25453, (-217053), (-45151), 58333⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨160, 690957, (some ⟨16014, (-410497), (-61629), 159696⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨160, 690957, (some ⟨16014, (-410497), (-61629), 159696⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨145, 657558, (some ⟨(-45316), (-611180), (-46670), 280734⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨145, 657558, (some ⟨(-45316), (-611180), (-46670), 280734⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨79, 579142, (some ⟨(-202099), (-332905), 41850, 151854⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨79, 579142, (some ⟨(-202099), (-332905), 41850, 151854⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-25), 446176, (some ⟨(-111806), (-515164), (-118669), 284052⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-25), 446176, (some ⟨(-111806), (-515164), (-118669), 284052⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 10 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-507), (-121342), (some ⟨(-1), (-36611), 0, (-16563)⟩)⟩ .empty) ⟨(-413), (-116415), (some ⟨(-56), (-56042), (-3590), 0⟩)⟩ .empty) ⟨(-371), (-105156), (some ⟨1486, (-42909), (-14228), 0⟩)⟩ (.node .empty ⟨(-348), (-89102), (some ⟨(-243), (-38762), (-24103), 7526⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-316), (-55064), (some ⟨(-16800), 6375, (-42085), 1991⟩)⟩ .empty) ⟨(-304), (-39205), (some ⟨(-38503), 18635, (-40970), 0⟩)⟩ .empty) ⟨(-293), (-24508), (some ⟨(-84083), 41005, (-12196), (-28774)⟩)⟩ (.node .empty ⟨(-284), (-14392), (some ⟨(-106006), (-10061), (-373), 0⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-330), (-71558), (some ⟨(-5282), (-24730), (-34748), 10674⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-330), (-71558), (some ⟨(-5282), (-24730), (-34748), 10674⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-272), (-662), (some ⟨(-125172), (-19873), 7000, 0⟩)⟩ .empty) ⟨(-268), 3353, (some ⟨(-138831), (-32404), 18565, 0⟩)⟩ .empty) ⟨(-265), 5625, (some ⟨(-141881), (-32416), 19520, 0⟩)⟩ (.node .empty ⟨(-262), 7779, (some ⟨(-146003), (-34720), 21883, 0⟩)⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-256), 12522, (some ⟨(-150541), (-35265), 22520, 0⟩)⟩ .empty) ⟨(-253), 14905, (some ⟨(-151408), (-36702), 21679, 0⟩)⟩ .empty) ⟨(-249), 18177, (some ⟨(-153251), (-48462), 21990, 5150⟩)⟩ (.node .empty ⟨(-244), 21168, (some ⟨(-158059), (-126104), 30208, 44306⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-259), 10243, (some ⟨(-148965), (-34914), 22871, 0⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-259), 10243, (some ⟨(-148965), (-34914), 22871, 0⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-277), (-6492), (some ⟨(-113991), (-9332), 0, 0⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-277), (-6492), (some ⟨(-113991), (-9332), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-227), 28231, (some ⟨(-157328), (-183568), 29991, 76090⟩)⟩ .empty) ⟨(-214), 34108, (some ⟨(-154355), (-196734), 25233, 86671⟩)⟩ .empty) ⟨(-201), 41771, (some ⟨(-149476), (-210541), 18009, 98648⟩)⟩ (.node .empty ⟨(-189), 50252, (some ⟨(-143730), (-221430), 8882, 110460⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-169), 79753, (some ⟨(-129296), (-262154), (-14081), 149863⟩)⟩ .empty) ⟨(-161), 98132, (some ⟨(-111890), (-285371), (-35354), 169967⟩)⟩ .empty) ⟨(-154), 117134, (some ⟨(-94871), (-299343), (-57694), 186280⟩)⟩ (.node .empty ⟨(-148), 135505, (some ⟨(-84854), (-300763), (-74157), 192892⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-179), 61623, (some ⟨(-138808), (-236138), 0, 126078⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-179), 61623, (some ⟨(-138808), (-236138), 0, 126078⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-138), 166461, (some ⟨(-81847), (-278945), (-90861), 184581⟩)⟩ .empty) ⟨(-134), 181552, (some ⟨(-89126), (-260968), (-90183), 171821⟩)⟩ .empty) ⟨(-131), 192107, (some ⟨(-99604), (-233041), (-84452), 150511⟩)⟩ (.node .empty ⟨(-128), 202945, (some ⟨(-115834), (-210370), (-73722), 129147⟩)⟩ .empty)) ⟨(-126), 209868, (some ⟨(-130056), (-192732), (-63162), 111090⟩)⟩ (.node (.node .empty ⟨(-124), 216651, (some ⟨(-142293), (-177940), (-53979), 95614⟩)⟩ .empty) ⟨(-122), 222875, (some ⟨(-154314), (-157017), (-44222), 76497⟩)⟩ (.node .empty ⟨(-120), 228388, (some ⟨(-159673), (-126851), (-39065), 56535⟩)⟩ .empty)))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-143), 150632, (some ⟨(-80540), (-294788), (-84885), 192887⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-143), 150632, (some ⟨(-80540), (-294788), (-84885), 192887⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-237), 23956, (some ⟨(-159111), (-161760), 32011, 63270⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-237), 23956, (some ⟨(-159111), (-161760), 32011, 63270⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-116), 238271, (some ⟨(-186511), (-84882), (-15133), 16258⟩)⟩ .empty) ⟨(-115), 240707, (some ⟨(-188865), (-82459), (-13096), 13204⟩)⟩ .empty) ⟨(-114), 243146, (some ⟨(-189010), (-82065), (-13018), 12675⟩)⟩ (.node .empty ⟨(-113), 245934, (some ⟨(-189461), (-72228), (-12071), 7199⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-111), 251447, (some ⟨(-191240), (-60695), (-10008), 0⟩)⟩ .empty) ⟨(-110), 253814, (some ⟨(-190729), (-60224), (-10499), 0⟩)⟩ .empty) ⟨(-109), 256035, (some ⟨(-192390), (-63180), (-9277), 0⟩)⟩ (.node .empty ⟨(-108), 258412, (some ⟨(-191835), (-62730), (-9766), 0⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-112), 249116, (some ⟨(-190535), (-59386), (-10424), 0⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-112), 249116, (some ⟨(-190535), (-59386), (-10424), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-106), 262509, (some ⟨(-194469), (-68325), (-7573), 0⟩)⟩ .empty) ⟨(-105), 264898, (some ⟨(-193818), (-67926), (-8060), 0⟩)⟩ .empty) ⟨(-104), 267038, (some ⟨(-194155), (-69297), (-7689), 0⟩)⟩ (.node .empty ⟨(-103), 269436, (some ⟨(-193494), (-68891), (-8173), 0⟩)⟩ .empty)) ⟨(-102), 271546, (some ⟨(-193823), (-70397), (-7752), 0⟩)⟩ (.node (.node .empty ⟨(-101), 273730, (some ⟨(-193810), (-71315), (-7614), 0⟩)⟩ .empty) ⟨(-100), 276107, (some ⟨(-193123), (-70906), (-8091), 0⟩)⟩ (.node .empty ⟨(-99), 278298, (some ⟨(-193051), (-71790), (-7973), 0⟩)⟩ .empty)))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-107), 260303, (some ⟨(-194329), (-67399), (-7736), 0⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-107), 260303, (some ⟨(-194329), (-67399), (-7736), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-97), 282199, (some ⟨(-200739), (-64949), 0, 0⟩)⟩ .empty) ⟨(-96), 284270, (some ⟨(-200693), (-64326), 0, 0⟩)⟩ .empty) ⟨(-95), 286339, (some ⟨(-200608), (-64937), 0, 0⟩)⟩ (.node .empty ⟨(-94), 288394, (some ⟨(-200495), (-65601), 0, 0⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-92), 292459, (some ⟨(-200184), (-66973), 0, 0⟩)⟩ .empty) ⟨(-91), 294471, (some ⟨(-199988), (-67677), 0, 0⟩)⟩ .empty) ⟨(-90), 296478, (some ⟨(-199788), (-68407), 16, 0⟩)⟩ (.node .empty ⟨(-89), 298483, (some ⟨(-199545), (-69105), 0, 0⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-93), 290435, (some ⟨(-200354), (-66281), 0, 0⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-93), 290435, (some ⟨(-200354), (-66281), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-87), 302477, (some ⟨(-199152), (-70583), 111, 0⟩)⟩ .empty) ⟨(-86), 304440, (some ⟨(-198813), (-70917), 0, 0⟩)⟩ .empty) ⟨(-85), 306399, (some ⟨(-198562), (-71395), 0, 0⟩)⟩ (.node .empty ⟨(-84), 308362, (some ⟨(-198485), (-72252), 229, 0⟩)⟩ .empty)) ⟨(-83), 310292, (some ⟨(-198141), (-72595), 146, 0⟩)⟩ (.node (.node .empty ⟨(-82), 312213, (some ⟨(-197888), (-73078), 177, 0⟩)⟩ .empty) ⟨(-81), 314128, (some ⟨(-197755), (-73806), 369, 0⟩)⟩ (.node .empty ⟨(-80), 316077, (some ⟨(-199287), (-72769), 1965, 0⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-88), 300479, (some ⟨(-199313), (-69735), 0, 0⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-88), 300479, (some ⟨(-199313), (-69735), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-98), 280114, (some ⟨(-200812), (-63014), 0, 0⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-98), 280114, (some ⟨(-200812), (-63014), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-118), 233223, (some ⟨(-176737), (-94641), (-23556), 28154⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-118), 233223, (some ⟨(-176737), (-94641), (-23556), 28154⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-78), 319669, (some ⟨(-208444), (-69132), 10708, 0⟩)⟩ .empty) ⟨(-77), 321405, (some ⟨(-209424), (-69164), 11773, 0⟩)⟩ .empty) ⟨(-76), 323056, (some ⟨(-214402), (-65736), 16281, 0⟩)⟩ (.node .empty ⟨(-75), 324611, (some ⟨(-220549), (-61530), 21740, 0⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-73), 327565, (some ⟨(-223213), (-65085), 24654, 0⟩)⟩ .empty) ⟨(-72), 329012, (some ⟨(-223533), (-65580), 25001, 0⟩)⟩ .empty) ⟨(-71), 330153, (some ⟨(-227101), (-67641), 28734, 0⟩)⟩ (.node .empty ⟨(-69), 332944, (some ⟨(-228529), (-68398), 30242, 0⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-74), 326129, (some ⟨(-221798), (-63192), 23086, 0⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-74), 326129, (some ⟨(-221798), (-63192), 23086, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-65), 338479, (some ⟨(-226836), (-71269), 29113, 0⟩)⟩ .empty) ⟨(-62), 342651, (some ⟨(-227649), (-70314), 29660, 0⟩)⟩ .empty) ⟨(-58), 347579, (some ⟨(-242538), (-149907), 47062, 46727⟩)⟩ (.node .empty ⟨(-49), 353288, (some ⟨(-252238), (-215944), 58755, 86446⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-24), 365316, (some ⟨(-244528), (-263180), 52742, 115266⟩)⟩ .empty) ⟨(-14), 371211, (some ⟨(-236262), (-281954), 45823, 126653⟩)⟩ .empty) ⟨(-6), 376634, (some ⟨(-230362), (-299261), 40590, 138374⟩)⟩ (.node .empty ⟨1, 383624, (some ⟨(-212981), (-326906), 26253, 153935⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-36), 359386, (some ⟨(-249473), (-237447), 56751, 99022⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-36), 359386, (some ⟨(-249473), (-237447), 56751, 99022⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-67), 335722, (some ⟨(-227703), (-69862), 29674, 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-67), 335722, (some ⟨(-227703), (-69862), 29674, 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨13, 399725, (some ⟨(-189146), (-391975), 6649, 192438⟩)⟩ .empty) ⟨18, 407345, (some ⟨(-181681), (-436328), 0, 220214⟩)⟩ .empty) ⟨22, 415915, (some ⟨(-176344), (-473332), (-4961), 242463⟩)⟩ (.node .empty ⟨26, 425119, (some ⟨(-162425), (-488447), (-16123), 250499⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨32, 440309, (some ⟨(-143398), (-505152), (-30729), 257781⟩)⟩ .empty) ⟨35, 448633, (some ⟨(-133578), (-508575), (-37884), 258301⟩)⟩ .empty) ⟨37, 454398, (some ⟨(-127287), (-510537), (-42359), 258463⟩)⟩ (.node .empty ⟨39, 460493, (some ⟨(-120343), (-503206), (-46856), 252766⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨29, 432396, (some ⟨(-153642), (-501144), (-23067), 256969⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨29, 432396, (some ⟨(-153642), (-501144), (-23067), 256969⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrr : Staircase := (.node (.node (.node (.node .empty ⟨43, 472800, (some ⟨(-107845), (-489424), (-54544), 242260⟩)⟩ .empty) ⟨45, 478993, (some ⟨(-102480), (-482665), (-57576), 237054⟩)⟩ .empty) ⟨47, 485158, (some ⟨(-97714), (-473393), (-59908), 230158⟩)⟩ (.node .empty ⟨49, 491607, (some ⟨(-92334), (-441833), (-61446), 210263⟩)⟩ .empty)) ⟨51, 498084, (some ⟨(-88796), (-434222), (-62754), 204479⟩)⟩ (.node (.node .empty ⟨53, 504059, (some ⟨(-86344), (-399489), (-61523), 182355⟩)⟩ .empty) ⟨56, 513134, (some ⟨(-84113), (-360502), (-59101), 157268⟩)⟩ (.node .empty ⟨59, 522206, (some ⟨(-79320), (-325169), (-58901), 137128⟩)⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨41, 466626, (some ⟨(-113887), (-496834), (-50928), 247810⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨41, 466626, (some ⟨(-113887), (-496834), (-50928), 247810⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨8, 392306, (some ⟨(-199699), (-364293), 15251, 176171⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨8, 392306, (some ⟨(-199699), (-364293), 15251, 176171⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨65, 536041, (some ⟨(-88782), (-217893), (-39850), 69400⟩)⟩ .empty) ⟨68, 541577, (some ⟨(-99157), (-161092), (-25179), 32766⟩)⟩ .empty) ⟨71, 546263, (some ⟨(-102129), (-123710), (-17939), 11370⟩)⟩ (.node .empty ⟨73, 549908, (some ⟨(-101305), (-121693), (-17094), 9472⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨77, 556950, (some ⟨(-100479), (-105860), (-13823), 0⟩)⟩ .empty) ⟨79, 560015, (some ⟨(-98150), (-105461), (-14352), 0⟩)⟩ .empty) ⟨81, 563020, (some ⟨(-95818), (-105004), (-14890), 0⟩)⟩ (.node .empty ⟨83, 565966, (some ⟨(-93535), (-104588), (-15395), 0⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨75, 553708, (some ⟨(-101106), (-116766), (-15466), 5820⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨75, 553708, (some ⟨(-101106), (-116766), (-15466), 5820⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlr : Staircase := (.node (.node (.node (.node .empty ⟨87, 571457, (some ⟨(-89926), (-106068), (-15491), 0⟩)⟩ .empty) ⟨89, 573922, (some ⟨(-95307), (-85533), (-8172), (-13868)⟩)⟩ .empty) ⟨91, 576361, (some ⟨(-94746), (-78180), (-6873), (-17696)⟩)⟩ (.node .empty ⟨93, 578693, (some ⟨(-93450), (-74577), (-6372), (-19528)⟩)⟩ .empty)) ⟨95, 580511, (some ⟨(-97918), (-110289), 0, 0⟩)⟩ (.node (.node .empty ⟨97, 582465, (some ⟨(-95942), (-109166), 0, 0⟩)⟩ .empty) ⟨99, 584353, (some ⟨(-94056), (-107967), 0, 0⟩)⟩ (.node .empty ⟨101, 586157, (some ⟨(-92251), (-106914), 0, 0⟩)⟩ .empty)))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨85, 568856, (some ⟨(-91222), (-104047), (-15935), 0⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨85, 568856, (some ⟨(-91222), (-104047), (-15935), 0⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨107, 591327, (some ⟨(-87010), (-104291), 0, 0⟩)⟩ .empty) ⟨110, 593943, (some ⟨(-84479), (-103062), 0, 0⟩)⟩ .empty) ⟨113, 596492, (some ⟨(-82054), (-101535), 0, 0⟩)⟩ (.node .empty ⟨117, 599600, (some ⟨(-78955), (-99901), 0, 0⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨131, 606975, (some ⟨(-88411), (-87831), 14482, 1340⟩)⟩ .empty) ⟨150, 611663, (some ⟨(-93847), (-113592), 21266, 22893⟩)⟩ .empty) ⟨173, 616640, (some ⟨(-82848), (-137238), 14653, 36434⟩)⟩ (.node .empty ⟨192, 623420, (some ⟨(-67959), (-172489), 5450, 55744⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨122, 602663, (some ⟨(-78783), (-95422), 2993, 0⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨122, 602663, (some ⟨(-78783), (-95422), 2993, 0⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrr : Staircase := (.node (.node (.node (.node .empty ⟨216, 637809, (some ⟨(-44180), (-218449), (-6503), 75469⟩)⟩ .empty) ⟨224, 644274, (some ⟨(-30108), (-216906), (-13669), 71995⟩)⟩ .empty) ⟨230, 649281, (some ⟨(-19531), (-211873), (-18503), 67700⟩)⟩ (.node .empty ⟨235, 653586, (some ⟨(-11325), (-195871), (-21232), 57354⟩)⟩ .empty)) ⟨240, 657611, (some ⟨(-4215), (-176366), (-22788), 45658⟩)⟩ (.node (.node .empty ⟨245, 661501, (some ⟨1306, (-148999), (-22627), 30278⟩)⟩ .empty) ⟨251, 665705, (some ⟨4089, (-97075), (-18289), 2858⟩)⟩ (.node .empty ⟨260, 670546, (some ⟨11571, (-88019), (-20213), 0⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨206, 630573, (some ⟨(-56874), (-204168), 0, 70886⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨206, 630573, (some ⟨(-56874), (-204168), 0, 70886⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨104, 588708, (some ⟨(-89604), (-105518), 0, 0⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨104, 588708, (some ⟨(-89604), (-105518), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨62, 529702, (some ⟨(-81693), (-284663), (-52275), 110693⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨62, 529702, (some ⟨(-81693), (-284663), (-52275), 110693⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-79), 317892, (some ⟨(-207732), (-67368), 9708, 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-79), 317892, (some ⟨(-207732), (-67368), 9708, 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 10 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-300), (-55991), (some ⟨(-82999), (-118422), 6512, 41510⟩)⟩ .empty) ⟨(-254), (-6619), (some ⟨(-65165), (-132515), (-32703), 74177⟩)⟩ .empty) ⟨(-226), 50326, (some ⟨(-97953), (-66084), (-33301), 28875⟩)⟩ (.node (.node .empty ⟨(-206), 87462, (some ⟨(-128513), (-39649), (-16815), 0⟩)⟩ .empty) ⟨(-191), 103369, (some ⟨(-152360), (-38946), 0, 0⟩)⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-168), 133974, (some ⟨(-173751), (-48102), 12388, 0⟩)⟩ .empty) ⟨(-157), 147792, (some ⟨(-189766), (-54031), 25331, 0⟩)⟩ .empty) ⟨(-144), 162491, (some ⟨(-190719), (-61194), 23585, 1828⟩)⟩ (.node (.node .empty ⟨(-123), 179175, (some ⟨(-203584), (-212971), 39669, 91160⟩)⟩ .empty) ⟨(-100), 195238, (some ⟨(-190491), (-240000), 25142, 112061⟩)⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-179), 121168, (some ⟨(-157549), (-41636), 0, 0⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-179), 121168, (some ⟨(-157549), (-41636), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-68), 254556, (some ⟨(-136782), (-303444), (-31083), 157698⟩)⟩ .empty) ⟨(-58), 280588, (some ⟨(-122716), (-291157), (-45295), 148376⟩)⟩ .empty) ⟨(-50), 298935, (some ⟨(-119958), (-246341), (-47095), 117127⟩)⟩ (.node (.node .empty ⟨(-44), 314655, (some ⟨(-124942), (-197046), (-40927), 82862⟩)⟩ .empty) ⟨(-39), 325327, (some ⟨(-131779), (-143577), (-32109), 47946⟩)⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-31), 339404, (some ⟨(-148555), (-90838), (-13359), 7086⟩)⟩ .empty) ⟨(-27), 346560, (some ⟨(-149986), (-83049), (-10575), 638⟩)⟩ .empty) ⟨(-24), 352302, (some ⟨(-148661), (-82627), (-10755), 0⟩)⟩ (.node .empty ⟨(-21), 358032, (some ⟨(-146640), (-82469), (-11524), 0⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-35), 332082, (some ⟨(-144362), (-104475), (-18706), 18342⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-35), 332082, (some ⟨(-144362), (-104475), (-18706), 18342⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-82), 220773, (some ⟨(-164208), (-269652), (-2381), 135354⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-82), 220773, (some ⟨(-164208), (-269652), (-2381), 135354⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-15), 369396, (some ⟨(-142557), (-81873), (-13076), 0⟩)⟩ .empty) ⟨(-13), 373182, (some ⟨(-141375), (-82034), (-13415), 0⟩)⟩ .empty) ⟨(-11), 376821, (some ⟨(-140849), (-79186), (-13106), (-1468)⟩)⟩ (.node (.node .empty ⟨(-9), 380659, (some ⟨(-142179), (-76253), (-10880), (-5051)⟩)⟩ .empty) ⟨(-7), 384250, (some ⟨(-143761), (-72587), (-8266), (-9048)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-3), 390748, (some ⟨(-146715), (-50455), (-3160), (-22000)⟩)⟩ .empty) ⟨(-1), 392884, (some ⟨(-148794), (-87704), 0, 0⟩)⟩ .empty) ⟨2, 397629, (some ⟨(-147147), (-88188), 0, 0⟩)⟩ (.node .empty ⟨5, 402231, (some ⟨(-145507), (-87977), 0, 0⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-5), 387724, (some ⟨(-143215), (-71868), (-7750), (-10091)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-5), 387724, (some ⟨(-143215), (-71868), (-7750), (-10091)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨11, 410986, (some ⟨(-142091), (-88806), 0, 0⟩)⟩ .empty) ⟨15, 417059, (some ⟨(-139796), (-89104), 0, 0⟩)⟩ .empty) ⟨19, 422841, (some ⟨(-137473), (-89447), 0, 0⟩)⟩ (.node (.node .empty ⟨24, 429658, (some ⟨(-140095), (-85995), 4761, 0⟩)⟩ .empty) ⟨32, 438892, (some ⟨(-150406), (-84847), 17866, 0⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨75, 468564, (some ⟨(-154140), (-158129), 30556, 50497⟩)⟩ .empty) ⟨106, 491894, (some ⟨(-113480), (-257159), 0, 108177⟩)⟩ .empty) ⟨139, 541548, (some ⟨(-57992), (-204498), (-27330), 65026⟩)⟩ (.node .empty ⟨168, 576482, (some ⟨(-41975), (-89093), (-19376), 0⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨46, 451907, (some ⟨(-143442), (-88215), 17448, 0⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨46, 451907, (some ⟨(-143442), (-88215), 17448, 0⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨8, 406719, (some ⟨(-143779), (-88676), 0, 0⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨8, 406719, (some ⟨(-143779), (-88676), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-18), 363752, (some ⟨(-144842), (-82687), (-12093), 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-18), 363752, (some ⟨(-144842), (-82687), (-12093), 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box002
