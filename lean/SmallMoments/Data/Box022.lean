module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box022
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨7500,10000,12000,13000⟩
def d : ℤ := 96
def c : ℤ := 40970
def checker1 := pointPass box start 0 10 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-512), (-49160), (some ⟨4910, (-13093), (-5374), (-30332)⟩)⟩ .empty) ⟨(-368), (-49159), (some ⟨5651, (-15069), (-6185), (-28726)⟩)⟩ (.node .empty ⟨(-304), (-49155), (some ⟨10732, (-28619), (-11747), (-17716)⟩)⟩ .empty)) ⟨(-275), (-49152), (some ⟨15151, (-40403), (-16584), (-8142)⟩)⟩ (.node (.node .empty ⟨(-259), (-49150), (some ⟨18681, (-49817), (-20448), (-493)⟩)⟩ .empty) ⟨(-254), (-49081), (some ⟨19578, (-47982), (-22310), 0⟩)⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-247), (-48693), (some ⟨20916, (-48384), (-24813), 2248⟩)⟩ .empty) ⟨(-244), (-48495), (some ⟨21825, (-50487), (-25891), 4127⟩)⟩ .empty) ⟨(-241), (-48288), (some ⟨22788, (-52715), (-27034), 6117⟩)⟩ (.node (.node .empty ⟨(-239), (-48141), (some ⟨23462, (-54275), (-27834), 7510⟩)⟩ .empty) ⟨(-237), (-47986), (some ⟨24164, (-55897), (-28666), 8959⟩)⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-250), (-48885), (some ⟨20057, (-46397), (-23794), 474⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-250), (-48885), (some ⟨20057, (-46397), (-23794), 474⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-232), (-47571), (some ⟨26045, (-60250), (-30898), 12847⟩)⟩ .empty) ⟨(-229), (-47302), (some ⟨26967, (-62006), (-32334), 14927⟩)⟩ (.node .empty ⟨(-226), (-47028), (some ⟨28253, (-64964), (-33877), 17594⟩)⟩ .empty)) ⟨(-223), (-46715), (some ⟨29624, (-68116), (-35520), 20435⟩)⟩ (.node (.node .empty ⟨(-220), (-46395), (some ⟨31086, (-71478), (-37273), 23466⟩)⟩ .empty) ⟨(-217), (-46050), (some ⟨32272, (-73764), (-39108), 26141⟩)⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-209), (-45021), (some ⟨37070, (-84232), (-44814), 35697⟩)⟩ .empty) ⟨(-204), (-44267), (some ⟨40460, (-91935), (-48912), 42708⟩)⟩ .empty) ⟨(-199), (-43417), (some ⟨44283, (-100622), (-53534), 50615⟩)⟩ (.node (.node .empty ⟨(-195), (-42659), (some ⟨47091, (-106370), (-57552), 56767⟩)⟩ .empty) ⟨(-190), (-41594), (some ⟨51812, (-117035), (-63322), 66565⟩)⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-213), (-45560), (some ⟨34630, (-78686), (-41863), 30649⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-213), (-45560), (some ⟨34630, (-78686), (-41863), 30649⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-235), (-47830), (some ⟨24894, (-57585), (-29532), 10468⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-235), (-47830), (some ⟨24894, (-57585), (-29532), 10468⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-179), (-38697), (some ⟨63834, (-143348), (-78865), 91994⟩)⟩ .empty) ⟨(-174), (-37060), (some ⟨70019, (-156322), (-87477), 105443⟩)⟩ (.node .empty ⟨(-169), (-35161), (some ⟨77375, (-170759), (-97509), 120603⟩)⟩ .empty)) ⟨(-164), (-32959), (some ⟨86804, (-191568), (-109392), 140293⟩)⟩ (.node (.node .empty ⟨(-159), (-30373), (some ⟨96326, (-211364), (-122783), 161030⟩)⟩ .empty) ⟨(-154), (-27332), (some ⟨107390, (-234305), (-138446), 185203⟩)⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-144), (-19412), (some ⟨135437, (-292179), (-178710), 246912⟩)⟩ .empty) ⟨(-139), (-14220), (some ⟨153361, (-328992), (-204785), 286617⟩)⟩ .empty) ⟨(-135), (-9282), (some ⟨169567, (-361744), (-229125), 323045⟩)⟩ (.node (.node .empty ⟨(-132), (-5017), (some ⟨182387, (-386937), (-249468), 352636⟩)⟩ .empty) ⟨(-130), (-1869), (some ⟨190478, (-401887), (-263712), 372296⟩)⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-149), (-23722), (some ⟨122345, (-266935), (-157726), 216700⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-149), (-23722), (some ⟨122345, (-266935), (-157726), 216700⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-126), 5287, (some ⟨212521, (-445939), (-297922), 422729⟩)⟩ .empty) ⟨(-124), 9354, (some ⟨222581, (-464518), (-315921), 447458⟩)⟩ .empty) ⟨(-122), 13805, (some ⟨238403, (-497537), (-338377), 482177⟩)⟩ (.node (.node .empty ⟨(-120), 18677, (some ⟨244728, (-505246), (-356314), 502591⟩)⟩ .empty) ⟨(-118), 24010, (some ⟨263709, (-541527), (-383080), 542043⟩)⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-114), 36317, (some ⟨291963, (-593203), (-435340), 612934⟩)⟩ .empty) ⟨(-112), 43407, (some ⟨300340, (-603832), (-459969), 641023⟩)⟩ .empty) ⟨(-110), 51235, (some ⟨316683, (-633366), (-491710), 683383⟩)⟩ (.node (.node .empty ⟨(-108), 59873, (some ⟨334476, (-665495), (-526487), 729711⟩)⟩ .empty) ⟨(-106), 69411, (some ⟨345528, (-676954), (-558180), 764160⟩)⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-116), 29875, (some ⟨270962, (-550534), (-404027), 565899⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-116), 29875, (some ⟨270962, (-550534), (-404027), 565899⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-128), 1551, (some ⟨203157, (-428640), (-281267), 399806⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-128), 1551, (some ⟨203157, (-428640), (-281267), 399806⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-185), (-40387), (some ⟨56440, (-126743), (-69730), 76593⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-185), (-40387), (some ⟨56440, (-126743), (-69730), 76593⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-102), 91644, (some ⟨366654, (-703975), (-628000), 842781⟩)⟩ .empty) ⟨(-100), 104576, (some ⟨377733, (-718067), (-666977), 886338⟩)⟩ (.node .empty ⟨(-98), 118888, (some ⟨377920, (-707899), (-699709), 914586⟩)⟩ .empty)) ⟨(-96), 134702, (some ⟨377718, (-697325), (-734571), 944842⟩)⟩ (.node (.node .empty ⟨(-94), 152169, (some ⟨376655, (-685467), (-771357), 976584⟩)⟩ .empty) ⟨(-92), 171397, (some ⟨363236, (-648747), (-799763), 990827⟩)⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-90), 192489, (some ⟨349562, (-610145), (-829863), 1005409⟩)⟩ .empty) ⟨(-89), 203750, (some ⟨330654, (-569384), (-834471), 994916⟩)⟩ .empty) ⟨(-88), 215510, (some ⟨322824, (-550960), (-850250), 1003768⟩)⟩ (.node (.node .empty ⟨(-87), 227745, (some ⟨293047, (-491404), (-844610), 976371⟩)⟩ .empty) ⟨(-86), 240465, (some ⟨274874, (-453006), (-850323), 967503⟩)⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-91), 181704, (some ⟨356152, (-630233), (-814507), 998476⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-91), 181704, (some ⟨356152, (-630233), (-814507), 998476⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-84), 267283, (some ⟨219778, (-350182), (-843287), 923533⟩)⟩ .empty) ⟨(-83), 281339, (some ⟨185839, (-290090), (-832419), 891327⟩)⟩ (.node .empty ⟨(-82), 295793, (some ⟨154408, (-235289), (-823599), 862919⟩)⟩ .empty)) ⟨(-81), 310601, (some ⟨112597, (-166942), (-802311), 817878⟩)⟩ (.node (.node .empty ⟨(-80), 325726, (some ⟨76753, (-110385), (-786806), 782806⟩)⟩ .empty) ⟨(-79), 341142, (some ⟨39233, (-54585), (-768242), 745374⟩)⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-77), 373088, (some ⟨0, 0, (-775178), 734208⟩)⟩ .empty) ⟨(-76), 390140, (some ⟨0, 0, (-806182), 765212⟩)⟩ .empty) ⟨(-75), 408113, (some ⟨0, 0, (-838861), 797891⟩)⟩ (.node (.node .empty ⟨(-74), 427071, (some ⟨0, 0, (-873330), 832360⟩)⟩ .empty) ⟨(-73), 447083, (some ⟨0, 0, (-909714), 868744⟩)⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-78), 356868, (some ⟨8792, (-11682), (-757427), 720259⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-78), 356868, (some ⟨8792, (-11682), (-757427), 720259⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-85), 253649, (some ⟨246739, (-399775), (-846259), 944264⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-85), 253649, (some ⟨246739, (-399775), (-846259), 944264⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-71), 464981, (some ⟨(-473766), 174929, (-40970), 0⟩)⟩ .empty) ⟨(-70), 470835, (some ⟨(-477715), 174375, (-40970), 0⟩)⟩ (.node .empty ⟨(-69), 476708, (some ⟨(-481042), 172959, (-40970), 0⟩)⟩ .empty)) ⟨(-68), 482599, (some ⟨(-484280), 171553, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-67), 488801, none⟩ .empty) ⟨(-66), 494073, none⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-64), 502897, (some ⟨(-485485), 69646, 0, 0⟩)⟩ .empty) ⟨(-63), 507451, (some ⟨(-485552), 66171, 0, 0⟩)⟩ .empty) ⟨(-62), 511981, (some ⟨(-484393), 61509, 0, 0⟩)⟩ (.node (.node .empty ⟨(-54), 515720, (some ⟨(-316693), (-489583), 0, 210180⟩)⟩ .empty) ⟨(-50), 515801, (some ⟨(-317343), (-494396), 0, 213300⟩)⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-65), 499367, none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-65), 499367, none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-45), 516002, (some ⟨(-316603), (-497391), 0, 214477⟩)⟩ .empty) ⟨(-43), 516125, (some ⟨(-316341), (-499205), 0, 215306⟩)⟩ .empty) ⟨(-41), 516273, (some ⟨(-316935), (-503862), 0, 218295⟩)⟩ (.node (.node .empty ⟨(-39), 516452, (some ⟨(-317597), (-509047), 0, 221628⟩)⟩ .empty) ⟨(-37), 516663, (some ⟨(-317133), (-511190), 0, 222484⟩)⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-33), 517210, (some ⟨(-316106), (-516154), 0, 224474⟩)⟩ .empty) ⟨(-31), 517550, (some ⟨(-316639), (-522343), 0, 228260⟩)⟩ .empty) ⟨(-29), 517939, (some ⟨(-317141), (-528845), 0, 232198⟩)⟩ (.node (.node .empty ⟨(-28), 518154, (some ⟨(-316830), (-530512), 0, 232875⟩)⟩ .empty) ⟨(-27), 518385, (some ⟨(-316514), (-532244), 0, 233580⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-35), 516916, (some ⟨(-316636), (-513556), 0, 223431⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-35), 516916, (some ⟨(-316636), (-513556), 0, 223431⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-47), 515906, (some ⟨(-316927), (-496057), 0, 213952⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-47), 515906, (some ⟨(-316927), (-496057), 0, 213952⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-72), 459149, (some ⟨(-470281), 176355, (-40970), 0⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-72), 459149, (some ⟨(-470281), 176355, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-104), 79963, (some ⟨355923, (-690275), (-591815), 802137⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-104), 79963, (some ⟨355923, (-690275), (-591815), 802137⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-25), 518895, (some ⟨(-315857), (-535925), 0, 235080⟩)⟩ .empty) ⟨(-24), 519175, (some ⟨(-316395), (-540678), 0, 238089⟩)⟩ (.node .empty ⟨(-23), 519471, (some ⟨(-316267), (-543416), 0, 239477⟩)⟩ .empty)) ⟨(-22), 519783, (some ⟨(-316192), (-546450), 0, 241069⟩)⟩ (.node (.node .empty ⟨(-21), 520114, (some ⟨(-314540), (-549394), (-1147), 242974⟩)⟩ .empty) ⟨(-20), 520450, (some ⟨(-312479), (-554407), (-3086), 246798⟩)⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-18), 521140, (some ⟨(-309011), (-563439), (-6195), 253336⟩)⟩ .empty) ⟨(-17), 521498, (some ⟨(-305216), (-565869), (-8850), 255386⟩)⟩ .empty) ⟨(-16), 521860, (some ⟨(-303770), (-569981), (-10039), 258151⟩)⟩ (.node (.node .empty ⟨(-15), 522229, (some ⟨(-301445), (-575486), (-12280), 262446⟩)⟩ .empty) ⟨(-14), 522608, (some ⟨(-299909), (-579824), (-13553), 265380⟩)⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-19), 520792, (some ⟨(-310374), (-559504), (-5079), 250705⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-19), 520792, (some ⟨(-310374), (-559504), (-5079), 250705⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-12), 523395, (some ⟨(-295809), (-590187), (-17325), 273057⟩)⟩ .empty) ⟨(-11), 523800, (some ⟨(-293222), (-596220), (-19866), 277845⟩)⟩ (.node .empty ⟨(-10), 524216, (some ⟨(-291479), (-601071), (-21334), 281166⟩)⟩ .empty)) ⟨(-9), 524644, (some ⟨(-288155), (-602858), (-23295), 282288⟩)⟩ (.node (.node .empty ⟨(-8), 525082, (some ⟨(-285344), (-609313), (-26088), 287471⟩)⟩ .empty) ⟨(-7), 525531, (some ⟨(-283429), (-614563), (-27708), 291087⟩)⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-5), 526464, (some ⟨(-276911), (-623534), (-32827), 298000⟩)⟩ .empty) ⟨(-4), 526950, (some ⟨(-274801), (-629240), (-34621), 301953⟩)⟩ .empty) ⟨(-3), 527451, (some ⟨(-272625), (-635126), (-36471), 306031⟩)⟩ (.node (.node .empty ⟨(-2), 527969, (some ⟨(-269295), (-642625), (-39838), 312157⟩)⟩ .empty) ⟨(-1), 528500, (some ⟨(-266955), (-648908), (-41843), 316537⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-6), 525993, (some ⟨(-278958), (-617999), (-31086), 294166⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-6), 525993, (some ⟨(-278958), (-617999), (-31086), 294166⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-13), 522997, (some ⟨(-297444), (-585604), (-15959), 269939⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-13), 522997, (some ⟨(-297444), (-585604), (-15959), 269939⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨1, 529610, (some ⟨(-259446), (-659864), (-47942), 325120⟩)⟩ .empty) ⟨2, 530190, (some ⟨(-256849), (-666742), (-50180), 329945⟩)⟩ (.node .empty ⟨3, 530786, (some ⟨(-252736), (-670035), (-52787), 332205⟩)⟩ .empty)) ⟨4, 531398, (some ⟨(-249982), (-677278), (-55153), 337286⟩)⟩ (.node (.node .empty ⟨5, 532030, (some ⟨(-247147), (-684735), (-57589), 342517⟩)⟩ .empty) ⟨6, 532678, (some ⟨(-244230), (-692408), (-60096), 347899⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨8, 534024, (some ⟨(-235436), (-705868), (-67429), 358564⟩)⟩ .empty) ⟨9, 534722, (some ⟨(-230889), (-709964), (-70379), 361429⟩)⟩ .empty) ⟨10, 535435, (some ⟨(-227624), (-718377), (-73192), 367368⟩)⟩ (.node (.node .empty ⟨11, 536166, (some ⟨(-222869), (-728627), (-78099), 375978⟩)⟩ .empty) ⟨13, 537680, (some ⟨(-214544), (-742148), (-84313), 385577⟩)⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨7, 533344, (some ⟨(-238539), (-697815), (-64748), 352879⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨7, 533344, (some ⟨(-238539), (-697815), (-64748), 352879⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨17, 540919, (some ⟨(-198193), (-775756), (-97436), 409453⟩)⟩ .empty) ⟨19, 542652, (some ⟨(-188892), (-791265), (-104419), 420476⟩)⟩ .empty) ⟨21, 544457, (some ⟨(-177508), (-809236), (-114269), 435098⟩)⟩ (.node (.node .empty ⟨23, 546341, (some ⟨(-167466), (-826070), (-121881), 447169⟩)⟩ .empty) ⟨25, 548306, (some ⟨(-157066), (-843553), (-129767), 459709⟩)⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨29, 552486, (some ⟨(-133114), (-882615), (-149506), 489991⟩)⟩ .empty) ⟨31, 554708, (some ⟨(-121491), (-902275), (-158399), 504222⟩)⟩ .empty) ⟨33, 557021, (some ⟨(-109449), (-922671), (-167612), 518990⟩)⟩ (.node (.node .empty ⟨36, 560678, (some ⟨(-90216), (-951419), (-181762), 539876⟩)⟩ .empty) ⟨38, 563244, (some ⟨(-77094), (-973720), (-191791), 556043⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨27, 550354, (some ⟨(-144340), (-863699), (-140918), 476306⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨27, 550354, (some ⟨(-144340), (-863699), (-140918), 476306⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨15, 539266, (some ⟨(-205910), (-756262), (-90767), 395601⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨15, 539266, (some ⟨(-205910), (-756262), (-90767), 395601⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨0, 529048, (some ⟨(-263074), (-651772), (-44259), 318472⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨0, 529048, (some ⟨(-263074), (-651772), (-44259), 318472⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨44, 571596, (some ⟨(-34353), (-1038189), (-223215), 602975⟩)⟩ .empty) ⟨47, 576163, (some ⟨(-8270), (-1067422), (-243573), 627900⟩)⟩ (.node .empty ⟨50, 581011, (some ⟨15895, (-1103709), (-261410), 654613⟩)⟩ .empty)) ⟨53, 586161, (some ⟨41208, (-1133105), (-278725), 676563⟩)⟩ (.node (.node .empty ⟨56, 591620, (some ⟨67499, (-1163658), (-296659), 699431⟩)⟩ .empty) ⟨59, 597412, (some ⟨98247, (-1198196), (-320855), 729569⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨66, 612246, (some ⟨164701, (-1256720), (-363121), 775199⟩)⟩ .empty) ⟨69, 619202, (some ⟨194366, (-1281480), (-381611), 794764⟩)⟩ .empty) ⟨72, 626521, (some ⟨223371, (-1295954), (-397906), 807259⟩)⟩ (.node (.node .empty ⟨75, 634198, (some ⟨251052, (-1299530), (-411510), 812276⟩)⟩ .empty) ⟨78, 642218, (some ⟨278650, (-1302988), (-424878), 817382⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨62, 603532, (some ⟨126816, (-1231351), (-340406), 754719⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨62, 603532, (some ⟨126816, (-1231351), (-340406), 754719⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨84, 659182, (some ⟨326802, (-1276925), (-441704), 805027⟩)⟩ .empty) ⟨87, 668037, (some ⟨346355, (-1248426), (-444760), 788292⟩)⟩ .empty) ⟨89, 674030, (some ⟨356393, (-1219879), (-443435), 770560⟩)⟩ (.node (.node .empty ⟨91, 680073, (some ⟨363438, (-1182761), (-438925), 746920⟩)⟩ .empty) ⟨93, 686115, (some ⟨373733, (-1149623), (-441013), 731630⟩)⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨97, 698091, (some ⟨372818, (-1043065), (-417595), 661738⟩)⟩ .empty) ⟨98, 701029, (some ⟨370637, (-1013174), (-410058), 642006⟩)⟩ .empty) ⟨99, 703934, (some ⟨368438, (-984579), (-402734), 623179⟩)⟩ (.node (.node .empty ⟨100, 706803, (some ⟨364011, (-950415), (-393182), 600463⟩)⟩ .empty) ⟨101, 709613, (some ⟨357553, (-911692), (-381686), 574567⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨95, 692138, (some ⟨374666, (-1098564), (-430490), 698221⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨95, 692138, (some ⟨374666, (-1098564), (-430490), 698221⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨81, 650561, (some ⟨304084, (-1295346), (-435032), 814887⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨81, 650561, (some ⟨304084, (-1295346), (-435032), 814887⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨103, 715077, (some ⟨345313, (-841188), (-360299), 527600⟩)⟩ .empty) ⟨104, 717710, (some ⟨335749, (-798629), (-346387), 499013⟩)⟩ (.node .empty ⟨105, 720270, (some ⟨326703, (-759300), (-333344), 472665⟩)⟩ .empty)) ⟨106, 722743, (some ⟨314801, (-714124), (-317666), 442236⟩)⟩ (.node (.node .empty ⟨107, 725127, (some ⟨303712, (-672958), (-303168), 414581⟩)⟩ .empty) ⟨108, 727415, (some ⟨290473, (-628157), (-286827), 384381⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨110, 731672, (some ⟨264044, (-540679), (-256863), 328400⟩)⟩ .empty) ⟨111, 733614, (some ⟨247216, (-493442), (-237937), 296212⟩)⟩ .empty) ⟨112, 735441, (some ⟨230278, (-447995), (-219295), 265246⟩)⟩ (.node (.node .empty ⟨113, 737149, (some ⟨213580, (-405015), (-201264), 235970⟩)⟩ .empty) ⟨114, 738699, (some ⟨195186, (-360345), (-181984), 205483⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨109, 729596, (some ⟨278999, (-585546), (-274313), 358906⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨109, 729596, (some ⟨278999, (-585546), (-274313), 358906⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨116, 741400, (some ⟨157549, (-275198), (-143791), 147330⟩)⟩ .empty) ⟨117, 742540, (some ⟨143284, (-244082), (-129447), 126173⟩)⟩ .empty) ⟨118, 743644, (some ⟨146044, (-245786), (-130876), 127828⟩)⟩ (.node (.node .empty ⟨119, 744760, (some ⟨148833, (-247508), (-132320), 129501⟩)⟩ .empty) ⟨120, 745888, (some ⟨151653, (-249249), (-133780), 131193⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨123, 747335, (some ⟨36685, (-57756), (-32108), 0⟩)⟩ .empty) ⟨126, 748091, (some ⟨37198, (-56219), (-32375), 0⟩)⟩ .empty) ⟨129, 748809, (some ⟨37632, (-54703), (-32637), 1⟩)⟩ (.node (.node .empty ⟨132, 749489, (some ⟨37989, (-53207), (-32894), 1⟩)⟩ .empty) ⟨135, 750134, (some ⟨38271, (-51733), (-33145), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨121, 746808, (some ⟨36406, (-59146), (-31871), 1⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨121, 746808, (some ⟨36406, (-59146), (-31871), 1⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨115, 740139, (some ⟨176833, (-317731), (-163132), 176395⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨115, 740139, (some ⟨176833, (-317731), (-163132), 176395⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨102, 712375, (some ⟨351324, (-875348), (-370737), 550326⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨102, 712375, (some ⟨351324, (-875348), (-370737), 550326⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨41, 567296, (some ⟨(-56240), (-1005132), (-207130), 578898⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨41, 567296, (some ⟨(-56240), (-1005132), (-207130), 578898⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-26), 518631, (some ⟨(-316189), (-534049), 0, 234315⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-26), 518631, (some ⟨(-316189), (-534049), 0, 234315⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 10 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-451), (-98319), (some ⟨4904, (-13061), (-5377), (-30343)⟩)⟩ .empty) ⟨(-342), (-98309), (some ⟨10391, (-27723), (-11377), (-18446)⟩)⟩ (.node .empty ⟨(-328), (-98275), (some ⟨12534, (-33442), (-13724), (-13800)⟩)⟩ .empty)) ⟨(-312), (-97759), (some ⟨14016, (-35562), (-17287), (-9495)⟩)⟩ (.node (.node .empty ⟨(-304), (-97355), (some ⟨15630, (-40793), (-19419), (-5204)⟩)⟩ .empty) ⟨(-298), (-96964), (some ⟨16853, (-44492), (-21267), (-1842)⟩)⟩ (.node .empty ⟨(-292), (-96542), (some ⟨17796, (-44471), (-23534), 0⟩)⟩ .empty)))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-284), (-95444), (some ⟨19053, (-44473), (-26897), 2822⟩)⟩ .empty) ⟨(-280), (-94700), (some ⟨19885, (-46455), (-28682), 5362⟩)⟩ (.node .empty ⟨(-275), (-93770), (some ⟨20809, (-48478), (-31101), 8541⟩)⟩ .empty)) ⟨(-269), (-92301), (some ⟨22726, (-53459), (-34482), 13847⟩)⟩ (.node (.node .empty ⟨(-262), (-90597), (some ⟨25558, (-60971), (-39129), 21404⟩)⟩ .empty) ⟨(-254), (-88117), (some ⟨28124, (-67001), (-45206), 29774⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-288), (-96067), (some ⟨17743, (-41424), (-25142), 0⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-288), (-96067), (some ⟨17743, (-41424), (-25142), 0⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-237), (-80928), (some ⟨37130, (-88908), (-63421), 56269⟩)⟩ .empty) ⟨(-229), (-76142), (some ⟨43295, (-104389), (-75502), 74282⟩)⟩ (.node .empty ⟨(-221), (-70092), (some ⟨48669, (-116851), (-89859), 93354⟩)⟩ .empty)) ⟨(-213), (-62324), (some ⟨55477, (-132837), (-108142), 117698⟩)⟩ (.node (.node .empty ⟨(-205), (-52070), (some ⟨63379, (-151273), (-131262), 147800⟩)⟩ .empty) ⟨(-199), (-42386), (some ⟨69372, (-164991), (-152270), 173988⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-191), (-27426), (some ⟨75736, (-177903), (-185423), 211717⟩)⟩ .empty) ⟨(-188), (-20487), (some ⟨77059, (-180662), (-199363), 226678⟩)⟩ (.node .empty ⟨(-185), (-13004), (some ⟨77912, (-182490), (-214349), 242345⟩)⟩ .empty)) ⟨(-182), (-4760), (some ⟨78517, (-184007), (-230672), 259247⟩)⟩ (.node (.node .empty ⟨(-179), 4663, (some ⟨79304, (-185128), (-248728), 277481⟩)⟩ .empty) ⟨(-177), 11537, (some ⟨77756, (-182053), (-260300), 287928⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-195), (-35267), (some ⟨72444, (-171682), (-167839), 192060⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-195), (-35267), (some ⟨72444, (-171682), (-167839), 192060⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-245), (-84407), (some ⟨32959, (-79458), (-53985), 43359⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-245), (-84407), (some ⟨32959, (-79458), (-53985), 43359⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-173), 27374, (some ⟨73189, (-173463), (-284867), 309388⟩)⟩ .empty) ⟨(-171), 36351, (some ⟨65588, (-158101), (-294106), 312988⟩)⟩ (.node .empty ⟨(-169), 46097, (some ⟨62500, (-153041), (-308052), 325161⟩)⟩ .empty)) ⟨(-167), 56478, (some ⟨53953, (-136943), (-318231), 329515⟩)⟩ (.node (.node .empty ⟨(-165), 67618, (some ⟨44939, (-120660), (-328889), 334334⟩)⟩ .empty) ⟨(-163), 79555, (some ⟨35612, (-103882), (-340124), 339439⟩)⟩ (.node .empty ⟨(-161), 92206, (some ⟨20954, (-78380), (-347190), 337462⟩)⟩ .empty)))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-157), 121074, (some ⟨(-16218), (-17083), (-354941), 323714⟩)⟩ .empty) ⟨(-155), 136975, (some ⟨(-35186), 11501, (-359137), 318167⟩)⟩ (.node .empty ⟨(-153), 152941, (some ⟨(-38655), 13066, (-383107), 342137⟩)⟩ .empty)) ⟨(-152), 161388, (some ⟨(-40502), 13911, (-395865), 354895⟩)⟩ (.node (.node .empty ⟨(-151), 170307, (some ⟨(-42565), 14913, (-409032), 368062⟩)⟩ .empty) ⟨(-150), 179606, (some ⟨(-44698), 15952, (-422782), 381812⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-159), 106205, (some ⟨2467, (-46824), (-350901), 329967⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-159), 106205, (some ⟨2467, (-46824), (-350901), 329967⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-148), 199813, (some ⟨(-49233), 18178, (-452111), 411141⟩)⟩ .empty) ⟨(-147), 210839, (some ⟨(-51626), 19360, (-467782), 426812⟩)⟩ (.node .empty ⟨(-146), 217786, (some ⟨(-170315), 64371, (-260307), 219337⟩)⟩ .empty)) ⟨(-145), 223311, (some ⟨(-291061), 109148, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-144), 227271, (some ⟨(-293553), 108389, (-40970), 0⟩)⟩ .empty) ⟨(-143), 231241, (some ⟨(-296326), 108165, (-40970), 0⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-141), 239205, (some ⟨(-301030), 106638, (-40970), 0⟩)⟩ .empty) ⟨(-140), 243200, (some ⟨(-303292), 105876, (-40970), 0⟩)⟩ (.node .empty ⟨(-139), 247161, (some ⟨(-308361), 106869, (-35932), (-5038)⟩)⟩ .empty)) ⟨(-138), 251181, (some ⟨(-312685), 108367, (-34443), (-6527)⟩)⟩ (.node (.node .empty ⟨(-137), 255255, (some ⟨(-317079), 109890, (-32818), (-8152)⟩)⟩ .empty) ⟨(-136), 259301, (some ⟨(-321506), 111424, (-31142), (-9828)⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-142), 235218, (some ⟨(-298708), 107401, (-40970), 0⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-142), 235218, (some ⟨(-298708), 107401, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-149), 189313, (some ⟨(-46836), 16967, (-437223), 396253⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-149), 189313, (some ⟨(-46836), 16967, (-437223), 396253⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-175), 18968, (some ⟨75748, (-178215), (-272356), 298591⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-175), 18968, (some ⟨75748, (-178215), (-272356), 298591⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-134), 267155, (some ⟨(-340879), 113909, 0, (-39016)⟩)⟩ .empty) ⟨(-133), 271125, (some ⟨(-329724), 48725, 0, (-10681)⟩)⟩ (.node .empty ⟨(-132), 274223, (some ⟨(-331308), 43619, 0, (-8067)⟩)⟩ .empty)) ⟨(-131), 277263, (some ⟨(-332842), 38331, 0, (-5378)⟩)⟩ (.node (.node .empty ⟨(-130), 280235, (some ⟨(-334284), 32670, 0, (-2531)⟩)⟩ .empty) ⟨(-129), 283027, (some ⟨(-334352), 25745, 0, 0⟩)⟩ (.node .empty ⟨(-128), 285769, (some ⟨(-333279), 21755, 0, 0⟩)⟩ .empty)))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-126), 291338, (some ⟨(-332261), 15774, 0, 0⟩)⟩ .empty) ⟨(-125), 294269, (some ⟨(-330691), 11828, 0, 0⟩)⟩ (.node .empty ⟨(-124), 297162, (some ⟨(-319734), (-24167), 0, 12672⟩)⟩ .empty)) ⟨(-119), 299391, (some ⟨(-224016), (-344304), 0, 135830⟩)⟩ (.node (.node .empty ⟨(-114), 299605, (some ⟨(-224990), (-346325), 0, 137514⟩)⟩ .empty) ⟨(-110), 300033, (some ⟨(-226502), (-349899), 0, 140385⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-127), 288555, (some ⟨(-332835), 18763, 0, 0⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-127), 288555, (some ⟨(-332835), 18763, 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-105), 300810, (some ⟨(-227533), (-350406), 0, 141039⟩)⟩ .empty) ⟨(-103), 301230, (some ⟨(-229002), (-354504), 0, 144235⟩)⟩ (.node .empty ⟨(-102), 301482, (some ⟨(-229343), (-355264), 0, 144823⟩)⟩ .empty)) ⟨(-101), 301696, (some ⟨(-229288), (-354720), 0, 144382⟩)⟩ (.node (.node .empty ⟨(-100), 302039, (some ⟨(-229536), (-355287), 0, 144785⟩)⟩ .empty) ⟨(-99), 302331, (some ⟨(-229589), (-355221), 0, 144683⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-97), 302971, (some ⟨(-229818), (-355679), 0, 144887⟩)⟩ .empty) ⟨(-96), 303289, (some ⟨(-230402), (-357641), 0, 146308⟩)⟩ (.node .empty ⟨(-95), 303611, (some ⟨(-231440), (-361253), 0, 148998⟩)⟩ .empty)) ⟨(-94), 303989, (some ⟨(-230847), (-362696), (-668), 150143⟩)⟩ (.node (.node .empty ⟨(-93), 304381, (some ⟨(-230430), (-363899), (-1171), 151056⟩)⟩ .empty) ⟨(-92), 304777, (some ⟨(-229091), (-367447), (-2746), 154059⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-98), 302583, (some ⟨(-229639), (-355201), 0, 144600⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-98), 302583, (some ⟨(-229639), (-355201), 0, 144600⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-107), 300327, (some ⟨(-227656), (-352202), 0, 142294⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-107), 300327, (some ⟨(-227656), (-352202), 0, 142294⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-90), 305608, (some ⟨(-226873), (-372671), (-5271), 158480⟩)⟩ .empty) ⟨(-89), 306134, (some ⟨(-226200), (-374546), (-6088), 159992⟩)⟩ (.node .empty ⟨(-88), 306572, (some ⟨(-222396), (-374514), (-8731), 160552⟩)⟩ .empty)) ⟨(-87), 307019, (some ⟨(-221622), (-376564), (-9670), 162244⟩)⟩ (.node (.node .empty ⟨(-86), 307408, (some ⟨(-219801), (-379946), (-11674), 165337⟩)⟩ .empty) ⟨(-85), 307959, (some ⟨(-219456), (-382295), (-12371), 167181⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-82), 309447, (some ⟨(-216225), (-390447), (-16361), 174225⟩)⟩ .empty) ⟨(-80), 310421, (some ⟨(-213250), (-396466), (-19834), 179699⟩)⟩ (.node .empty ⟨(-78), 311639, (some ⟨(-211535), (-401093), (-21966), 183515⟩)⟩ .empty)) ⟨(-76), 312827, (some ⟨(-208658), (-408459), (-25743), 190177⟩)⟩ (.node (.node .empty ⟨(-74), 314059, (some ⟨(-204430), (-409059), (-28863), 191181⟩)⟩ .empty) ⟨(-72), 315502, (some ⟨(-201500), (-416635), (-32763), 198032⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-84), 308442, (some ⟨(-218540), (-384252), (-13400), 168821⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-84), 308442, (some ⟨(-218540), (-384252), (-13400), 168821⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-68), 318713, (some ⟨(-197148), (-428340), (-38128), 207634⟩)⟩ .empty) ⟨(-66), 320237, (some ⟨(-193208), (-436583), (-43007), 215343⟩)⟩ (.node .empty ⟨(-64), 321876, (some ⟨(-188799), (-439272), (-46645), 217998⟩)⟩ .empty)) ⟨(-62), 323601, (some ⟨(-186024), (-446274), (-49889), 223674⟩)⟩ (.node (.node .empty ⟨(-60), 325425, (some ⟨(-183204), (-454266), (-53328), 230094⟩)⟩ .empty) ⟨(-57), 328313, (some ⟨(-175046), (-464172), (-61578), 239797⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-51), 334789, (some ⟨(-162463), (-487818), (-74666), 259394⟩)⟩ .empty) ⟨(-48), 338977, (some ⟨(-156497), (-503506), (-81526), 271865⟩)⟩ (.node .empty ⟨(-45), 343229, (some ⟨(-146056), (-517066), (-92518), 285391⟩)⟩ .empty)) ⟨(-41), 348761, (some ⟨(-136506), (-541804), (-103620), 305372⟩)⟩ (.node (.node .empty ⟨(-37), 354990, (some ⟨(-123059), (-555413), (-115602), 317811⟩)⟩ .empty) ⟨(-33), 361628, (some ⟨(-110222), (-577083), (-128470), 336077⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-54), 331457, (some ⟨(-169781), (-478120), (-67825), 251106⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-54), 331457, (some ⟨(-169781), (-478120), (-67825), 251106⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-70), 317148, (some ⟨(-199128), (-421684), (-35433), 202240⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-70), 317148, (some ⟨(-199128), (-421684), (-35433), 202240⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-91), 305193, (some ⟨(-228459), (-369296), (-3522), 155538⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-91), 305193, (some ⟨(-228459), (-369296), (-3522), 155538⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-135), 263323, (some ⟨(-325964), 112970, (-29416), (-11554)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-135), 263323, (some ⟨(-325964), 112970, (-29416), (-11554)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-23), 380915, (some ⟨(-68695), (-631679), (-169629), 387113⟩)⟩ .empty) ⟨(-18), 392685, (some ⟨(-46902), (-652187), (-188867), 406852⟩)⟩ (.node .empty ⟨(-13), 406998, (some ⟨(-23949), (-683600), (-210793), 434871⟩)⟩ .empty)) ⟨(-8), 418744, (some ⟨(-2125), (-676707), (-226059), 436283⟩)⟩ (.node (.node .empty ⟨(-3), 433633, (some ⟨22166, (-700063), (-247373), 459105⟩)⟩ .empty) ⟨2, 449757, (some ⟨48170, (-704909), (-271102), 475136⟩)⟩ (.node .empty ⟨6, 463458, (some ⟨64529, (-705587), (-283135), 480694⟩)⟩ .empty)))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨14, 491304, (some ⟨86153, (-670970), (-292355), 463836⟩)⟩ .empty) ⟨17, 501011, (some ⟨89682, (-647615), (-290167), 448785⟩)⟩ (.node .empty ⟨20, 512287, (some ⟨86766, (-606103), (-280261), 419905⟩)⟩ .empty)) ⟨23, 523210, (some ⟨85575, (-578419), (-272478), 399248⟩)⟩ (.node (.node .empty ⟨25, 529344, (some ⟨87442, (-571430), (-270156), 392780⟩)⟩ .empty) ⟨27, 536201, (some ⟨88577, (-564160), (-266436), 384973⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨10, 477999, (some ⟨77343, (-693293), (-290283), 476404⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨10, 477999, (some ⟨77343, (-693293), (-290283), 476404⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨31, 550438, (some ⟨89764, (-549675), (-256475), 367220⟩)⟩ .empty) ⟨32, 553583, (some ⟨85730, (-533380), (-248903), 353451⟩)⟩ (.node .empty ⟨33, 557135, (some ⟨78982, (-509737), (-238338), 334351⟩)⟩ .empty)) ⟨34, 560114, (some ⟨72053, (-486851), (-227528), 315453⟩)⟩ (.node (.node .empty ⟨35, 563316, (some ⟨63240, (-459210), (-214851), 293319⟩)⟩ .empty) ⟨36, 566477, (some ⟨58326, (-444606), (-205967), 279377⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨38, 572298, (some ⟨48030, (-413079), (-188262), 251002⟩)⟩ .empty) ⟨39, 575210, (some ⟨39396, (-390380), (-175236), 230728⟩)⟩ (.node .empty ⟨40, 578028, (some ⟨29735, (-363655), (-162029), 209166⟩)⟩ .empty)) ⟨41, 580650, (some ⟨21896, (-345077), (-149663), 191126⟩)⟩ (.node (.node .empty ⟨42, 583049, (some ⟨21177, (-342039), (-145412), 185718⟩)⟩ .empty) ⟨43, 585389, (some ⟨22556, (-340727), (-144633), 184173⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨37, 569440, (some ⟨57765, (-441238), (-201941), 273873⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨37, 569440, (some ⟨57765, (-441238), (-201941), 273873⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨29, 543414, (some ⟨89398, (-556951), (-261983), 376574⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨29, 543414, (some ⟨89398, (-556951), (-261983), 376574⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨45, 590017, (some ⟨26653, (-337718), (-146014), 183812⟩)⟩ .empty) ⟨46, 592018, (some ⟨19473, (-322315), (-133851), 167126⟩)⟩ (.node .empty ⟨47, 593565, (some ⟨(-3046), (-287217), (-99025), 122938⟩)⟩ .empty)) ⟨48, 595395, (some ⟨(-11403), (-261961), (-89055), 105783⟩)⟩ (.node (.node .empty ⟨49, 597046, (some ⟨(-21317), (-234132), (-77875), 86985⟩)⟩ .empty) ⟨50, 598570, (some ⟨(-23349), (-224776), (-74364), 80811⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨53, 602802, (some ⟨(-49694), (-156480), (-45411), 34661⟩)⟩ .empty) ⟨55, 605161, (some ⟨(-69579), (-111205), (-24945), 3959⟩)⟩ (.node .empty ⟨56, 606282, (some ⟨(-67426), (-112609), (-25911), 5114⟩)⟩ .empty)) ⟨57, 607394, (some ⟨(-65162), (-114057), (-27060), 6458⟩)⟩ (.node (.node .empty ⟨58, 608522, (some ⟨(-62623), (-115607), (-28724), 8327⟩)⟩ .empty) ⟨59, 609630, (some ⟨(-68854), (-103352), (-22310), 0⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨51, 600023, (some ⟨(-27291), (-211415), (-69126), 71955⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨51, 600023, (some ⟨(-27291), (-211415), (-69126), 71955⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨61, 611802, (some ⟨(-66780), (-102613), (-22477), 1⟩)⟩ .empty) ⟨62, 612841, (some ⟨(-65949), (-101686), (-22648), 0⟩)⟩ (.node .empty ⟨64, 614895, (some ⟨(-64141), (-100429), (-22896), 1⟩)⟩ .empty)) ⟨66, 616876, (some ⟨(-62199), (-99680), (-23061), 1⟩)⟩ (.node (.node .empty ⟨67, 617854, (some ⟨(-61459), (-98770), (-23228), 1⟩)⟩ .empty) ⟨68, 618551, (some ⟨(-58429), (-103400), (-22519), 0⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨70, 620111, (some ⟨(-54835), (-106178), (-22131), 0⟩)⟩ .empty) ⟨71, 620957, (some ⟨(-53922), (-105467), (-22269), 1⟩)⟩ (.node .empty ⟨72, 621792, (some ⟨(-53024), (-104764), (-22405), 1⟩)⟩ .empty)) ⟨73, 622617, (some ⟨(-52075), (-104213), (-22516), 0⟩)⟩ (.node (.node .empty ⟨74, 623430, (some ⟨(-51212), (-103514), (-22651), 1⟩)⟩ .empty) ⟨75, 624231, (some ⟨(-50363), (-102823), (-22784), 1⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨69, 619253, (some ⟨(-55829), (-106744), (-22016), 0⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨69, 619253, (some ⟨(-55829), (-106744), (-22016), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨60, 610727, (some ⟨(-67790), (-103048), (-22383), 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨60, 610727, (some ⟨(-67790), (-103048), (-22383), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨44, 587709, (some ⟨24720, (-339471), (-145432), 184167⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨44, 587709, (some ⟨24720, (-339471), (-145432), 184167⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨78, 626259, (some ⟨(-83821), (-102297), 0, 0⟩)⟩ .empty) ⟨80, 627108, (some ⟨(-82987), (-101939), 0, 0⟩)⟩ (.node .empty ⟨82, 627919, (some ⟨(-82194), (-101618), 0, 0⟩)⟩ .empty)) ⟨84, 628694, (some ⟨(-81439), (-101335), 0, 0⟩)⟩ (.node (.node .empty ⟨86, 629435, (some ⟨(-80719), (-101089), 0, 0⟩)⟩ .empty) ⟨94, 630013, (some ⟨(-93002), (-146405), 0, 34194⟩)⟩ (.node .empty ⟨100, 630213, (some ⟨(-92729), (-150230), 0, 36158⟩)⟩ .empty)))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨107, 631125, (some ⟨(-89165), (-156568), (-1979), 39757⟩)⟩ .empty) ⟨110, 631617, (some ⟨(-86788), (-160304), (-3720), 42456⟩)⟩ (.node .empty ⟨113, 632177, (some ⟨(-84143), (-163959), (-5616), 45145⟩)⟩ .empty)) ⟨115, 632573, (some ⟨(-82177), (-166518), (-7059), 47108⟩)⟩ (.node (.node .empty ⟨117, 632964, (some ⟨(-79792), (-167504), (-8399), 47781⟩)⟩ .empty) ⟨120, 633590, (some ⟨(-76633), (-171319), (-10624), 50690⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨104, 630664, (some ⟨(-92196), (-154117), 0, 37956⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨104, 630664, (some ⟨(-92196), (-154117), 0, 37956⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨126, 634880, (some ⟨(-68944), (-177733), (-15714), 55821⟩)⟩ .empty) ⟨130, 636005, (some ⟨(-63456), (-182438), (-19319), 59594⟩)⟩ (.node .empty ⟨134, 637283, (some ⟨(-57978), (-188731), (-22886), 64239⟩)⟩ .empty)) ⟨138, 638646, (some ⟨(-51853), (-195910), (-27216), 69945⟩)⟩ (.node (.node .empty ⟨141, 639732, (some ⟨(-46786), (-200910), (-30782), 74140⟩)⟩ .empty) ⟨144, 640872, (some ⟨(-41955), (-205793), (-33871), 77857⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨148, 642488, (some ⟨(-35290), (-213036), (-38189), 83359⟩)⟩ .empty) ⟨150, 643333, (some ⟨(-31751), (-215576), (-40290), 85358⟩)⟩ (.node .empty ⟨152, 644207, (some ⟨(-28170), (-218450), (-42452), 87604⟩)⟩ .empty)) ⟨154, 645107, (some ⟨(-24512), (-220981), (-44594), 89619⟩)⟩ (.node (.node .empty ⟨156, 646037, (some ⟨(-20332), (-225230), (-47764), 93506⟩)⟩ .empty) ⟨157, 646512, (some ⟨(-18429), (-226191), (-48829), 94321⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨146, 641668, (some ⟨(-38524), (-208307), (-35926), 79820⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨146, 641668, (some ⟨(-38524), (-208307), (-35926), 79820⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨123, 634114, (some ⟨(-73114), (-174966), (-13038), 53536⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨123, 634114, (some ⟨(-73114), (-174966), (-13038), 53536⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨159, 647486, (some ⟨(-14623), (-228991), (-51084), 96578⟩)⟩ .empty) ⟨160, 647985, (some ⟨(-12695), (-229269), (-52047), 96921⟩)⟩ (.node .empty ⟨161, 648488, (some ⟨(-10774), (-231526), (-53311), 98660⟩)⟩ .empty)) ⟨162, 648999, (some ⟨(-8832), (-233401), (-54523), 100133⟩)⟩ (.node (.node .empty ⟨163, 649518, (some ⟨(-6873), (-234321), (-55594), 100936⟩)⟩ .empty) ⟨164, 650045, (some ⟨(-4926), (-234599), (-56555), 101292⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨166, 651121, (some ⟨(-969), (-237143), (-58812), 103411⟩)⟩ .empty) ⟨167, 651671, (some ⟨1702, (-240096), (-61184), 106452⟩)⟩ (.node .empty ⟨169, 652785, (some ⟨5622, (-240607), (-63097), 107180⟩)⟩ .empty)) ⟨171, 653927, (some ⟨9686, (-243330), (-65432), 109479⟩)⟩ (.node (.node .empty ⟨173, 655102, (some ⟨13613, (-243830), (-67319), 110227⟩)⟩ .empty) ⟨175, 656339, (some ⟨17728, (-246284), (-69614), 112363⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨165, 650581, (some ⟨(-2920), (-236875), (-57857), 103056⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨165, 650581, (some ⟨(-2920), (-236875), (-57857), 103056⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨179, 659006, (some ⟨25846, (-249527), (-73836), 115500⟩)⟩ .empty) ⟨181, 660274, (some ⟨29718, (-249666), (-75583), 116046⟩)⟩ (.node .empty ⟨184, 662095, (some ⟨35233, (-248252), (-77745), 115755⟩)⟩ .empty)) ⟨187, 664127, (some ⟨41011, (-248870), (-80362), 116914⟩)⟩ (.node (.node .empty ⟨190, 666114, (some ⟨46356, (-247487), (-82379), 116700⟩)⟩ .empty) ⟨193, 668224, (some ⟨51521, (-245760), (-84214), 116268⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨201, 673955, (some ⟨63591, (-234624), (-87763), 111738⟩)⟩ .empty) ⟨205, 676848, (some ⟨66621, (-221901), (-86170), 103975⟩)⟩ (.node .empty ⟨210, 680388, (some ⟨69073, (-205019), (-83236), 93603⟩)⟩ .empty)) ⟨217, 685235, (some ⟨69654, (-179264), (-77177), 77564⟩)⟩ (.node (.node .empty ⟨232, 692705, (some ⟨43077, (-82551), (-42172), 14064⟩)⟩ .empty) ⟨249, 698236, (some ⟨35998, (-55619), (-32450), 0⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨197, 671068, (some ⟨57341, (-239851), (-85423), 113213⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨197, 671068, (some ⟨57341, (-239851), (-85423), 113213⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨177, 657577, (some ⟨21647, (-246749), (-71465), 113113⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨177, 657577, (some ⟨21647, (-246749), (-71465), 113113⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨158, 646996, (some ⟨(-16508), (-226478), (-49796), 94663⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨158, 646996, (some ⟨(-16508), (-226478), (-49796), 94663⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨76, 625022, (some ⟨(-49455), (-102286), (-22892), 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨76, 625022, (some ⟨(-49455), (-102286), (-22892), 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-28), 370716, (some ⟨(-89162), (-603568), (-150121), 362324⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-28), 370716, (some ⟨(-89162), (-603568), (-150121), 362324⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 10 c d
def g3llll : Staircase := (.node (.node (.node (.node .empty ⟨(-429), (-147470), (some ⟨5512, (-14712), (-6037), (-29017)⟩)⟩ .empty) ⟨(-391), (-146918), (some ⟨8916, (-23384), (-10022), (-21570)⟩)⟩ .empty) ⟨(-373), (-146541), (some ⟨10413, (-26769), (-13080), (-17187)⟩)⟩ (.node .empty ⟨(-361), (-145875), (some ⟨12141, (-31837), (-15787), (-12416)⟩)⟩ .empty)) ⟨(-345), (-143407), (some ⟨13194, (-34627), (-20370), (-6712)⟩)⟩ (.node (.node .empty ⟨(-326), (-138868), (some ⟨14004, (-33663), (-28120), 0⟩)⟩ .empty) ⟨(-311), (-132572), (some ⟨16233, (-41158), (-37132), 11957⟩)⟩ (.node .empty ⟨(-296), (-123838), (some ⟨18968, (-51026), (-50137), 28917⟩)⟩ .empty)))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-265), (-88407), (some ⟨20335, (-65355), (-97582), 82408⟩)⟩ .empty) ⟨(-252), (-64825), (some ⟨13197, (-58240), (-129073), 111731⟩)⟩ (.node .empty ⟨(-242), (-38842), (some ⟨(-4301), (-31744), (-154829), 128394⟩)⟩ .empty)) ⟨(-234), (-11140), (some ⟨(-30802), 8773, (-172021), 131610⟩)⟩ (.node (.node .empty ⟨(-229), 9424, (some ⟨(-38573), 13247, (-197195), 156225⟩)⟩ .empty) ⟨(-225), 28245, (some ⟨(-45431), 16335, (-221332), 180362⟩)⟩ (.node .empty ⟨(-222), 44647, (some ⟨(-51424), 19135, (-241690), 200720⟩)⟩ .empty)))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-280), (-108056), (some ⟨21416, (-61406), (-70459), 53421⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-280), (-108056), (some ⟨21416, (-61406), (-70459), 53421⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-218), 54677, (some ⟨(-176364), 66137, (-40970), 0⟩)⟩ .empty) ⟨(-216), 60203, (some ⟨(-180242), 65792, (-40970), 0⟩)⟩ .empty) ⟨(-214), 65738, (some ⟨(-183754), 65094, (-40970), 0⟩)⟩ (.node .empty ⟨(-212), 71222, (some ⟨(-190407), 65989, (-34119), (-6851)⟩)⟩ .empty)) ⟨(-210), 76585, (some ⟨(-196459), 68087, (-31675), (-9295)⟩)⟩ (.node (.node .empty ⟨(-209), 79276, (some ⟨(-199532), 69152, (-30362), (-10608)⟩)⟩ .empty) ⟨(-208), 81971, (some ⟨(-202610), 70219, (-29046), (-11924)⟩)⟩ (.node .empty ⟨(-207), 84711, (some ⟨(-206430), 71543, (-25949), (-15021)⟩)⟩ .empty)))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-205), 90232, (some ⟨(-212816), 73756, (-22666), (-18304)⟩)⟩ .empty) ⟨(-204), 92947, (some ⟨(-215787), 74785, (-21572), (-19398)⟩)⟩ (.node .empty ⟨(-203), 95661, (some ⟨(-218803), 75831, (-20388), (-20582)⟩)⟩ .empty)) ⟨(-202), 98558, (some ⟨(-226289), 78425, (-8404), (-32566)⟩)⟩ (.node (.node .empty ⟨(-201), 101387, (some ⟨(-226501), 54608, 0, (-29930)⟩)⟩ .empty) ⟨(-200), 103554, (some ⟨(-223320), 31116, 0, (-19584)⟩)⟩ (.node .empty ⟨(-199), 105641, (some ⟨(-224392), 27687, 0, (-17828)⟩)⟩ .empty)))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-206), 87510, (some ⟨(-209856), 72730, (-23754), (-17216)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-206), 87510, (some ⟨(-209856), 72730, (-23754), (-17216)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-220), 49303, (some ⟨(-73287), 27699, (-222735), 181765⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-220), 49303, (some ⟨(-73287), 27699, (-222735), 181765⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-197), 109703, (some ⟨(-226220), 19497, 0, (-13750)⟩)⟩ .empty) ⟨(-196), 111646, (some ⟨(-226783), 13870, 0, (-11060)⟩)⟩ .empty) ⟨(-195), 113586, (some ⟨(-227563), 9338, 0, (-8841)⟩)⟩ (.node .empty ⟨(-194), 115469, (some ⟨(-228291), 4629, 0, (-6548)⟩)⟩ .empty)) ⟨(-193), 117275, (some ⟨(-228923), (-450), 0, (-4100)⟩)⟩ (.node (.node .empty ⟨(-192), 119183, (some ⟨(-228425), (-9756), 0, 0⟩)⟩ .empty) ⟨(-191), 121135, (some ⟨(-229257), (-10417), 0, 0⟩)⟩ (.node .empty ⟨(-190), 122875, (some ⟨(-227845), (-13884), 0, 0⟩)⟩ .empty)))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-188), 126399, (some ⟨(-225921), (-19187), 0, 0⟩)⟩ .empty) ⟨(-187), 128222, (some ⟨(-224067), (-22636), 0, 0⟩)⟩ (.node .empty ⟨(-184), 131353, (some ⟨(-159331), (-237041), 0, 81443⟩)⟩ .empty)) ⟨(-174), 133205, (some ⟨(-163714), (-236145), 0, 83174⟩)⟩ (.node (.node .empty ⟨(-167), 135673, (some ⟨(-167487), (-240004), 0, 87260⟩)⟩ .empty) ⟨(-158), 139884, (some ⟨(-163925), (-250340), (-6065), 97193⟩)⟩ (.node .empty ⟨(-146), 146261, (some ⟨(-154721), (-266348), (-18841), 114065⟩)⟩ .empty)))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-189), 124600, (some ⟨(-226942), (-16535), 0, 0⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-189), 124600, (some ⟨(-226942), (-16535), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-123), 169027, (some ⟨(-135257), (-301129), (-49251), 153052⟩)⟩ .empty) ⟨(-110), 187852, (some ⟨(-117973), (-332844), (-75462), 187445⟩)⟩ .empty) ⟨(-98), 212249, (some ⟨(-98615), (-364950), (-103675), 222385⟩)⟩ (.node .empty ⟨(-86), 238513, (some ⟨(-69631), (-393634), (-140777), 259679⟩)⟩ .empty)) ⟨(-76), 266329, (some ⟨(-48397), (-400183), (-167169), 277870⟩)⟩ (.node (.node .empty ⟨(-67), 292593, (some ⟨(-33467), (-380004), (-185537), 277883⟩)⟩ .empty) ⟨(-60), 314356, (some ⟨(-28928), (-362717), (-190987), 270935⟩)⟩ (.node .empty ⟨(-54), 330899, (some ⟨(-30273), (-343061), (-188301), 257106⟩)⟩ .empty)))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-45), 356855, (some ⟨(-36896), (-316417), (-175809), 230895⟩)⟩ .empty) ⟨(-41), 369688, (some ⟨(-42689), (-303917), (-164337), 213776⟩)⟩ (.node .empty ⟨(-38), 379114, (some ⟨(-48048), (-294409), (-152970), 198367⟩)⟩ .empty)) ⟨(-35), 387776, (some ⟨(-58295), (-272240), (-134831), 172107⟩)⟩ (.node (.node .empty ⟨(-32), 395511, (some ⟨(-69554), (-244321), (-116209), 143694⟩)⟩ .empty) ⟨(-29), 402542, (some ⟨(-82612), (-203036), (-99638), 113343⟩)⟩ (.node .empty ⟨(-27), 407455, (some ⟨(-101103), (-175355), (-69763), 75520⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-49), 346836, (some ⟨(-33155), (-328283), (-182932), 243873⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-49), 346836, (some ⟨(-33155), (-328283), (-182932), 243873⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-135), 155751, (some ⟨(-145385), (-280137), (-32427), 130262⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-135), 155751, (some ⟨(-145385), (-280137), (-32427), 130262⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-198), 107688, (some ⟨(-225394), 23974, 0, (-15952)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-198), 107688, (some ⟨(-225394), 23974, 0, (-15952)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node (.node .empty ⟨(-23), 416648, (some ⟨(-113314), (-143329), (-50522), 46501⟩)⟩ .empty) ⟨(-21), 420427, (some ⟨(-115415), (-139393), (-43813), 38489⟩)⟩ .empty) ⟨(-19), 423965, (some ⟨(-117786), (-131936), (-37914), 30269⟩)⟩ (.node .empty ⟨(-17), 427439, (some ⟨(-115915), (-129947), (-38246), 29651⟩)⟩ .empty)) ⟨(-15), 430838, (some ⟨(-117131), (-123672), (-34381), 23812⟩)⟩ (.node (.node .empty ⟨(-14), 432677, (some ⟨(-118200), (-118795), (-32374), 20364⟩)⟩ .empty) ⟨(-13), 434447, (some ⟨(-118837), (-115115), (-30763), 17645⟩)⟩ (.node .empty ⟨(-12), 436159, (some ⟨(-122590), (-104694), (-26224), 10321⟩)⟩ .empty)))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-10), 439377, (some ⟨(-127740), (-89173), (-19982), 0⟩)⟩ .empty) ⟨(-9), 440938, (some ⟨(-126744), (-89410), (-20044), 0⟩)⟩ (.node .empty ⟨(-8), 442504, (some ⟨(-125759), (-89553), (-20130), 0⟩)⟩ .empty)) ⟨(-7), 444073, (some ⟨(-124940), (-88788), (-20444), 0⟩)⟩ (.node (.node .empty ⟨(-6), 445608, (some ⟨(-123951), (-88947), (-20523), 0⟩)⟩ .empty) ⟨(-5), 447049, (some ⟨(-122672), (-90444), (-20266), 0⟩)⟩ (.node .empty ⟨(-4), 448455, (some ⟨(-121458), (-91473), (-20129), 0⟩)⟩ .empty)))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-11), 437783, (some ⟨(-128575), (-90005), (-19641), 0⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-11), 437783, (some ⟨(-128575), (-90005), (-19641), 0⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-2), 451238, (some ⟨(-119217), (-92354), (-20151), 0⟩)⟩ .empty) ⟨(-1), 452617, (some ⟨(-118158), (-92456), (-20246), 0⟩)⟩ .empty) ⟨0, 453957, (some ⟨(-117074), (-92648), (-20319), 0⟩)⟩ (.node .empty ⟨1, 455413, (some ⟨(-116257), (-91830), (-20635), 0⟩)⟩ .empty)) ⟨2, 456721, (some ⟨(-115185), (-91974), (-20716), 0⟩)⟩ (.node (.node .empty ⟨3, 458009, (some ⟨(-114123), (-92070), (-20808), 0⟩)⟩ .empty) ⟨4, 459441, (some ⟨(-113338), (-91249), (-21116), 0⟩)⟩ (.node .empty ⟨5, 460783, (some ⟨(-112279), (-91343), (-21206), 0⟩)⟩ .empty)))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨7, 463748, (some ⟨(-108475), (-96554), (-20207), 0⟩)⟩ .empty) ⟨8, 465082, (some ⟨(-107617), (-95767), (-20509), 0⟩)⟩ (.node .empty ⟨9, 466323, (some ⟨(-103331), (-104648), (-18549), 0⟩)⟩ .empty)) ⟨10, 467499, (some ⟨(-101480), (-106221), (-18311), 0⟩)⟩ (.node (.node .empty ⟨11, 468688, (some ⟨(-100195), (-106147), (-18461), 0⟩)⟩ .empty) ⟨12, 469865, (some ⟨(-99153), (-105430), (-18759), 0⟩)⟩ (.node .empty ⟨13, 471038, (some ⟨(-97878), (-105355), (-18905), 0⟩)⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨6, 462230, (some ⟨(-111234), (-91390), (-21305), 0⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨6, 462230, (some ⟨(-111234), (-91390), (-21305), 0⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-3), 449965, (some ⟨(-120639), (-90648), (-20454), 0⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-3), 449965, (some ⟨(-120639), (-90648), (-20454), 0⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node (.node .empty ⟨15, 473025, (some ⟨(-124802), (-106531), 0, 0⟩)⟩ .empty) ⟨16, 473865, (some ⟨(-124207), (-106430), 0, 0⟩)⟩ .empty) ⟨17, 474698, (some ⟨(-123471), (-106524), 0, 0⟩)⟩ (.node .empty ⟨18, 475509, (some ⟨(-122880), (-106446), 0, 0⟩)⟩ .empty)) ⟨19, 476306, (some ⟨(-122191), (-106505), 0, 0⟩)⟩ (.node (.node .empty ⟨20, 477087, (some ⟨(-121606), (-106449), 0, 0⟩)⟩ .empty) ⟨22, 478583, (some ⟨(-119495), (-107466), 0, 0⟩)⟩ (.node .empty ⟨24, 479942, (some ⟨(-115610), (-110432), 0, 0⟩)⟩ .empty)))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨41, 483505, (some ⟨(-132842), (-191134), 0, 57395⟩)⟩ .empty) ⟨49, 485842, (some ⟨(-130779), (-191928), (-1874), 58755⟩)⟩ (.node .empty ⟨54, 487790, (some ⟨(-124174), (-196813), (-7116), 63668⟩)⟩ .empty)) ⟨58, 490355, (some ⟨(-114489), (-199302), (-14614), 68034⟩)⟩ (.node (.node .empty ⟨62, 492321, (some ⟨(-107989), (-210604), (-20443), 77279⟩)⟩ .empty) ⟨65, 493940, (some ⟨(-102594), (-216439), (-24533), 82077⟩)⟩ (.node .empty ⟨68, 495920, (some ⟨(-97195), (-222760), (-28703), 87261⟩)⟩ .empty)))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨31, 481747, (some ⟨(-133053), (-198006), 0, 61679⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨31, 481747, (some ⟨(-133053), (-198006), 0, 61679⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node (.node .empty ⟨74, 500467, (some ⟨(-86385), (-237021), (-37175), 98722⟩)⟩ .empty) ⟨77, 502890, (some ⟨(-80639), (-242884), (-41318), 103472⟩)⟩ .empty) ⟨80, 505413, (some ⟨(-73592), (-250293), (-47468), 110764⟩)⟩ (.node .empty ⟨83, 508051, (some ⟨(-66973), (-251613), (-51558), 112587⟩)⟩ .empty)) ⟨86, 510968, (some ⟨(-60504), (-258227), (-56335), 118188⟩)⟩ (.node (.node .empty ⟨89, 513912, (some ⟨(-53784), (-262526), (-60966), 122298⟩)⟩ .empty) ⟨93, 518097, (some ⟨(-44863), (-271707), (-67449), 130021⟩)⟩ (.node .empty ⟨97, 522331, (some ⟨(-35753), (-277073), (-73467), 135196⟩)⟩ .empty)))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨109, 536925, (some ⟨(-8717), (-289401), (-90264), 148097⟩)⟩ .empty) ⟨118, 548637, (some ⟨10863, (-286830), (-101837), 151936⟩)⟩ (.node .empty ⟨131, 566986, (some ⟨29285, (-265885), (-105450), 140234⟩)⟩ .empty)) ⟨146, 590907, (some ⟨28056, (-198158), (-86558), 93504⟩)⟩ (.node (.node .empty ⟨167, 608567, (some ⟨320, (-89466), (-41302), 15237⟩)⟩ .empty) ⟨223, 629956, (some ⟨(-25096), (-38868), (-1685), (-22702)⟩)⟩ (.node .empty ⟨293, 641760, (some ⟨1611, (-65851), (-18763), 0⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨102, 528059, (some ⟨(-24662), (-281216), (-80209), 139745⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨102, 528059, (some ⟨(-24662), (-281216), (-80209), 139745⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨71, 498146, (some ⟨(-92162), (-230984), (-32862), 93717⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨71, 498146, (some ⟨(-92162), (-230984), (-32862), 93717⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨14, 472109, (some ⟨(-121615), (-89889), 0, (-13134)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨14, 472109, (some ⟨(-121615), (-89889), 0, (-13134)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-25), 412299, (some ⟨(-109733), (-153820), (-57151), 56394⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-25), 412299, (some ⟨(-109733), (-153820), (-57151), 56394⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 10 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-283), (-50049), (some ⟨(-119263), 41333, (-30949), (-10021)⟩)⟩ .empty) ⟨(-219), 39411, (some ⟨(-115216), (-173656), (-11113), 61907⟩)⟩ (.node .empty ⟨(-178), 78327, (some ⟨(-96458), (-207020), (-55817), 112748⟩)⟩ .empty)) ⟨(-152), 125339, (some ⟨(-69851), (-237112), (-109631), 166074⟩)⟩ (.node (.node .empty ⟨(-135), 161682, (some ⟨(-62631), (-218917), (-132151), 170873⟩)⟩ .empty) ⟨(-123), 185074, (some ⟨(-72820), (-191472), (-126165), 150224⟩)⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-108), 215191, (some ⟨(-100687), (-150539), (-89605), 96920⟩)⟩ .empty) ⟨(-103), 227731, (some ⟨(-107482), (-141541), (-78296), 81955⟩)⟩ (.node .empty ⟨(-99), 234690, (some ⟨(-121954), (-118843), (-54716), 50956⟩)⟩ .empty)) ⟨(-96), 239678, (some ⟨(-133663), (-89504), (-39918), 26780⟩)⟩ (.node (.node .empty ⟨(-93), 244239, (some ⟨(-141695), (-72027), (-28757), 10295⟩)⟩ .empty) ⟨(-90), 249781, (some ⟨(-146937), (-57641), (-22780), 0⟩)⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-115), 200107, (some ⟨(-85754), (-169332), (-111575), 126063⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-115), 200107, (some ⟨(-85754), (-169332), (-111575), 126063⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-86), 257024, (some ⟨(-145504), (-58506), (-22955), 0⟩)⟩ .empty) ⟨(-84), 260254, (some ⟨(-144125), (-62486), (-22038), 0⟩)⟩ (.node .empty ⟨(-82), 263630, (some ⟨(-143191), (-62851), (-22163), 0⟩)⟩ .empty)) ⟨(-80), 267019, (some ⟨(-142359), (-62556), (-22469), 0⟩)⟩ (.node (.node .empty ⟨(-78), 270134, (some ⟨(-141253), (-63503), (-22429), 0⟩)⟩ .empty) ⟨(-77), 271855, (some ⟨(-140926), (-62909), (-22700), 0⟩)⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-75), 275186, (some ⟨(-139824), (-63630), (-22721), 0⟩)⟩ .empty) ⟨(-74), 276942, (some ⟨(-139582), (-62750), (-23063), 0⟩)⟩ (.node .empty ⟨(-73), 278595, (some ⟨(-138793), (-63926), (-22856), 0⟩)⟩ .empty)) ⟨(-72), 280279, (some ⟨(-137758), (-65863), (-22452), 0⟩)⟩ (.node (.node .empty ⟨(-71), 281902, (some ⟨(-137416), (-65242), (-22724), 0⟩)⟩ .empty) ⟨(-70), 283621, (some ⟨(-137164), (-64374), (-23056), 0⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-76), 273444, (some ⟨(-140293), (-63636), (-22612), 0⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-76), 273444, (some ⟨(-140293), (-63636), (-22612), 0⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-88), 253342, (some ⟨(-146056), (-59723), (-22387), 0⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-88), 253342, (some ⟨(-146056), (-59723), (-22387), 0⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-68), 286882, (some ⟨(-135754), (-65637), (-22938), 0⟩)⟩ .empty) ⟨(-67), 288580, (some ⟨(-135300), (-65416), (-23100), 0⟩)⟩ (.node .empty ⟨(-66), 290272, (some ⟨(-134804), (-65331), (-23224), 0⟩)⟩ .empty)) ⟨(-65), 291964, (some ⟨(-134580), (-64464), (-23545), 0⟩)⟩ (.node (.node .empty ⟨(-64), 293645, (some ⟨(-133897), (-64924), (-23529), 0⟩)⟩ .empty) ⟨(-63), 295320, (some ⟨(-137065), (-59170), (-20310), (-4653)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-61), 298576, (some ⟨(-143346), (-48600), (-13219), (-14299)⟩)⟩ .empty) ⟨(-60), 300156, (some ⟨(-144766), (-46609), (-10414), (-17597)⟩)⟩ (.node .empty ⟨(-59), 301649, (some ⟨(-147904), (-43221), (-4304), (-24463)⟩)⟩ .empty)) ⟨(-58), 303088, (some ⟨(-149220), (-40823), (-2255), (-27102)⟩)⟩ (.node (.node .empty ⟨(-57), 304506, (some ⟨(-150194), (-38851), (-660), (-29191)⟩)⟩ .empty) ⟨(-56), 305897, (some ⟨(-150616), (-37889), 0, (-29951)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-62), 296962, (some ⟨(-142922), (-49785), (-14134), (-13044)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-62), 296962, (some ⟨(-142922), (-49785), (-14134), (-13044)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-54), 308779, (some ⟨(-147830), (-52985), 0, (-22514)⟩)⟩ .empty) ⟨(-53), 310156, (some ⟨(-144720), (-66886), 0, (-16312)⟩)⟩ (.node .empty ⟨(-51), 312786, (some ⟨(-142730), (-76998), 0, (-11066)⟩)⟩ .empty)) ⟨(-49), 315237, (some ⟨(-142692), (-84240), 0, (-6004)⟩)⟩ (.node (.node .empty ⟨(-46), 318407, (some ⟨(-142729), (-92638), 0, 0⟩)⟩ .empty) ⟨(-42), 322485, (some ⟨(-140360), (-93776), 0, 0⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨(-11), 344776, (some ⟨(-137044), (-195514), (-9402), 67510⟩)⟩ .empty) ⟨13, 374434, (some ⟨(-98102), (-216688), (-45520), 97057⟩)⟩ (.node .empty ⟨37, 413991, (some ⟨(-53911), (-243820), (-79965), 126372⟩)⟩ .empty)) ⟨60, 453505, (some ⟨(-24727), (-223043), (-94361), 119989⟩)⟩ (.node (.node .empty ⟨88, 496439, (some ⟨(-57975), (-81605), (-33322), 9325⟩)⟩ .empty) ⟨145, 539786, (some ⟨(-50004), (-46258), (-9119), (-23099)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨(-31), 329782, (some ⟨(-143531), (-193377), 0, 59984⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-31), 329782, (some ⟨(-143531), (-193377), 0, 59984⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-55), 307281, (some ⟨(-150265), (-41375), 0, (-27843)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-55), 307281, (some ⟨(-150265), (-41375), 0, (-27843)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-69), 285328, (some ⟨(-136842), (-63797), (-23309), 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-69), 285328, (some ⟨(-136842), (-63797), (-23309), 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box022
