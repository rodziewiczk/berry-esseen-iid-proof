module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box013
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨2500,5000,11000,12000⟩
def d : ℤ := 144
def c : ℤ := 40970
def checker1 := pointPass box start 0 11 c d
def g1llllll : Staircase := (.node (.node (.node .empty ⟨(-598), (-43941), (some ⟨3397, (-19964), (-3542), (-26910)⟩)⟩ .empty) ⟨(-538), (-43644), (some ⟨4303, (-25033), (-4507), (-23284)⟩)⟩ .empty) ⟨(-468), (-42753), (some ⟨7015, (-40407), (-7383), (-12332)⟩)⟩ (.node (.node .empty ⟨(-436), (-42089), (some ⟨9059, (-51154), (-9624), (-4480)⟩)⟩ .empty) ⟨(-421), (-41684), (some ⟨10464, (-57282), (-11125), 0⟩)⟩ .empty))
private theorem g1llllll_ok : g1llllll.pass checker1 = true := by decide +kernel
def g1lllllr : Staircase := (.node (.node (.node .empty ⟨(-408), (-41076), (some ⟨12631, (-54262), (-14191), 0⟩)⟩ .empty) ⟨(-403), (-40733), (some ⟨13372, (-53862), (-15285), 447⟩)⟩ .empty) ⟨(-399), (-40428), (some ⟨13821, (-55283), (-15885), 1715⟩)⟩ (.node .empty ⟨(-396), (-40187), (some ⟨14198, (-56792), (-16318), 2880⟩)⟩ .empty))
private theorem g1lllllr_ok : g1lllllr.pass checker1 = true := by decide +kernel
def g1lllll : Staircase := .node g1llllll ⟨(-413), (-41364), (some ⟨11809, (-55480), (-12984), 0⟩)⟩ g1lllllr
private theorem g1lllll_point : checker1 ⟨(-413), (-41364), (some ⟨11809, (-55480), (-12984), 0⟩)⟩ = true := by decide +kernel
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllll_point,g1llllll_ok⟩,g1lllllr_ok⟩
def g1llllrl : Staircase := (.node (.node (.node .empty ⟨(-390), (-39686), (some ⟨14995, (-59979), (-17234), 5341⟩)⟩ .empty) ⟨(-387), (-39416), (some ⟨15416, (-61663), (-17718), 6641⟩)⟩ .empty) ⟨(-384), (-39143), (some ⟨15808, (-62795), (-18270), 7719⟩)⟩ (.node .empty ⟨(-381), (-38857), (some ⟨16260, (-64591), (-18793), 9112⟩)⟩ .empty))
private theorem g1llllrl_ok : g1llllrl.pass checker1 = true := by decide +kernel
def g1llllrr : Staircase := (.node (.node (.node .empty ⟨(-375), (-38246), (some ⟨17167, (-67728), (-19951), 11764⟩)⟩ .empty) ⟨(-372), (-37928), (some ⟨17673, (-69722), (-20539), 13317⟩)⟩ .empty) ⟨(-369), (-37594), (some ⟨18198, (-71797), (-21150), 14932⟩)⟩ (.node .empty ⟨(-366), (-37247), (some ⟨18685, (-73214), (-21839), 16279⟩)⟩ .empty))
private theorem g1llllrr_ok : g1llllrr.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := .node g1llllrl ⟨(-378), (-38554), (some ⟨16681, (-65809), (-19386), 10270⟩)⟩ g1llllrr
private theorem g1llllr_point : checker1 ⟨(-378), (-38554), (some ⟨16681, (-65809), (-19386), 10270⟩)⟩ = true := by decide +kernel
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llllr_point,g1llllrl_ok⟩,g1llllrr_ok⟩
def g1llll : Staircase := .node g1lllll ⟨(-393), (-39942), (some ⟨14589, (-58356), (-16768), 4088⟩)⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-393), (-39942), (some ⟨14589, (-58356), (-16768), 4088⟩)⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrll : Staircase := (.node (.node (.node .empty ⟨(-360), (-36508), (some ⟨19776, (-76968), (-23245), 19471⟩)⟩ .empty) ⟨(-358), (-36249), (some ⟨20182, (-78545), (-23721), 20710⟩)⟩ .empty) ⟨(-356), (-35982), (some ⟨20598, (-80167), (-24211), 21983⟩)⟩ (.node (.node .empty ⟨(-354), (-35704), (some ⟨21027, (-81834), (-24714), 23292⟩)⟩ .empty) ⟨(-352), (-35426), (some ⟨21467, (-83548), (-25232), 24638⟩)⟩ .empty))
private theorem g1lllrll_ok : g1lllrll.pass checker1 = true := by decide +kernel
def g1lllrlr : Staircase := (.node (.node (.node .empty ⟨(-348), (-34839), (some ⟨22305, (-86224), (-26367), 27034⟩)⟩ .empty) ⟨(-346), (-34527), (some ⟨22782, (-88068), (-26930), 28488⟩)⟩ .empty) ⟨(-343), (-34047), (some ⟨23436, (-89993), (-27861), 30314⟩)⟩ (.node .empty ⟨(-340), (-33560), (some ⟨24206, (-92952), (-28778), 32658⟩)⟩ .empty))
private theorem g1lllrlr_ok : g1lllrlr.pass checker1 = true := by decide +kernel
def g1lllrl : Staircase := .node g1lllrll ⟨(-350), (-35136), (some ⟨21841, (-84432), (-25819), 25620⟩)⟩ g1lllrlr
private theorem g1lllrl_point : checker1 ⟨(-350), (-35136), (some ⟨21841, (-84432), (-25819), 25620⟩)⟩ = true := by decide +kernel
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllrl_point,g1lllrll_ok⟩,g1lllrlr_ok⟩
def g1lllrrl : Staircase := (.node (.node (.node .empty ⟨(-334), (-32497), (some ⟨25750, (-98223), (-30790), 37177⟩)⟩ .empty) ⟨(-331), (-31923), (some ⟨26517, (-100484), (-31890), 39329⟩)⟩ .empty) ⟨(-328), (-31332), (some ⟨27428, (-103938), (-32986), 42089⟩)⟩ (.node .empty ⟨(-325), (-30721), (some ⟨28530, (-107407), (-34233), 44840⟩)⟩ .empty))
private theorem g1lllrrl_ok : g1lllrrl.pass checker1 = true := by decide +kernel
def g1lllrrr : Staircase := (.node (.node (.node .empty ⟨(-319), (-29393), (some ⟨30313, (-112650), (-36802), 49841⟩)⟩ .empty) ⟨(-316), (-28682), (some ⟨31405, (-116705), (-38127), 53110⟩)⟩ .empty) ⟨(-314), (-28188), (some ⟨32162, (-119518), (-39046), 55378⟩)⟩ (.node .empty ⟨(-312), (-27678), (some ⟨32786, (-121057), (-40041), 57066⟩)⟩ .empty))
private theorem g1lllrrr_ok : g1lllrrr.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := .node g1lllrrl ⟨(-322), (-30072), (some ⟨29404, (-109977), (-35490), 47289⟩)⟩ g1lllrrr
private theorem g1lllrr_point : checker1 ⟨(-322), (-30072), (some ⟨29404, (-109977), (-35490), 47289⟩)⟩ = true := by decide +kernel
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllrr_point,g1lllrrl_ok⟩,g1lllrrr_ok⟩
def g1lllr : Staircase := .node g1lllrl ⟨(-337), (-33039), (some ⟨25012, (-96045), (-29735), 35108⟩)⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-337), (-33039), (some ⟨25012, (-96045), (-29735), 35108⟩)⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-363), (-36876), (some ⟨19252, (-75436), (-22501), 18016⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-363), (-36876), (some ⟨19252, (-75436), (-22501), 18016⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrlll : Staircase := (.node (.node (.node .empty ⟨(-308), (-26609), (some ⟨34251, (-125662), (-42078), 61262⟩)⟩ .empty) ⟨(-306), (-26049), (some ⟨35103, (-128787), (-43125), 63804⟩)⟩ .empty) ⟨(-303), (-25171), (some ⟨36435, (-133676), (-44762), 67781⟩)⟩ (.node (.node .empty ⟨(-299), (-23927), (some ⟨37923, (-137384), (-47152), 71843⟩)⟩ .empty) ⟨(-295), (-22606), (some ⟨40110, (-144395), (-49759), 77577⟩)⟩ .empty))
private theorem g1llrlll_ok : g1llrlll.pass checker1 = true := by decide +kernel
def g1llrllr : Staircase := (.node (.node (.node .empty ⟨(-287), (-19669), (some ⟨44057, (-156645), (-55325), 88862⟩)⟩ .empty) ⟨(-283), (-18037), (some ⟨45949, (-161383), (-58417), 94087⟩)⟩ .empty) ⟨(-279), (-16287), (some ⟨48535, (-170465), (-61705), 101688⟩)⟩ (.node .empty ⟨(-276), (-14887), (some ⟨49977, (-173414), (-64337), 105590⟩)⟩ .empty))
private theorem g1llrllr_ok : g1llrllr.pass checker1 = true := by decide +kernel
def g1llrll : Staircase := .node g1llrlll ⟨(-291), (-21189), (some ⟨41787, (-148574), (-52474), 82172⟩)⟩ g1llrllr
private theorem g1llrll_point : checker1 ⟨(-291), (-21189), (some ⟨41787, (-148574), (-52474), 82172⟩)⟩ = true := by decide +kernel
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrll_point,g1llrlll_ok⟩,g1llrllr_ok⟩
def g1llrlrl : Staircase := (.node (.node (.node .empty ⟨(-270), (-11843), (some ⟨54060, (-186458), (-70037), 117405⟩)⟩ .empty) ⟨(-267), (-10187), (some ⟨56088, (-192300), (-73123), 123187⟩)⟩ .empty) ⟨(-264), (-8431), (some ⟨58211, (-198397), (-76381), 129256⟩)⟩ (.node .empty ⟨(-261), (-6580), (some ⟨60446, (-204807), (-79824), 135655⟩)⟩ .empty))
private theorem g1llrlrl_ok : g1llrlrl.pass checker1 = true := by decide +kernel
def g1llrlrr : Staircase := (.node (.node (.node .empty ⟨(-255), (-2520), (some ⟨65264, (-218558), (-87314), 149481⟩)⟩ .empty) ⟨(-252), (-304), (some ⟨67353, (-222960), (-91305), 155382⟩)⟩ .empty) ⟨(-250), 1251, (some ⟨69793, (-229720), (-94408), 161325⟩)⟩ (.node .empty ⟨(-248), 2871, (some ⟨70919, (-230789), (-97224), 164471⟩)⟩ .empty))
private theorem g1llrlrr_ok : g1llrlrr.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := .node g1llrlrl ⟨(-258), (-4611), (some ⟨62342, (-208772), (-83405), 140953⟩)⟩ g1llrlrr
private theorem g1llrlr_point : checker1 ⟨(-258), (-4611), (some ⟨62342, (-208772), (-83405), 140953⟩)⟩ = true := by decide +kernel
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrlr_point,g1llrlrl_ok⟩,g1llrlrr_ok⟩
def g1llrl : Staircase := .node g1llrll ⟨(-273), (-13408), (some ⟨52133, (-180894), (-67112), 111912⟩)⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-273), (-13408), (some ⟨52133, (-180894), (-67112), 111912⟩)⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrll : Staircase := (.node (.node (.node .empty ⟨(-244), 6318, (some ⟨75007, (-242719), (-103530), 176281⟩)⟩ .empty) ⟨(-242), 8154, (some ⟨76860, (-247327), (-106807), 181625⟩)⟩ .empty) ⟨(-240), 10065, (some ⟨78763, (-252041), (-110210), 187140⟩)⟩ (.node (.node .empty ⟨(-238), 12062, (some ⟨80735, (-256927), (-113747), 192868⟩)⟩ .empty) ⟨(-236), 14144, (some ⟨82762, (-261929), (-117422), 198783⟩)⟩ .empty))
private theorem g1llrrll_ok : g1llrrll.pass checker1 = true := by decide +kernel
def g1llrrlr : Staircase := (.node (.node (.node .empty ⟨(-232), 18587, (some ⟨86586, (-268138), (-125206), 208771⟩)⟩ .empty) ⟨(-230), 20958, (some ⟨89617, (-277522), (-129588), 217512⟩)⟩ .empty) ⟨(-228), 23434, (some ⟨91082, (-279061), (-133615), 222047⟩)⟩ (.node .empty ⟨(-226), 26025, (some ⟨93439, (-284763), (-138078), 229049⟩)⟩ .empty))
private theorem g1llrrlr_ok : g1llrrlr.pass checker1 = true := by decide +kernel
def g1llrrl : Staircase := .node g1llrrll ⟨(-234), 16316, (some ⟨85200, (-266712), (-121467), 204568⟩)⟩ g1llrrlr
private theorem g1llrrl_point : checker1 ⟨(-234), 16316, (some ⟨85200, (-266712), (-121467), 204568⟩)⟩ = true := by decide +kernel
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrrl_point,g1llrrll_ok⟩,g1llrrlr_ok⟩
def g1llrrrl : Staircase := (.node (.node (.node .empty ⟨(-222), 31563, (some ⟨97449, (-292348), (-147221), 241381⟩)⟩ .empty) ⟨(-220), 34525, (some ⟨100016, (-298492), (-152243), 249131⟩)⟩ .empty) ⟨(-218), 37623, (some ⟨102686, (-304883), (-157483), 257211⟩)⟩ (.node .empty ⟨(-216), 40863, (some ⟨104355, (-306676), (-162505), 262833⟩)⟩ .empty))
private theorem g1llrrrl_ok : g1llrrrl.pass checker1 = true := by decide +kernel
def g1llrrrr : Staircase := (.node (.node (.node .empty ⟨(-212), 47811, (some ⟨107724, (-310246), (-173077), 274590⟩)⟩ .empty) ⟨(-210), 51531, (some ⟨111005, (-316530), (-179422), 283251⟩)⟩ .empty) ⟨(-208), 55427, (some ⟨112758, (-318375), (-185220), 289659⟩)⟩ (.node .empty ⟨(-206), 59508, (some ⟨114520, (-320212), (-191225), 296267⟩)⟩ .empty))
private theorem g1llrrrr_ok : g1llrrrr.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := .node g1llrrrl ⟨(-214), 44256, (some ⟨106034, (-308464), (-167700), 268624⟩)⟩ g1llrrrr
private theorem g1llrrr_point : checker1 ⟨(-214), 44256, (some ⟨106034, (-308464), (-167700), 268624⟩)⟩ = true := by decide +kernel
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrrr_point,g1llrrrl_ok⟩,g1llrrrr_ok⟩
def g1llrr : Staircase := .node g1llrrl ⟨(-224), 28731, (some ⟨95887, (-290689), (-142731), 236340⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-224), 28731, (some ⟨95887, (-290689), (-142731), 236340⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-246), 4558, (some ⟨73218, (-238272), (-100376), 171132⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-246), 4558, (some ⟨73218, (-238272), (-100376), 171132⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-310), (-27152), (some ⟨33589, (-124021), (-41022), 59466⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-310), (-27152), (some ⟨33589, (-124021), (-41022), 59466⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrllll : Staircase := (.node (.node (.node .empty ⟨(-202), 68262, (some ⟨118444, (-323332), (-204135), 309667⟩)⟩ .empty) ⟨(-200), 72954, (some ⟨118775, (-319693), (-210078), 313610⟩)⟩ .empty) ⟨(-197), 80414, (some ⟨121382, (-322190), (-220497), 324803⟩)⟩ (.node (.node .empty ⟨(-194), 88413, (some ⟨122396, (-319002), (-230629), 333030⟩)⟩ .empty) ⟨(-191), 96987, (some ⟨123264, (-315554), (-241244), 341633⟩)⟩ .empty))
private theorem g1lrllll_ok : g1lrllll.pass checker1 = true := by decide +kernel
def g1lrlllr : Staircase := (.node (.node (.node .empty ⟨(-187), 109376, (some ⟨121583, (-300569), (-254678), 347177⟩)⟩ .empty) ⟨(-185), 116005, (some ⟨121235, (-295896), (-262064), 352164⟩)⟩ .empty) ⟨(-183), 122938, (some ⟨121102, (-290644), (-269875), 356941⟩)⟩ (.node .empty ⟨(-181), 130184, (some ⟨118670, (-280140), (-276534), 358567⟩)⟩ .empty))
private theorem g1lrlllr_ok : g1lrlllr.pass checker1 = true := by decide +kernel
def g1lrlll : Staircase := .node g1lrllll ⟨(-189), 103039, (some ⟨123196, (-311232), (-248278), 346390⟩)⟩ g1lrlllr
private theorem g1lrlll_point : checker1 ⟨(-189), 103039, (some ⟨123196, (-311232), (-248278), 346390⟩)⟩ = true := by decide +kernel
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlll_point,g1lrllll_ok⟩,g1lrlllr_ok⟩
def g1lrllrl : Staircase := (.node (.node (.node .empty ⟨(-177), 145655, (some ⟨111386, (-253589), (-289063), 358611⟩)⟩ .empty) ⟨(-175), 153895, (some ⟨106772, (-237456), (-295043), 356824⟩)⟩ .empty) ⟨(-173), 162480, (some ⟨101708, (-221909), (-300977), 355631⟩)⟩ (.node .empty ⟨(-171), 171414, (some ⟨94821, (-201537), (-305862), 351045⟩)⟩ .empty))
private theorem g1lrllrl_ok : g1lrllrl.pass checker1 = true := by decide +kernel
def g1lrllrr : Staircase := (.node (.node (.node .empty ⟨(-167), 190340, (some ⟨78730, (-159120), (-314607), 340722⟩)⟩ .empty) ⟨(-165), 200332, (some ⟨68147, (-133513), (-317369), 332146⟩)⟩ .empty) ⟨(-163), 210672, (some ⟨57706, (-110063), (-320404), 325077⟩)⟩ (.node .empty ⟨(-161), 221359, (some ⟨44809, (-82197), (-321631), 314265⟩)⟩ .empty))
private theorem g1lrllrr_ok : g1lrllrr.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := .node g1lrllrl ⟨(-169), 180701, (some ⟨87625, (-182207), (-310759), 347287⟩)⟩ g1lrllrr
private theorem g1lrllr_point : checker1 ⟨(-169), 180701, (some ⟨87625, (-182207), (-310759), 347287⟩)⟩ = true := by decide +kernel
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrllr_point,g1lrllrl_ok⟩,g1lrllrr_ok⟩
def g1lrll : Staircase := .node g1lrlll ⟨(-179), 137754, (some ⟨116065, (-269570), (-283346), 360347⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-179), 137754, (some ⟨116065, (-269570), (-283346), 360347⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrll : Staircase := (.node (.node (.node .empty ⟨(-157), 243759, (some ⟨18721, (-31810), (-324156), 295863⟩)⟩ .empty) ⟨(-155), 255488, (some ⟨7056, (-11449), (-326730), 290243⟩)⟩ .empty) ⟨(-153), 267645, (some ⟨0, 0, (-333483), 292513⟩)⟩ (.node (.node .empty ⟨(-152), 273939, (some ⟨0, 0, (-340108), 299138⟩)⟩ .empty) ⟨(-151), 280401, (some ⟨0, 0, (-346910), 305940⟩)⟩ .empty))
private theorem g1lrlrll_ok : g1lrlrll.pass checker1 = true := by decide +kernel
def g1lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-149), 293851, (some ⟨0, 0, (-361068), 320098⟩)⟩ .empty) ⟨(-148), 300851, (some ⟨0, 0, (-368436), 327466⟩)⟩ .empty) ⟨(-147), 308043, (some ⟨0, 0, (-376007), 335037⟩)⟩ (.node .empty ⟨(-146), 315433, (some ⟨0, 0, (-383786), 342816⟩)⟩ .empty))
private theorem g1lrlrlr_ok : g1lrlrlr.pass checker1 = true := by decide +kernel
def g1lrlrl : Staircase := .node g1lrlrll ⟨(-150), 287037, (some ⟨0, 0, (-353894), 312924⟩)⟩ g1lrlrlr
private theorem g1lrlrl_point : checker1 ⟨(-150), 287037, (some ⟨0, 0, (-353894), 312924⟩)⟩ = true := by decide +kernel
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlrl_point,g1lrlrll_ok⟩,g1lrlrlr_ok⟩
def g1lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-144), 330836, (some ⟨0, 0, (-400000), 359030⟩)⟩ .empty) ⟨(-143), 338865, (some ⟨0, 0, (-408450), 367480⟩)⟩ .empty) ⟨(-142), 347120, (some ⟨0, 0, (-417141), 376171⟩)⟩ (.node .empty ⟨(-141), 355612, (some ⟨0, 0, (-426079), 385109⟩)⟩ .empty))
private theorem g1lrlrrl_ok : g1lrlrrl.pass checker1 = true := by decide +kernel
def g1lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-139), 365738, (some ⟨(-375761), 181576, (-40970), 0⟩)⟩ .empty) ⟨(-138), 369179, (some ⟨(-379105), 181970, (-40970), 0⟩)⟩ .empty) ⟨(-137), 372638, (some ⟨(-382386), 181728, (-40970), 0⟩)⟩ (.node .empty ⟨(-136), 376112, (some ⟨(-385719), 182110, (-40970), 0⟩)⟩ .empty))
private theorem g1lrlrrr_ok : g1lrlrrr.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := .node g1lrlrrl ⟨(-140), 362314, (some ⟨(-372415), 181175, (-40970), 0⟩)⟩ g1lrlrrr
private theorem g1lrlrr_point : checker1 ⟨(-140), 362314, (some ⟨(-372415), 181175, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlrr_point,g1lrlrrl_ok⟩,g1lrlrrr_ok⟩
def g1lrlr : Staircase := .node g1lrlrl ⟨(-145), 323029, (some ⟨0, 0, (-391781), 350811⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-145), 323029, (some ⟨0, 0, (-391781), 350811⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-159), 232387, (some ⟨32781, (-58098), (-323668), 306180⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-159), 232387, (some ⟨32781, (-58098), (-323668), 306180⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrlll : Staircase := (.node (.node (.node .empty ⟨(-134), 383673, none⟩ .empty) ⟨(-133), 386652, none⟩ .empty) ⟨(-132), 389650, none⟩ (.node (.node .empty ⟨(-131), 392667, none⟩ .empty) ⟨(-130), 395703, none⟩ .empty))
private theorem g1lrrlll_ok : g1lrrlll.pass checker1 = true := by decide +kernel
def g1lrrllr : Staircase := (.node (.node (.node .empty ⟨(-128), 401830, none⟩ .empty) ⟨(-127), 404921, none⟩ .empty) ⟨(-126), 408031, none⟩ (.node .empty ⟨(-125), 411159, none⟩ .empty))
private theorem g1lrrllr_ok : g1lrrllr.pass checker1 = true := by decide +kernel
def g1lrrll : Staircase := .node g1lrrlll ⟨(-129), 398757, none⟩ g1lrrllr
private theorem g1lrrll_point : checker1 ⟨(-129), 398757, none⟩ = true := by decide +kernel
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrll_point,g1lrrlll_ok⟩,g1lrrllr_ok⟩
def g1lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-123), 417468, none⟩ .empty) ⟨(-122), 420649, none⟩ .empty) ⟨(-121), 423848, none⟩ (.node .empty ⟨(-120), 427065, none⟩ .empty))
private theorem g1lrrlrl_ok : g1lrrlrl.pass checker1 = true := by decide +kernel
def g1lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-118), 433549, none⟩ .empty) ⟨(-117), 436816, none⟩ .empty) ⟨(-116), 440100, none⟩ (.node .empty ⟨(-115), 443400, none⟩ .empty))
private theorem g1lrrlrr_ok : g1lrrlrr.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := .node g1lrrlrl ⟨(-119), 430298, none⟩ g1lrrlrr
private theorem g1lrrlr_point : checker1 ⟨(-119), 430298, none⟩ = true := by decide +kernel
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrlr_point,g1lrrlrl_ok⟩,g1lrrlrr_ok⟩
def g1lrrl : Staircase := .node g1lrrll ⟨(-124), 414304, none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-124), 414304, none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrll : Staircase := (.node (.node (.node .empty ⟨(-113), 450048, none⟩ .empty) ⟨(-112), 453395, none⟩ .empty) ⟨(-111), 455630, (some ⟨(-488270), 28385, 40970, 0⟩)⟩ (.node .empty ⟨(-110), 457948, (some ⟨(-488632), 25748, 40970, 0⟩)⟩ .empty))
private theorem g1lrrrll_ok : g1lrrrll.pass checker1 = true := by decide +kernel
def g1lrrrlr : Staircase := (.node (.node (.node .empty ⟨(-108), 462532, (some ⟨(-488136), 0, 45763, 4793⟩)⟩ .empty) ⟨(-107), 464565, (some ⟨(-484670), (-121168), 70681, 39809⟩)⟩ .empty) ⟨(-106), 466004, (some ⟨(-485119), (-121280), 70432, 39569⟩)⟩ (.node .empty ⟨(-105), 467085, (some ⟨(-479827), (-191839), 81242, 62249⟩)⟩ .empty))
private theorem g1lrrrlr_ok : g1lrrrlr.pass checker1 = true := by decide +kernel
def g1lrrrl : Staircase := .node g1lrrrll ⟨(-109), 460260, (some ⟨(-488930), 23106, 40970, 0⟩)⟩ g1lrrrlr
private theorem g1lrrrl_point : checker1 ⟨(-109), 460260, (some ⟨(-488930), 23106, 40970, 0⟩)⟩ = true := by decide +kernel
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrrl_point,g1lrrrll_ok⟩,g1lrrrlr_ok⟩
def g1lrrrrl : Staircase := (.node (.node (.node .empty ⟨(-103), 469045, (some ⟨(-476854), (-234543), 85637, 78543⟩)⟩ .empty) ⟨(-102), 469860, (some ⟨(-473429), (-257267), 86728, 87337⟩)⟩ .empty) ⟨(-101), 470586, (some ⟨(-471176), (-277388), 87765, 95867⟩)⟩ (.node .empty ⟨(-100), 471247, (some ⟨(-468998), (-295154), 88360, 103684⟩)⟩ .empty))
private theorem g1lrrrrl_ok : g1lrrrrl.pass checker1 = true := by decide +kernel
def g1lrrrrr : Staircase := (.node (.node (.node .empty ⟨(-98), 472383, (some ⟨(-463662), (-324509), 87995, 116770⟩)⟩ .empty) ⟨(-97), 472886, (some ⟨(-461761), (-337177), 87836, 122849⟩)⟩ .empty) ⟨(-96), 473351, (some ⟨(-459873), (-349076), 87530, 128696⟩)⟩ (.node .empty ⟨(-95), 473789, (some ⟨(-458174), (-359496), 87149, 133921⟩)⟩ .empty))
private theorem g1lrrrrr_ok : g1lrrrrr.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := .node g1lrrrrl ⟨(-99), 471835, (some ⟨(-465754), (-309954), 87982, 109965⟩)⟩ g1lrrrrr
private theorem g1lrrrr_point : checker1 ⟨(-99), 471835, (some ⟨(-465754), (-309954), 87982, 109965⟩)⟩ = true := by decide +kernel
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrrr_point,g1lrrrrl_ok⟩,g1lrrrrr_ok⟩
def g1lrrr : Staircase := .node g1lrrrl ⟨(-104), 468123, (some ⟨(-479190), (-207243), 83049, 67985⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-104), 468123, (some ⟨(-479190), (-207243), 83049, 67985⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-114), 446716, none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-114), 446716, none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-135), 379604, (some ⟨(-389051), 182487, (-40970), 0⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-135), 379604, (some ⟨(-389051), 182487, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-204), 63783, (some ⟨116292, (-322039), (-197447), 303084⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-204), 63783, (some ⟨116292, (-322039), (-197447), 303084⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlllll : Staircase := (.node (.node (.node .empty ⟨(-93), 474587, (some ⟨(-453603), (-377522), 85454, 142790⟩)⟩ .empty) ⟨(-92), 474953, (some ⟨(-452080), (-385887), 84890, 147206⟩)⟩ .empty) ⟨(-90), 475636, (some ⟨(-447851), (-400227), 82940, 154533⟩)⟩ (.node (.node .empty ⟨(-88), 476260, (some ⟨(-444996), (-414360), 81555, 162356⟩)⟩ .empty) ⟨(-86), 476840, (some ⟨(-442397), (-426841), 80166, 169418⟩)⟩ .empty))
private theorem g1rlllll_ok : g1rlllll.pass checker1 = true := by decide +kernel
def g1rllllr : Staircase := (.node (.node (.node .empty ⟨(-82), 477904, (some ⟨(-437785), (-448238), 77438, 181842⟩)⟩ .empty) ⟨(-80), 478398, (some ⟨(-434215), (-456772), 75284, 186571⟩)⟩ .empty) ⟨(-78), 478874, (some ⟨(-431988), (-466280), 73801, 192321⟩)⟩ (.node .empty ⟨(-76), 479335, (some ⟨(-430061), (-474603), 72475, 197386⟩)⟩ .empty))
private theorem g1rllllr_ok : g1rllllr.pass checker1 = true := by decide +kernel
def g1rllll : Staircase := .node g1rlllll ⟨(-84), 477386, (some ⟨(-440021), (-437988), 78799, 175840⟩)⟩ g1rllllr
private theorem g1rllll_point : checker1 ⟨(-84), 477386, (some ⟨(-440021), (-437988), 78799, 175840⟩)⟩ = true := by decide +kernel
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllll_point,g1rlllll_ok⟩,g1rllllr_ok⟩
def g1rlllrl : Staircase := (.node (.node (.node .empty ⟨(-72), 480226, (some ⟨(-424970), (-488854), 69068, 205863⟩)⟩ .empty) ⟨(-69), 480873, (some ⟨(-422113), (-500383), 66939, 213125⟩)⟩ .empty) ⟨(-66), 481514, (some ⟨(-419299), (-511530), 64778, 220239⟩)⟩ (.node .empty ⟨(-63), 482150, (some ⟨(-416572), (-522234), 62633, 227137⟩)⟩ .empty))
private theorem g1rlllrl_ok : g1rlllrl.pass checker1 = true := by decide +kernel
def g1rlllrr : Staircase := (.node (.node (.node .empty ⟨(-57), 483427, (some ⟨(-410183), (-540367), 57868, 238587⟩)⟩ .empty) ⟨(-54), 484075, (some ⟨(-406224), (-548527), 55018, 243664⟩)⟩ .empty) ⟨(-51), 484732, (some ⟨(-403454), (-558835), 52696, 250516⟩)⟩ (.node .empty ⟨(-48), 485404, (some ⟨(-400908), (-568620), 50558, 256969⟩)⟩ .empty))
private theorem g1rlllrr_ok : g1rlllrr.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := .node g1rlllrl ⟨(-60), 482787, (some ⟨(-412617), (-530705), 59836, 232334⟩)⟩ g1rlllrr
private theorem g1rlllr_point : checker1 ⟨(-60), 482787, (some ⟨(-412617), (-530705), 59836, 232334⟩)⟩ = true := by decide +kernel
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlllr_point,g1rlllrl_ok⟩,g1rlllrr_ok⟩
def g1rlll : Staircase := .node g1rllll ⟨(-74), 479785, (some ⟨(-427993), (-483164), 71006, 202684⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-74), 479785, (some ⟨(-427993), (-483164), 71006, 202684⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrll : Staircase := (.node (.node (.node .empty ⟨(-43), 486564, (some ⟨(-396757), (-584830), 47056, 267631⟩)⟩ .empty) ⟨(-41), 487043, (some ⟨(-393430), (-589938), 44663, 270840⟩)⟩ .empty) ⟨(-39), 487533, (some ⟨(-391858), (-596306), 43347, 274974⟩)⟩ (.node (.node .empty ⟨(-36), 488287, (some ⟨(-387773), (-604554), 40330, 280185⟩)⟩ .empty) ⟨(-33), 489070, (some ⟨(-384896), (-615341), 37843, 287394⟩)⟩ .empty))
private theorem g1rllrll_ok : g1rllrll.pass checker1 = true := by decide +kernel
def g1rllrlr : Staircase := (.node (.node (.node .empty ⟨(-27), 490732, (some ⟨(-377237), (-636116), 31655, 301196⟩)⟩ .empty) ⟨(-24), 491618, (some ⟨(-373795), (-648432), 28597, 309607⟩)⟩ .empty) ⟨(-21), 492545, (some ⟨(-369353), (-657908), 25294, 315585⟩)⟩ (.node .empty ⟨(-18), 493516, (some ⟨(-366097), (-670385), 22488, 323842⟩)⟩ .empty))
private theorem g1rllrlr_ok : g1rllrlr.pass checker1 = true := by decide +kernel
def g1rllrl : Staircase := .node g1rllrll ⟨(-30), 489883, (some ⟨(-381846), (-626619), 35180, 294988⟩)⟩ g1rllrlr
private theorem g1rllrl_point : checker1 ⟨(-30), 489883, (some ⟨(-381846), (-626619), 35180, 294988⟩)⟩ = true := by decide +kernel
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllrl_point,g1rllrll_ok⟩,g1rllrlr_ok⟩
def g1rllrrl : Staircase := (.node (.node (.node .empty ⟨(-12), 495616, (some ⟨(-357581), (-694839), 15645, 339846⟩)⟩ .empty) ⟨(-9), 496751, (some ⟨(-351588), (-707855), 10799, 348755⟩)⟩ .empty) ⟨(-6), 497955, (some ⟨(-348085), (-722267), 7918, 357950⟩)⟩ (.node .empty ⟨(-3), 499231, (some ⟨(-342232), (-735837), 3364, 366832⟩)⟩ .empty))
private theorem g1rllrrl_ok : g1rllrrl.pass checker1 = true := by decide +kernel
def g1rllrrr : Staircase := (.node (.node (.node .empty ⟨3, 502108, (some ⟨(-337791), (-769198), 0, 386615⟩)⟩ .empty) ⟨6, 503813, (some ⟨(-336551), (-783402), 0, 393219⟩)⟩ .empty) ⟨9, 505722, (some ⟨(-335994), (-802076), 0, 403144⟩)⟩ (.node .empty ⟨12, 507840, (some ⟨(-334859), (-819102), 0, 411341⟩)⟩ .empty))
private theorem g1rllrrr_ok : g1rllrrr.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := .node g1rllrrl ⟨0, 500591, (some ⟨(-337326), (-748478), 0, 374223⟩)⟩ g1rllrrr
private theorem g1rllrr_point : checker1 ⟨0, 500591, (some ⟨(-337326), (-748478), 0, 374223⟩)⟩ = true := by decide +kernel
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllrr_point,g1rllrrl_ok⟩,g1rllrrr_ok⟩
def g1rllr : Staircase := .node g1rllrl ⟨(-15), 494539, (some ⟨(-360627), (-682030), 18135, 331722⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-15), 494539, (some ⟨(-360627), (-682030), 18135, 331722⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-45), 486093, (some ⟨(-398212), (-578768), 48262, 263730⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-45), 486093, (some ⟨(-398212), (-578768), 48262, 263730⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrlll : Staircase := (.node (.node (.node .empty ⟨18, 512761, (some ⟨(-333129), (-859640), 0, 431876⟩)⟩ .empty) ⟨20, 514620, (some ⟨(-332278), (-872736), 0, 438044⟩)⟩ .empty) ⟨22, 516596, (some ⟨(-331600), (-887386), 0, 445284⟩)⟩ (.node (.node .empty ⟨24, 518691, (some ⟨(-331220), (-904462), 0, 454265⟩)⟩ .empty) ⟨26, 520914, (some ⟨(-330547), (-920378), 0, 462138⟩)⟩ .empty))
private theorem g1rlrlll_ok : g1rlrlll.pass checker1 = true := by decide +kernel
def g1rlrllr : Staircase := (.node (.node (.node .empty ⟨30, 525757, (some ⟨(-328870), (-951891), 0, 477084⟩)⟩ .empty) ⟨32, 528387, (some ⟨(-328040), (-968587), 0, 485014⟩)⟩ .empty) ⟨34, 531164, (some ⟨(-325112), (-981777), (-1211), 490607⟩)⟩ (.node .empty ⟨35, 532591, (some ⟨(-322003), (-993765), (-3693), 498330⟩)⟩ .empty))
private theorem g1rlrllr_ok : g1rlrllr.pass checker1 = true := by decide +kernel
def g1rlrll : Staircase := .node g1rlrlll ⟨28, 523268, (some ⟨(-329706), (-935828), 0, 469463⟩)⟩ g1rlrllr
private theorem g1rlrll_point : checker1 ⟨28, 523268, (some ⟨(-329706), (-935828), 0, 469463⟩)⟩ = true := by decide +kernel
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrll_point,g1rlrlll_ok⟩,g1rlrllr_ok⟩
def g1rlrlrl : Staircase := (.node (.node (.node .empty ⟨37, 535512, (some ⟨(-315003), (-1005502), (-7871), 503975⟩)⟩ .empty) ⟨38, 537006, (some ⟨(-313023), (-1016464), (-9279), 510302⟩)⟩ .empty) ⟨39, 538522, (some ⟨(-307880), (-1017505), (-12102), 509778⟩)⟩ (.node .empty ⟨40, 540060, (some ⟨(-305819), (-1028703), (-13560), 516232⟩)⟩ .empty))
private theorem g1rlrlrl_ok : g1rlrlrl.pass checker1 = true := by decide +kernel
def g1rlrlrr : Staircase := (.node (.node (.node .empty ⟨42, 543204, (some ⟨(-297089), (-1042767), (-19203), 524131⟩)⟩ .empty) ⟨43, 544811, (some ⟨(-293358), (-1049139), (-21407), 527259⟩)⟩ .empty) ⟨44, 546438, (some ⟨(-289590), (-1055570), (-23630), 530419⟩)⟩ (.node .empty ⟨45, 548091, (some ⟨(-285792), (-1062081), (-25864), 533629⟩)⟩ .empty))
private theorem g1rlrlrr_ok : g1rlrlrr.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := .node g1rlrlrl ⟨41, 541621, (some ⟨(-302171), (-1034929), (-15720), 519262⟩)⟩ g1rlrlrr
private theorem g1rlrlr_point : checker1 ⟨41, 541621, (some ⟨(-302171), (-1034929), (-15720), 519262⟩)⟩ = true := by decide +kernel
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrlr_point,g1rlrlrl_ok⟩,g1rlrlrr_ok⟩
def g1rlrl : Staircase := .node g1rlrll ⟨36, 534042, (some ⟨(-318520), (-999605), (-5774), 501137⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨36, 534042, (some ⟨(-318520), (-999605), (-5774), 501137⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrll : Staircase := (.node (.node (.node .empty ⟨47, 551467, (some ⟨(-276604), (-1076900), (-31774), 542061⟩)⟩ .empty) ⟨48, 553188, (some ⟨(-272680), (-1083621), (-34075), 545405⟩)⟩ .empty) ⟨49, 554936, (some ⟨(-268723), (-1090424), (-36388), 548800⟩)⟩ (.node .empty ⟨50, 556706, (some ⟨(-264727), (-1097287), (-38721), 552227⟩)⟩ .empty))
private theorem g1rlrrll_ok : g1rlrrll.pass checker1 = true := by decide +kernel
def g1rlrrlr : Staircase := (.node (.node (.node .empty ⟨52, 560323, (some ⟨(-256626), (-1111244), (-43434), 559220⟩)⟩ .empty) ⟨53, 562169, (some ⟨(-251130), (-1112484), (-46308), 558914⟩)⟩ .empty) ⟨54, 564041, (some ⟨(-247000), (-1119590), (-48692), 562492⟩)⟩ (.node .empty ⟨55, 565935, (some ⟨(-242827), (-1126759), (-51096), 566105⟩)⟩ .empty))
private theorem g1rlrrlr_ok : g1rlrrlr.pass checker1 = true := by decide +kernel
def g1rlrrl : Staircase := .node g1rlrrll ⟨51, 558503, (some ⟨(-259281), (-1098502), (-41589), 551894⟩)⟩ g1rlrrlr
private theorem g1rlrrl_point : checker1 ⟨51, 558503, (some ⟨(-259281), (-1098502), (-41589), 551894⟩)⟩ = true := by decide +kernel
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrrl_point,g1rlrrll_ok⟩,g1rlrrlr_ok⟩
def g1rlrrrl : Staircase := (.node (.node (.node .empty ⟨57, 569803, (some ⟨(-232688), (-1143027), (-57544), 575571⟩)⟩ .empty) ⟨58, 571773, (some ⟨(-227076), (-1144311), (-60422), 575340⟩)⟩ .empty) ⟨59, 573771, (some ⟨(-222741), (-1151738), (-62900), 579126⟩)⟩ (.node .empty ⟨60, 575794, (some ⟨(-218361), (-1159230), (-65400), 582946⟩)⟩ .empty))
private theorem g1rlrrrl_ok : g1rlrrrl.pass checker1 = true := by decide +kernel
def g1rlrrrr : Staircase := (.node (.node (.node .empty ⟨62, 579915, (some ⟨(-205276), (-1163539), (-72780), 584754⟩)⟩ .empty) ⟨63, 582014, (some ⟨(-200782), (-1171151), (-75324), 588671⟩)⟩ .empty) ⟨64, 584138, (some ⟨(-196243), (-1178828), (-77890), 592625⟩)⟩ (.node .empty ⟨65, 586289, (some ⟨(-190508), (-1180141), (-80739), 592499⟩)⟩ .empty))
private theorem g1rlrrrr_ok : g1rlrrrr.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := .node g1rlrrrl ⟨61, 577841, (some ⟨(-210954), (-1162242), (-69921), 584918⟩)⟩ g1rlrrrr
private theorem g1rlrrr_point : checker1 ⟨61, 577841, (some ⟨(-210954), (-1162242), (-69921), 584918⟩)⟩ = true := by decide +kernel
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrrr_point,g1rlrrrl_ok⟩,g1rlrrrr_ok⟩
def g1rlrr : Staircase := .node g1rlrrl ⟨56, 567858, (some ⟨(-235628), (-1129695), (-55519), 567912⟩)⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨56, 567858, (some ⟨(-235628), (-1129695), (-55519), 567912⟩)⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨46, 549767, (some ⟨(-281956), (-1068651), (-28117), 536871⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨46, 549767, (some ⟨(-281956), (-1068651), (-28117), 536871⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨15, 510182, (some ⟨(-334408), (-840959), 0, 423086⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨15, 510182, (some ⟨(-334408), (-840959), 0, 423086⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrllll : Staircase := (.node (.node (.node .empty ⟨67, 590668, (some ⟨(-180137), (-1189237), (-86162), 596420⟩)⟩ .empty) ⟨68, 592898, (some ⟨(-174372), (-1190551), (-88979), 596336⟩)⟩ .empty) ⟨69, 595150, (some ⟨(-169660), (-1198413), (-91600), 600413⟩)⟩ (.node (.node .empty ⟨70, 597430, (some ⟨(-163867), (-1199731), (-94404), 600354⟩)⟩ .empty) ⟨71, 599735, (some ⟨(-158073), (-1201044), (-97190), 600310⟩)⟩ .empty))
private theorem g1rrllll_ok : g1rrllll.pass checker1 = true := by decide +kernel
def g1rrlllr : Staircase := (.node (.node (.node .empty ⟨73, 604415, (some ⟨(-144554), (-1205406), (-104560), 602601⟩)⟩ .empty) ⟨74, 606793, (some ⟨(-138746), (-1206701), (-107306), 602607⟩)⟩ .empty) ⟨75, 609195, (some ⟨(-132938), (-1207992), (-110035), 602625⟩)⟩ (.node .empty ⟨76, 611620, (some ⟨(-127129), (-1209277), (-112748), 602657⟩)⟩ .empty))
private theorem g1rrlllr_ok : g1rrlllr.pass checker1 = true := by decide +kernel
def g1rrlll : Staircase := .node g1rrllll ⟨72, 602062, (some ⟨(-152278), (-1202351), (-99958), 600281⟩)⟩ g1rrlllr
private theorem g1rrlll_point : checker1 ⟨72, 602062, (some ⟨(-152278), (-1202351), (-99958), 600281⟩)⟩ = true := by decide +kernel
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlll_point,g1rrllll_ok⟩,g1rrlllr_ok⟩
def g1rrllrl : Staircase := (.node (.node (.node .empty ⟨78, 616539, (some ⟨(-115509), (-1211830), (-118125), 602758⟩)⟩ .empty) ⟨79, 619034, (some ⟨(-107705), (-1214837), (-122713), 605215⟩)⟩ .empty) ⟨80, 621547, (some ⟨(-101882), (-1216098), (-125373), 605304⟩)⟩ (.node .empty ⟨81, 624083, (some ⟨(-95361), (-1210619), (-127917), 601276⟩)⟩ .empty))
private theorem g1rrllrl_ok : g1rrllrl.pass checker1 = true := by decide +kernel
def g1rrllrr : Staircase := (.node (.node (.node .empty ⟨83, 629215, (some ⟨(-83134), (-1206373), (-132978), 597424⟩)⟩ .empty) ⟨84, 631809, (some ⟨(-77366), (-1207585), (-135538), 597563⟩)⟩ .empty) ⟨85, 634422, (some ⟨(-71026), (-1202126), (-137897), 593673⟩)⟩ (.node .empty ⟨86, 637053, (some ⟨(-64746), (-1196683), (-140203), 589829⟩)⟩ .empty))
private theorem g1rrllrr_ok : g1rrllrr.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := .node g1rrllrl ⟨82, 626639, (some ⟨(-89566), (-1211855), (-130526), 601390⟩)⟩ g1rrllrr
private theorem g1rrllr_point : checker1 ⟨82, 626639, (some ⟨(-89566), (-1211855), (-130526), 601390⟩)⟩ = true := by decide +kernel
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrllr_point,g1rrllrl_ok⟩,g1rrllrr_ok⟩
def g1rrll : Staircase := .node g1rrlll ⟨77, 614069, (some ⟨(-121319), (-1210556), (-115445), 602701⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨77, 614069, (some ⟨(-121319), (-1210556), (-115445), 602701⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrll : Staircase := (.node (.node (.node .empty ⟨88, 642360, (some ⟨(-52370), (-1185895), (-144653), 582305⟩)⟩ .empty) ⟨89, 645037, (some ⟨(-46273), (-1180549), (-146800), 578622⟩)⟩ .empty) ⟨90, 647726, (some ⟨(-40235), (-1175219), (-148898), 574980⟩)⟩ (.node (.node .empty ⟨91, 650425, (some ⟨(-34256), (-1169929), (-150947), 571395⟩)⟩ .empty) ⟨92, 653134, (some ⟨(-26299), (-1166268), (-154930), 570226⟩)⟩ .empty))
private theorem g1rrlrll_ok : g1rrlrll.pass checker1 = true := by decide +kernel
def g1rrlrlr : Staircase := (.node (.node (.node .empty ⟨94, 658575, (some ⟨(-14095), (-1143395), (-158054), 555945⟩)⟩ .empty) ⟨95, 661306, (some ⟨(-8172), (-1132205), (-159501), 549025⟩)⟩ .empty) ⟨96, 664041, (some ⟨(-2365), (-1121176), (-160875), 542246⟩)⟩ (.node .empty ⟨97, 666778, (some ⟨3329, (-1110306), (-162179), 535605⟩)⟩ .empty))
private theorem g1rrlrlr_ok : g1rrlrlr.pass checker1 = true := by decide +kernel
def g1rrlrl : Staircase := .node g1rrlrll ⟨93, 655851, (some ⟨(-20136), (-1154748), (-156531), 563010⟩)⟩ g1rrlrlr
private theorem g1rrlrl_point : checker1 ⟨93, 655851, (some ⟨(-20136), (-1154748), (-156531), 563010⟩)⟩ = true := by decide +kernel
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlrl_point,g1rrlrll_ok⟩,g1rrlrlr_ok⟩
def g1rrlrrl : Staircase := (.node (.node (.node .empty ⟨99, 672244, (some ⟨16343, (-1090485), (-166499), 524969⟩)⟩ .empty) ⟨100, 674973, (some ⟨21774, (-1074457), (-167138), 515455⟩)⟩ .empty) ⟨101, 677698, (some ⟨27046, (-1058776), (-167697), 506199⟩)⟩ (.node .empty ⟨102, 680415, (some ⟨32146, (-1048794), (-168659), 500282⟩)⟩ .empty))
private theorem g1rrlrrl_ok : g1rrlrrl.pass checker1 = true := by decide +kernel
def g1rrlrrr : Staircase := (.node (.node (.node .empty ⟨104, 685806, (some ⟨41958, (-1013788), (-168938), 479937⟩)⟩ .empty) ⟨105, 688479, (some ⟨46587, (-994477), (-168722), 468821⟩)⟩ .empty) ⟨106, 691139, (some ⟨51035, (-975726), (-168439), 458087⟩)⟩ (.node .empty ⟨107, 693771, (some ⟨55311, (-957514), (-168092), 447718⟩)⟩ .empty))
private theorem g1rrlrrr_ok : g1rrlrrr.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := .node g1rrlrrl ⟨103, 683114, (some ⟨37133, (-1028452), (-168592), 488450⟩)⟩ g1rrlrrr
private theorem g1rrlrr_point : checker1 ⟨103, 683114, (some ⟨37133, (-1028452), (-168592), 488450⟩)⟩ = true := by decide +kernel
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlrr_point,g1rrlrrl_ok⟩,g1rrlrrr_ok⟩
def g1rrlr : Staircase := .node g1rrlrl ⟨98, 669514, (some ⟨10879, (-1101070), (-165338), 531365⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨98, 669514, (some ⟨10879, (-1101070), (-165338), 531365⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨87, 639700, (some ⟨(-58528), (-1191281), (-142453), 586045⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨87, 639700, (some ⟨(-58528), (-1191281), (-142453), 586045⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrlll : Staircase := (.node (.node (.node .empty ⟨109, 698967, (some ⟨63093, (-913902), (-166223), 423106⟩)⟩ .empty) ⟨110, 701524, (some ⟨66701, (-893234), (-165215), 411538⟩)⟩ .empty) ⟨111, 704047, (some ⟨71603, (-870347), (-165291), 400034⟩)⟩ (.node (.node .empty ⟨112, 706528, (some ⟨74630, (-847323), (-163679), 387258⟩)⟩ .empty) ⟨113, 708978, (some ⟨77269, (-821554), (-161556), 373028⟩)⟩ .empty))
private theorem g1rrrlll_ok : g1rrrlll.pass checker1 = true := by decide +kernel
def g1rrrllr : Staircase := (.node (.node (.node .empty ⟨115, 713743, (some ⟨81760, (-770194), (-156836), 344896⟩)⟩ .empty) ⟨116, 716053, (some ⟨83624, (-744783), (-154269), 331089⟩)⟩ .empty) ⟨117, 718310, (some ⟨86469, (-718513), (-152657), 317958⟩)⟩ (.node .empty ⟨118, 720513, (some ⟨87725, (-692858), (-149686), 304132⟩)⟩ .empty))
private theorem g1rrrllr_ok : g1rrrllr.pass checker1 = true := by decide +kernel
def g1rrrll : Staircase := .node g1rrrlll ⟨114, 711380, (some ⟨79716, (-796974), (-159430), 359532⟩)⟩ g1rrrllr
private theorem g1rrrll_point : checker1 ⟨114, 711380, (some ⟨79716, (-796974), (-159430), 359532⟩)⟩ = true := by decide +kernel
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrll_point,g1rrrlll_ok⟩,g1rrrllr_ok⟩
def g1rrrlrl : Staircase := (.node (.node (.node .empty ⟨120, 724754, (some ⟨88823, (-635676), (-142281), 273520⟩)⟩ .empty) ⟨121, 726770, (some ⟨88941, (-607484), (-138363), 258552⟩)⟩ .empty) ⟨122, 728716, (some ⟨88474, (-576929), (-133841), 242403⟩)⟩ (.node .empty ⟨123, 730598, (some ⟨87698, (-546739), (-129175), 226539⟩)⟩ .empty))
private theorem g1rrrlrl_ok : g1rrrlrl.pass checker1 = true := by decide +kernel
def g1rrrlrr : Staircase := (.node (.node (.node .empty ⟨125, 734140, (some ⟨85122, (-486665), (-119272), 195243⟩)⟩ .empty) ⟨126, 735794, (some ⟨83404, (-457403), (-114155), 180134⟩)⟩ .empty) ⟨127, 737374, (some ⟨81973, (-427190), (-109408), 165320⟩)⟩ (.node .empty ⟨128, 738854, (some ⟨79347, (-397181), (-103656), 149961⟩)⟩ .empty))
private theorem g1rrrlrr_ok : g1rrrlrr.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := .node g1rrrlrl ⟨124, 732407, (some ⟨86644, (-517132), (-124409), 211073⟩)⟩ g1rrrlrr
private theorem g1rrrlr_point : checker1 ⟨124, 732407, (some ⟨86644, (-517132), (-124409), 211073⟩)⟩ = true := by decide +kernel
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrlr_point,g1rrrlrl_ok⟩,g1rrrlrr_ok⟩
def g1rrrl : Staircase := .node g1rrrll ⟨119, 722658, (some ⟨88342, (-663315), (-145924), 288270⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨119, 722658, (some ⟨88342, (-663315), (-145924), 288270⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrll : Staircase := (.node (.node (.node .empty ⟨130, 741577, (some ⟨73172, (-338561), (-91781), 120242⟩)⟩ .empty) ⟨131, 742798, (some ⟨69483, (-309198), (-85487), 105499⟩)⟩ .empty) ⟨132, 743953, (some ⟨65996, (-280313), (-79582), 91578⟩)⟩ (.node .empty ⟨133, 744977, (some ⟨61798, (-252769), (-73195), 77904⟩)⟩ .empty))
private theorem g1rrrrll_ok : g1rrrrll.pass checker1 = true := by decide +kernel
def g1rrrrlr : Staircase := (.node (.node (.node .empty ⟨135, 746790, (some ⟨52361, (-198543), (-59925), 51280⟩)⟩ .empty) ⟨136, 747591, (some ⟨52484, (-194534), (-59089), 49448⟩)⟩ .empty) ⟨137, 748396, (some ⟨53722, (-195356), (-59523), 49994⟩)⟩ (.node .empty ⟨138, 749207, (some ⟨54968, (-196183), (-59961), 50543⟩)⟩ .empty))
private theorem g1rrrrlr_ok : g1rrrrlr.pass checker1 = true := by decide +kernel
def g1rrrrl : Staircase := .node g1rrrrll ⟨134, 745930, (some ⟨57174, (-225134), (-66549), 64283⟩)⟩ g1rrrrlr
private theorem g1rrrrl_point : checker1 ⟨134, 745930, (some ⟨57174, (-225134), (-66549), 64283⟩)⟩ = true := by decide +kernel
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrrl_point,g1rrrrll_ok⟩,g1rrrrlr_ok⟩
def g1rrrrrl : Staircase := (.node (.node (.node .empty ⟨140, 750838, (some ⟨25488, (-87173), (-26972), 0⟩)⟩ .empty) ⟨141, 751198, (some ⟨25949, (-86676), (-27065), 1⟩)⟩ .empty) ⟨142, 751554, (some ⟨26454, (-85833), (-27216), 1⟩)⟩ (.node .empty ⟨143, 751905, (some ⟨26896, (-85334), (-27308), 0⟩)⟩ .empty))
private theorem g1rrrrrl_ok : g1rrrrrl.pass checker1 = true := by decide +kernel
def g1rrrrrr : Staircase := (.node (.node (.node .empty ⟨145, 752592, (some ⟨27797, (-83995), (-27550), 1⟩)⟩ .empty) ⟨146, 752930, (some ⟨28213, (-83497), (-27642), 1⟩)⟩ .empty) ⟨148, 753591, (some ⟨29052, (-82160), (-27882), 1⟩)⟩ (.node .empty ⟨150, 754235, (some ⟨29824, (-81171), (-28063), 1⟩)⟩ .empty))
private theorem g1rrrrrr_ok : g1rrrrrr.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := .node g1rrrrrl ⟨144, 752251, (some ⟨27330, (-84837), (-27400), 1⟩)⟩ g1rrrrrr
private theorem g1rrrrr_point : checker1 ⟨144, 752251, (some ⟨27330, (-84837), (-27400), 1⟩)⟩ = true := by decide +kernel
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrrr_point,g1rrrrrl_ok⟩,g1rrrrrr_ok⟩
def g1rrrr : Staircase := .node g1rrrrl ⟨139, 750021, (some ⟨56629, (-197169), (-60819), 51531⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨139, 750021, (some ⟨56629, (-197169), (-60819), 51531⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨129, 740257, (some ⟨76504, (-368176), (-97897), 135212⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨129, 740257, (some ⟨76504, (-368176), (-97897), 135212⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨108, 696382, (some ⟨59300, (-935311), (-167184), 435154⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨108, 696382, (some ⟨59300, (-935311), (-167184), 435154⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨66, 588466, (some ⟨(-184773), (-1181450), (-83569), 592390⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨66, 588466, (some ⟨(-184773), (-1181450), (-83569), 592390⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-94), 474200, (some ⟨(-455199), (-368512), 85981, 138109⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-94), 474200, (some ⟨(-455199), (-368512), 85981, 138109⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 11 c d
def g2llllll : Staircase := (.node (.node (.node .empty ⟨(-824), (-87884), (some ⟨3392, (-19936), (-3537), (-26930)⟩)⟩ .empty) ⟨(-697), (-87584), (some ⟨3429, (-19263), (-3652), (-27205)⟩)⟩ (.node .empty ⟨(-606), (-86953), (some ⟨3136, (-19627), (-3965), (-26615)⟩)⟩ .empty)) ⟨(-565), (-85865), (some ⟨4058, (-26727), (-5452), (-21318)⟩)⟩ (.node (.node .empty ⟨(-544), (-85477), (some ⟨4787, (-32498), (-6495), (-17221)⟩)⟩ .empty) ⟨(-532), (-85023), (some ⟨5268, (-32441), (-7654), (-16210)⟩)⟩ .empty))
private theorem g2llllll_ok : g2llllll.pass checker2 = true := by decide +kernel
def g2lllllr : Staircase := (.node (.node (.node .empty ⟨(-514), (-83985), (some ⟨5760, (-33524), (-9472), (-13897)⟩)⟩ .empty) ⟨(-508), (-83528), (some ⟨5914, (-35828), (-9960), (-12141)⟩)⟩ (.node .empty ⟨(-503), (-83120), (some ⟨6046, (-36856), (-10498), (-11052)⟩)⟩ .empty)) ⟨(-496), (-82492), (some ⟨6254, (-38989), (-11253), (-9139)⟩)⟩ (.node (.node .empty ⟨(-489), (-81812), (some ⟨6486, (-42302), (-11988), (-6583)⟩)⟩ .empty) ⟨(-484), (-81272), (some ⟨6671, (-45318), (-12520), (-4388)⟩)⟩ .empty))
private theorem g2lllllr_ok : g2lllllr.pass checker2 = true := by decide +kernel
def g2lllll : Staircase := .node g2llllll ⟨(-521), (-84380), (some ⟨5595, (-31742), (-8874), (-15464)⟩)⟩ g2lllllr
private theorem g2lllll_point : checker2 ⟨(-521), (-84380), (some ⟨5595, (-31742), (-8874), (-15464)⟩)⟩ = true := by decide +kernel
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllll_point,g2llllll_ok⟩,g2lllllr_ok⟩
def g2llllrl : Staircase := (.node (.node (.node .empty ⟨(-475), (-80301), (some ⟨7012, (-48217), (-13842), (-1507)⟩)⟩ .empty) ⟨(-471), (-79875), (some ⟨7166, (-49125), (-14520), (-351)⟩)⟩ (.node .empty ⟨(-467), (-79341), (some ⟨7668, (-48699), (-15581), 0⟩)⟩ .empty)) ⟨(-464), (-78896), (some ⟨7702, (-47480), (-16269), 0⟩)⟩ (.node (.node .empty ⟨(-461), (-78372), (some ⟨8017, (-46521), (-17133), 0⟩)⟩ .empty) ⟨(-458), (-77828), (some ⟨8138, (-45363), (-17922), 0⟩)⟩ .empty))
private theorem g2llllrl_ok : g2llllrl.pass checker2 = true := by decide +kernel
def g2llllrr : Staircase := (.node (.node (.node .empty ⟨(-452), (-76623), (some ⟨8418, (-43030), (-19599), 0⟩)⟩ .empty) ⟨(-449), (-75943), (some ⟨8518, (-43130), (-20329), 707⟩)⟩ (.node .empty ⟨(-446), (-75257), (some ⟨8563, (-43445), (-21035), 1573⟩)⟩ .empty)) ⟨(-443), (-74556), (some ⟨8749, (-44929), (-21739), 3035⟩)⟩ (.node (.node .empty ⟨(-439), (-73556), (some ⟨8824, (-45437), (-22765), 4318⟩)⟩ .empty) ⟨(-435), (-72504), (some ⟨9019, (-46393), (-23879), 5844⟩)⟩ .empty))
private theorem g2llllrr_ok : g2llllrr.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := .node g2llllrl ⟨(-455), (-77247), (some ⟨8221, (-44158), (-18718), 0⟩)⟩ g2llllrr
private theorem g2llllr_point : checker2 ⟨(-455), (-77247), (some ⟨8221, (-44158), (-18718), 0⟩)⟩ = true := by decide +kernel
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llllr_point,g2llllrl_ok⟩,g2llllrr_ok⟩
def g2llll : Staircase := .node g2lllll ⟨(-479), (-80725), (some ⟨6849, (-46496), (-13268), (-3016)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-479), (-80725), (some ⟨6849, (-46496), (-13268), (-3016)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrll : Staircase := (.node (.node (.node .empty ⟨(-427), (-70203), (some ⟨9387, (-49336), (-26195), 9659⟩)⟩ .empty) ⟨(-422), (-68609), (some ⟨9845, (-52786), (-27780), 12997⟩)⟩ (.node .empty ⟨(-417), (-66893), (some ⟨10036, (-54398), (-29502), 15541⟩)⟩ .empty)) ⟨(-412), (-65093), (some ⟨10156, (-55606), (-31350), 18011⟩)⟩ (.node (.node .empty ⟨(-407), (-63032), (some ⟨10302, (-57105), (-33335), 20769⟩)⟩ .empty) ⟨(-402), (-60683), (some ⟨10231, (-57399), (-35447), 23053⟩)⟩ .empty))
private theorem g2lllrll_ok : g2lllrll.pass checker2 = true := by decide +kernel
def g2lllrlr : Staircase := (.node (.node (.node .empty ⟨(-392), (-55644), (some ⟨10589, (-60604), (-40274), 29445⟩)⟩ .empty) ⟨(-387), (-52851), (some ⟨11031, (-63279), (-43078), 33461⟩)⟩ (.node .empty ⟨(-382), (-49818), (some ⟨11229, (-64197), (-46080), 36726⟩)⟩ .empty)) ⟨(-377), (-46513), (some ⟨10870, (-65972), (-48946), 40927⟩)⟩ (.node (.node .empty ⟨(-373), (-43658), (some ⟨11063, (-67670), (-51705), 44465⟩)⟩ .empty) ⟨(-369), (-40671), (some ⟨11050, (-67186), (-54653), 46881⟩)⟩ .empty))
private theorem g2lllrlr_ok : g2lllrlr.pass checker2 = true := by decide +kernel
def g2lllrl : Staircase := .node g2lllrll ⟨(-397), (-58216), (some ⟨10819, (-59884), (-37944), 26524⟩)⟩ g2lllrlr
private theorem g2lllrl_point : checker2 ⟨(-397), (-58216), (some ⟨10819, (-59884), (-37944), 26524⟩)⟩ = true := by decide +kernel
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrl_point,g2lllrll_ok⟩,g2lllrlr_ok⟩
def g2lllrrl : Staircase := (.node (.node (.node .empty ⟨(-363), (-35917), (some ⟨10444, (-66828), (-59070), 51229⟩)⟩ .empty) ⟨(-360), (-33402), (some ⟨10414, (-66154), (-61640), 53149⟩)⟩ (.node .empty ⟨(-357), (-30731), (some ⟨9023, (-65200), (-63537), 55405⟩)⟩ .empty)) ⟨(-354), (-27796), (some ⟨9058, (-63899), (-66433), 57099⟩)⟩ (.node (.node .empty ⟨(-351), (-24674), (some ⟨8729, (-63671), (-69204), 59722⟩)⟩ .empty) ⟨(-348), (-21431), (some ⟨7482, (-60864), (-71667), 61017⟩)⟩ .empty))
private theorem g2lllrrl_ok : g2lllrrl.pass checker2 = true := by decide +kernel
def g2lllrrr : Staircase := (.node (.node (.node .empty ⟨(-342), (-14386), (some ⟨5378, (-57681), (-77199), 65430⟩)⟩ .empty) ⟨(-339), (-10564), (some ⟨4582, (-54928), (-80393), 66970⟩)⟩ .empty) ⟨(-336), (-6537), (some ⟨3234, (-54762), (-83374), 70564⟩)⟩ (.node (.node .empty ⟨(-333), (-2349), (some ⟨1028, (-49255), (-86115), 70794⟩)⟩ .empty) ⟨(-330), 2064, (some ⟨(-1185), (-43174), (-89022), 70699⟩)⟩ .empty))
private theorem g2lllrrr_ok : g2lllrrr.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := .node g2lllrrl ⟨(-345), (-17980), (some ⟨6641, (-60218), (-74451), 63741⟩)⟩ g2lllrrr
private theorem g2lllrr_point : checker2 ⟨(-345), (-17980), (some ⟨6641, (-60218), (-74451), 63741⟩)⟩ = true := by decide +kernel
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllrr_point,g2lllrrl_ok⟩,g2lllrrr_ok⟩
def g2lllr : Staircase := .node g2lllrl ⟨(-366), (-38339), (some ⟨10965, (-67202), (-56923), 49062⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-366), (-38339), (some ⟨10965, (-67202), (-56923), 49062⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-431), (-71384), (some ⟨9267, (-48330), (-24997), 7948⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-431), (-71384), (some ⟨9267, (-48330), (-24997), 7948⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrlll : Staircase := (.node (.node (.node .empty ⟨(-325), 9979, (some ⟨(-4357), (-37169), (-94546), 73625⟩)⟩ .empty) ⟨(-323), 13317, (some ⟨(-6551), (-33731), (-96342), 74336⟩)⟩ (.node .empty ⟨(-321), 16769, (some ⟨(-8616), (-29944), (-98305), 74812⟩)⟩ .empty)) ⟨(-319), 20336, (some ⟨(-10457), (-25606), (-100496), 74889⟩)⟩ (.node (.node .empty ⟨(-317), 24025, (some ⟨(-12407), (-21289), (-102706), 75053⟩)⟩ .empty) ⟨(-315), 27794, (some ⟨(-15914), (-13958), (-103961), 73218⟩)⟩ .empty))
private theorem g2llrlll_ok : g2llrlll.pass checker2 = true := by decide +kernel
def g2llrllr : Staircase := (.node (.node (.node .empty ⟨(-311), 35725, (some ⟨(-22032), (-2094), (-107298), 71528⟩)⟩ .empty) ⟨(-309), 39904, (some ⟨(-24688), 1843, (-109407), 72234⟩)⟩ (.node .empty ⟨(-307), 44192, (some ⟨(-27742), 7381, (-111303), 71770⟩)⟩ .empty)) ⟨(-305), 48646, (some ⟨(-30242), 11104, (-113733), 72763⟩)⟩ (.node (.node .empty ⟨(-303), 53305, (some ⟨(-32103), 12301, (-116827), 75857⟩)⟩ .empty) ⟨(-301), 58186, (some ⟨(-33039), 12542, (-120780), 79810⟩)⟩ .empty))
private theorem g2llrllr_ok : g2llrllr.pass checker2 = true := by decide +kernel
def g2llrll : Staircase := .node g2llrlll ⟨(-313), 31724, (some ⟨(-18180), (-9971), (-106144), 73756⟩)⟩ g2llrllr
private theorem g2llrll_point : checker2 ⟨(-313), 31724, (some ⟨(-18180), (-9971), (-106144), 73756⟩)⟩ = true := by decide +kernel
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrll_point,g2llrlll_ok⟩,g2llrllr_ok⟩
def g2llrlrl : Staircase := (.node (.node (.node .empty ⟨(-297), 68545, (some ⟨(-36212), 14292, (-128278), 87308⟩)⟩ .empty) ⟨(-295), 74048, (some ⟨(-37794), 15114, (-132358), 91388⟩)⟩ (.node .empty ⟨(-293), 79746, (some ⟨(-39613), 16174, (-136457), 95487⟩)⟩ .empty)) ⟨(-291), 85651, (some ⟨(-41210), 16957, (-140978), 100008⟩)⟩ (.node (.node .empty ⟨(-289), 91781, (some ⟨(-43466), 18464, (-145156), 104186⟩)⟩ .empty) ⟨(-287), 98141, (some ⟨(-45669), 19873, (-149631), 108661⟩)⟩ .empty))
private theorem g2llrlrl_ok : g2llrlrl.pass checker2 = true := by decide +kernel
def g2llrlrr : Staircase := (.node (.node (.node .empty ⟨(-285), 104710, (some ⟨(-47412), 20685, (-154808), 113838⟩)⟩ .empty) ⟨(-284), 108130, (some ⟨(-48819), 21740, (-156984), 116014⟩)⟩ (.node .empty ⟨(-283), 111584, (some ⟨(-49903), 22375, (-159549), 118579⟩)⟩ .empty)) ⟨(-282), 114369, (some ⟨(-64939), 29779, (-147418), 106448⟩)⟩ (.node (.node .empty ⟨(-281), 117206, (some ⟨(-168901), 80154, (-40970), 0⟩)⟩ .empty) ⟨(-280), 119211, (some ⟨(-170843), 80555, (-40970), 0⟩)⟩ .empty))
private theorem g2llrlrr_ok : g2llrlrr.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := .node g2llrlrl ⟨(-286), 101399, (some ⟨(-46561), 20313, (-152163), 111193⟩)⟩ g2llrlrr
private theorem g2llrlr_point : checker2 ⟨(-286), 101399, (some ⟨(-46561), 20313, (-152163), 111193⟩)⟩ = true := by decide +kernel
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrlr_point,g2llrlrl_ok⟩,g2llrlrr_ok⟩
def g2llrl : Staircase := .node g2llrll ⟨(-299), 63273, (some ⟨(-34315), 13105, (-124673), 83703⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-299), 63273, (some ⟨(-34315), 13105, (-124673), 83703⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrll : Staircase := (.node (.node (.node .empty ⟨(-278), 123246, (some ⟨(-174725), 81339, (-40970), 0⟩)⟩ .empty) ⟨(-277), 125273, (some ⟨(-176664), 81722, (-40970), 0⟩)⟩ (.node .empty ⟨(-276), 127308, (some ⟨(-178602), 82100, (-40970), 0⟩)⟩ .empty)) ⟨(-275), 129351, (some ⟨(-180539), 82472, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-274), 131400, (some ⟨(-182474), 82839, (-40970), 0⟩)⟩ .empty) ⟨(-273), 133489, (some ⟨(-196831), 88956, (-26087), (-14883)⟩)⟩ .empty))
private theorem g2llrrll_ok : g2llrrll.pass checker2 = true := by decide +kernel
def g2llrrlr : Staircase := (.node (.node (.node .empty ⟨(-271), 137295, (some ⟨(-201724), 92366, (-24881), (-16089)⟩)⟩ .empty) ⟨(-270), 139200, (some ⟨(-203483), 92586, (-24880), (-16090)⟩)⟩ (.node .empty ⟨(-269), 141104, (some ⟨(-205486), 93411, (-24697), (-16273)⟩)⟩ .empty)) ⟨(-268), 143015, (some ⟨(-207561), 94305, (-24447), (-16523)⟩)⟩ (.node (.node .empty ⟨(-267), 144930, (some ⟨(-209497), 94868, (-24315), (-16655)⟩)⟩ .empty) ⟨(-266), 146318, (some ⟨(-227824), 102694, (-4482), (-36488)⟩)⟩ .empty))
private theorem g2llrrlr_ok : g2llrrlr.pass checker2 = true := by decide +kernel
def g2llrrl : Staircase := .node g2llrrll ⟨(-272), 135390, (some ⟨(-198496), 89155, (-26169), (-14801)⟩)⟩ g2llrrlr
private theorem g2llrrl_point : checker2 ⟨(-272), 135390, (some ⟨(-198496), 89155, (-26169), (-14801)⟩)⟩ = true := by decide +kernel
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrl_point,g2llrrll_ok⟩,g2llrrlr_ok⟩
def g2llrrrl : Staircase := (.node (.node (.node .empty ⟨(-264), 149673, (some ⟨(-231769), 104707, (-3729), (-37241)⟩)⟩ .empty) ⟨(-263), 151357, (some ⟨(-233352), 104906, (-3692), (-37278)⟩)⟩ (.node .empty ⟨(-262), 153039, (some ⟨(-235118), 105453, (-3499), (-37471)⟩)⟩ .empty)) ⟨(-261), 154721, (some ⟨(-236944), 106102, (-3257), (-37713)⟩)⟩ (.node (.node .empty ⟨(-260), 156434, (some ⟨(-238449), 106117, (-3294), (-37676)⟩)⟩ .empty) ⟨(-259), 158139, (some ⟨(-241314), 108717, (-2157), (-38813)⟩)⟩ .empty))
private theorem g2llrrrl_ok : g2llrrrl.pass checker2 = true := by decide +kernel
def g2llrrrr : Staircase := (.node (.node (.node .empty ⟨(-257), 161599, (some ⟨(-244596), 109151, (-2014), (-38956)⟩)⟩ .empty) ⟨(-256), 163341, (some ⟨(-246477), 109804, (-1736), (-39234)⟩)⟩ .empty) ⟨(-255), 165091, (some ⟨(-248018), 109811, (-1756), (-39214)⟩)⟩ (.node (.node .empty ⟨(-254), 166868, (some ⟨(-250398), 111357, (-1040), (-39930)⟩)⟩ .empty) ⟨(-253), 168648, (some ⟨(-252380), 112136, (-676), (-40294)⟩)⟩ .empty))
private theorem g2llrrrr_ok : g2llrrrr.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := .node g2llrrrl ⟨(-258), 159861, (some ⟨(-242844), 108726, (-2182), (-38788)⟩)⟩ g2llrrrr
private theorem g2llrrr_point : checker2 ⟨(-258), 159861, (some ⟨(-242844), 108726, (-2182), (-38788)⟩)⟩ = true := by decide +kernel
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrrr_point,g2llrrrl_ok⟩,g2llrrrr_ok⟩
def g2llrr : Staircase := .node g2llrrl ⟨(-265), 147996, (some ⟨(-229594), 103309, (-4277), (-36693)⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-265), 147996, (some ⟨(-229594), 103309, (-4277), (-36693)⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-279), 121225, (some ⟨(-172785), 80949, (-40970), 0⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-279), 121225, (some ⟨(-172785), 80949, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-327), 6748, (some ⟨(-2508), (-41046), (-92618), 73341⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-327), 6748, (some ⟨(-2508), (-41046), (-92618), 73341⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrllll : Staircase := (.node (.node (.node .empty ⟨(-251), 172201, (some ⟨(-255989), 113001, (-265), (-40705)⟩)⟩ .empty) ⟨(-250), 173981, (some ⟨(-257861), 113538, 0, (-40970)⟩)⟩ (.node .empty ⟨(-249), 175778, (some ⟨(-259438), 113538, 0, (-40970)⟩)⟩ .empty)) ⟨(-248), 177585, (some ⟨(-261015), 113538, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-247), 179403, (some ⟨(-262592), 113538, 0, (-40970)⟩)⟩ .empty) ⟨(-246), 181232, (some ⟨(-264169), 113538, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllll_ok : g2lrllll.pass checker2 = true := by decide +kernel
def g2lrlllr : Staircase := (.node (.node (.node .empty ⟨(-244), 184923, (some ⟨(-267323), 113538, 0, (-40970)⟩)⟩ .empty) ⟨(-243), 186785, (some ⟨(-268900), 113538, 0, (-40970)⟩)⟩ (.node .empty ⟨(-242), 188658, (some ⟨(-270477), 113538, 0, (-40970)⟩)⟩ .empty)) ⟨(-241), 190541, (some ⟨(-272053), 113538, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-240), 192436, (some ⟨(-273630), 113538, 0, (-40970)⟩)⟩ .empty) ⟨(-239), 194341, (some ⟨(-275207), 113538, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlllr_ok : g2lrlllr.pass checker2 = true := by decide +kernel
def g2lrlll : Staircase := .node g2lrllll ⟨(-245), 183072, (some ⟨(-265746), 113538, 0, (-40970)⟩)⟩ g2lrlllr
private theorem g2lrlll_point : checker2 ⟨(-245), 183072, (some ⟨(-265746), 113538, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlll_point,g2lrllll_ok⟩,g2lrlllr_ok⟩
def g2lrllrl : Staircase := (.node (.node (.node .empty ⟨(-237), 198186, (some ⟨(-278361), 113538, 0, (-40970)⟩)⟩ .empty) ⟨(-236), 200125, (some ⟨(-279938), 113538, 0, (-40970)⟩)⟩ (.node .empty ⟨(-235), 202074, (some ⟨(-281515), 113538, 0, (-40970)⟩)⟩ .empty)) ⟨(-234), 204035, (some ⟨(-283092), 113538, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-233), 206012, (some ⟨(-284506), 113111, 0, (-40970)⟩)⟩ .empty) ⟨(-232), 207993, (some ⟨(-286077), 113111, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllrl_ok : g2lrllrl.pass checker2 = true := by decide +kernel
def g2lrllrr : Staircase := (.node (.node (.node .empty ⟨(-230), 211986, (some ⟨(-289070), 112766, 0, (-40970)⟩)⟩ .empty) ⟨(-229), 213993, (some ⟨(-290482), 112425, 0, (-40970)⟩)⟩ (.node .empty ⟨(-228), 216016, (some ⟨(-292044), 112425, 0, (-40970)⟩)⟩ .empty)) ⟨(-227), 218031, (some ⟨(-293305), 111807, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-226), 220072, (some ⟨(-294867), 111542, 70, (-40900)⟩)⟩ .empty) ⟨(-225), 222081, (some ⟨(-299912), 22236, 23787, (-17183)⟩)⟩ .empty))
private theorem g2lrllrr_ok : g2lrllrr.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := .node g2lrllrl ⟨(-231), 209984, (some ⟨(-287504), 112766, 0, (-40970)⟩)⟩ g2lrllrr
private theorem g2lrllr_point : checker2 ⟨(-231), 209984, (some ⟨(-287504), 112766, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrllr_point,g2lrllrl_ok⟩,g2lrllrr_ok⟩
def g2lrll : Staircase := .node g2lrlll ⟨(-238), 196258, (some ⟨(-276784), 113538, 0, (-40970)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-238), 196258, (some ⟨(-276784), 113538, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrll : Staircase := (.node (.node (.node .empty ⟨(-223), 225032, (some ⟨(-302317), 19591, 24544, (-16426)⟩)⟩ .empty) ⟨(-222), 226463, (some ⟨(-304361), 14597, 26241, (-14729)⟩)⟩ (.node .empty ⟨(-221), 227889, (some ⟨(-305460), (-9013), 31782, (-8436)⟩)⟩ .empty)) ⟨(-220), 229159, (some ⟨(-306314), (-37532), 37842, 0⟩)⟩ (.node (.node .empty ⟨(-219), 230287, (some ⟨(-306371), (-38749), 37741, 1⟩)⟩ .empty) ⟨(-218), 231413, (some ⟨(-306404), (-39967), 37639, 0⟩)⟩ .empty))
private theorem g2lrlrll_ok : g2lrlrll.pass checker2 = true := by decide +kernel
def g2lrlrlr : Staircase := (.node (.node (.node .empty ⟨(-216), 233673, (some ⟨(-305965), (-43052), 37382, 0⟩)⟩ .empty) ⟨(-215), 234810, (some ⟨(-303906), (-54803), 38758, 2355⟩)⟩ (.node .empty ⟨(-214), 235819, (some ⟨(-305321), (-55561), 39222, 2883⟩)⟩ .empty)) ⟨(-213), 236852, (some ⟨(-305658), (-55888), 39120, 2808⟩)⟩ (.node (.node .empty ⟨(-212), 237909, (some ⟨(-306652), (-56480), 39362, 3099⟩)⟩ .empty) ⟨(-211), 238975, (some ⟨(-306531), (-56623), 39023, 2772⟩)⟩ .empty))
private theorem g2lrlrlr_ok : g2lrlrlr.pass checker2 = true := by decide +kernel
def g2lrlrl : Staircase := .node g2lrlrll ⟨(-217), 232553, (some ⟨(-305984), (-41835), 37484, 1⟩)⟩ g2lrlrlr
private theorem g2lrlrl_point : checker2 ⟨(-217), 232553, (some ⟨(-305984), (-41835), 37484, 1⟩)⟩ = true := by decide +kernel
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrl_point,g2lrlrll_ok⟩,g2lrlrlr_ok⟩
def g2lrlrrl : Staircase := (.node (.node (.node .empty ⟨(-209), 241142, (some ⟨(-307779), (-57524), 39125, 2949⟩)⟩ .empty) ⟨(-208), 242112, (some ⟨(-304762), (-87848), 40478, 16668⟩)⟩ (.node .empty ⟨(-207), 242983, (some ⟨(-296003), (-143206), 41445, 41229⟩)⟩ .empty)) ⟨(-206), 243749, (some ⟨(-296165), (-144524), 41411, 41788⟩)⟩ (.node (.node .empty ⟨(-205), 244467, (some ⟨(-295827), (-152160), 41740, 45397⟩)⟩ .empty) ⟨(-204), 245096, (some ⟨(-292912), (-170652), 41844, 53716⟩)⟩ .empty))
private theorem g2lrlrrl_ok : g2lrlrrl.pass checker2 = true := by decide +kernel
def g2lrlrrr : Staircase := (.node (.node (.node .empty ⟨(-202), 246290, (some ⟨(-288276), (-202876), 42099, 68593⟩)⟩ .empty) ⟨(-200), 247289, (some ⟨(-284591), (-225932), 41900, 79338⟩)⟩ .empty) ⟨(-198), 248133, (some ⟨(-283756), (-234812), 41837, 83785⟩)⟩ (.node (.node .empty ⟨(-196), 248957, (some ⟨(-281437), (-249532), 41506, 90938⟩)⟩ .empty) ⟨(-194), 249738, (some ⟨(-279763), (-259558), 41073, 95929⟩)⟩ .empty))
private theorem g2lrlrrr_ok : g2lrlrrr.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := .node g2lrlrrl ⟨(-203), 245734, (some ⟨(-290545), (-188280), 42100, 61876⟩)⟩ g2lrlrrr
private theorem g2lrlrr_point : checker2 ⟨(-203), 245734, (some ⟨(-290545), (-188280), 42100, 61876⟩)⟩ = true := by decide +kernel
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlrr_point,g2lrlrrl_ok⟩,g2lrlrrr_ok⟩
def g2lrlr : Staircase := .node g2lrlrl ⟨(-210), 240068, (some ⟨(-307292), (-57128), 39144, 2935⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-210), 240068, (some ⟨(-307292), (-57128), 39144, 2935⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-224), 223566, (some ⟨(-301119), 20911, 24166, (-16804)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-224), 223566, (some ⟨(-301119), 20911, 24166, (-16804)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrlll : Staircase := (.node (.node (.node .empty ⟨(-188), 251739, (some ⟨(-274781), (-278235), 38777, 105262⟩)⟩ .empty) ⟨(-185), 252587, (some ⟨(-273230), (-284793), 37828, 108901⟩)⟩ (.node .empty ⟨(-182), 253584, (some ⟨(-272012), (-290935), 36972, 112513⟩)⟩ .empty)) ⟨(-179), 254437, (some ⟨(-271250), (-294853), 36171, 115082⟩)⟩ (.node (.node .empty ⟨(-175), 255634, (some ⟨(-269985), (-300123), 34920, 118546⟩)⟩ .empty) ⟨(-170), 257177, (some ⟨(-266669), (-305384), 32314, 121775⟩)⟩ .empty))
private theorem g2lrrlll_ok : g2lrrlll.pass checker2 = true := by decide +kernel
def g2lrrllr : Staircase := (.node (.node (.node .empty ⟨(-157), 261557, (some ⟨(-259409), (-323475), 25739, 134075⟩)⟩ .empty) ⟨(-150), 264184, (some ⟨(-255661), (-335776), 21829, 142989⟩)⟩ (.node .empty ⟨(-143), 267042, (some ⟨(-249590), (-347173), 16231, 151441⟩)⟩ .empty)) ⟨(-136), 270462, (some ⟨(-244187), (-361950), 10418, 162943⟩)⟩ (.node (.node .empty ⟨(-129), 274234, (some ⟨(-236446), (-376292), 2639, 174649⟩)⟩ .empty) ⟨(-123), 278256, (some ⟨(-239131), (-407683), 0, 200043⟩)⟩ .empty))
private theorem g2lrrllr_ok : g2lrrllr.pass checker2 = true := by decide +kernel
def g2lrrll : Staircase := .node g2lrrlll ⟨(-164), 259127, (some ⟨(-264371), (-314305), 29969, 127876⟩)⟩ g2lrrllr
private theorem g2lrrll_point : checker2 ⟨(-164), 259127, (some ⟨(-264371), (-314305), 29969, 127876⟩)⟩ = true := by decide +kernel
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrll_point,g2lrrlll_ok⟩,g2lrrllr_ok⟩
def g2lrrlrl : Staircase := (.node (.node (.node .empty ⟨(-114), 286377, (some ⟨(-243949), (-439806), (-2111), 225564⟩)⟩ .empty) ⟨(-110), 291143, (some ⟨(-239876), (-446462), (-6872), 230836⟩)⟩ (.node .empty ⟨(-106), 296186, (some ⟨(-235671), (-453325), (-11793), 236219⟩)⟩ .empty)) ⟨(-103), 300164, (some ⟨(-233448), (-462172), (-15168), 243177⟩)⟩ (.node (.node .empty ⟨(-100), 304355, (some ⟨(-230284), (-466863), (-18873), 246693⟩)⟩ .empty) ⟨(-97), 308733, (some ⟨(-226276), (-472966), (-23367), 251533⟩)⟩ .empty))
private theorem g2lrrlrl_ok : g2lrrlrl.pass checker2 = true := by decide +kernel
def g2lrrlrr : Staircase := (.node (.node (.node .empty ⟨(-92), 316461, (some ⟨(-219067), (-481766), (-31153), 258466⟩)⟩ .empty) ⟨(-90), 319854, (some ⟨(-216667), (-485299), (-33857), 260955⟩)⟩ .empty) ⟨(-88), 323314, (some ⟨(-214019), (-488640), (-36740), 263352⟩)⟩ (.node (.node .empty ⟨(-86), 326811, (some ⟨(-211284), (-491729), (-39670), 265568⟩)⟩ .empty) ⟨(-84), 330245, (some ⟨(-208806), (-500402), (-43014), 272318⟩)⟩ .empty))
private theorem g2lrrlrr_ok : g2lrrlrr.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := .node g2lrrlrl ⟨(-94), 313347, (some ⟨(-223011), (-478093), (-27206), 255300⟩)⟩ g2lrrlrr
private theorem g2lrrlr_point : checker2 ⟨(-94), 313347, (some ⟨(-223011), (-478093), (-27206), 255300⟩)⟩ = true := by decide +kernel
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrlr_point,g2lrrlrl_ok⟩,g2lrrlrr_ok⟩
def g2lrrl : Staircase := .node g2lrrll ⟨(-118), 282499, (some ⟨(-244301), (-432465), 0, 219927⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-118), 282499, (some ⟨(-244301), (-432465), 0, 219927⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrll : Staircase := (.node (.node (.node .empty ⟨(-80), 337467, (some ⟨(-203360), (-506857), (-48925), 276936⟩)⟩ .empty) ⟨(-78), 341343, (some ⟨(-200970), (-510321), (-51650), 279320⟩)⟩ (.node .empty ⟨(-76), 345350, (some ⟨(-199627), (-517729), (-53978), 284505⟩)⟩ .empty)) ⟨(-74), 349410, (some ⟨(-195477), (-522652), (-58281), 288700⟩)⟩ (.node (.node .empty ⟨(-72), 353582, (some ⟨(-190115), (-516465), (-62308), 284500⟩)⟩ .empty) ⟨(-70), 357890, (some ⟨(-185010), (-510362), (-66106), 280456⟩)⟩ .empty))
private theorem g2lrrrll_ok : g2lrrrll.pass checker2 = true := by decide +kernel
def g2lrrrlr : Staircase := (.node (.node (.node .empty ⟨(-68), 362312, (some ⟨(-178834), (-506661), (-71038), 278949⟩)⟩ .empty) ⟨(-67), 364618, (some ⟨(-176451), (-503723), (-72796), 277100⟩)⟩ (.node .empty ⟨(-66), 367004, (some ⟨(-174220), (-500645), (-74408), 275117⟩)⟩ .empty)) ⟨(-65), 369447, (some ⟨(-172038), (-497605), (-75979), 273183⟩)⟩ (.node (.node .empty ⟨(-64), 371908, (some ⟨(-169972), (-494490), (-77444), 271177⟩)⟩ .empty) ⟨(-63), 374349, (some ⟨(-166256), (-494182), (-80619), 272144⟩)⟩ .empty))
private theorem g2lrrrlr_ok : g2lrrrlr.pass checker2 = true := by decide +kernel
def g2lrrrl : Staircase := .node g2lrrrll ⟨(-69), 360085, (some ⟨(-181100), (-509933), (-69413), 281153⟩)⟩ g2lrrrlr
private theorem g2lrrrl_point : checker2 ⟨(-69), 360085, (some ⟨(-181100), (-509933), (-69413), 281153⟩)⟩ = true := by decide +kernel
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrl_point,g2lrrrll_ok⟩,g2lrrrlr_ok⟩
def g2lrrrrl : Staircase := (.node (.node (.node .empty ⟨(-61), 379306, (some ⟨(-162297), (-488160), (-83421), 268400⟩)⟩ .empty) ⟨(-60), 381794, (some ⟨(-160469), (-485069), (-84683), 266449⟩)⟩ (.node .empty ⟨(-59), 384290, (some ⟨(-158787), (-481860), (-85805), 264369⟩)⟩ .empty)) ⟨(-58), 386812, (some ⟨(-157296), (-481171), (-87035), 263971⟩)⟩ (.node (.node .empty ⟨(-57), 389347, (some ⟨(-156071), (-480849), (-88071), 263687⟩)⟩ .empty) ⟨(-56), 391905, (some ⟨(-154927), (-480465), (-89028), 263320⟩)⟩ .empty))
private theorem g2lrrrrl_ok : g2lrrrrl.pass checker2 = true := by decide +kernel
def g2lrrrrr : Staircase := (.node (.node (.node .empty ⟨(-54), 397011, (some ⟨(-152167), (-474559), (-90797), 259402⟩)⟩ .empty) ⟨(-53), 399613, (some ⟨(-151168), (-474091), (-91610), 258935⟩)⟩ .empty) ⟨(-52), 402227, (some ⟨(-150171), (-473630), (-92417), 258478⟩)⟩ (.node (.node .empty ⟨(-51), 404853, (some ⟨(-149287), (-473083), (-93111), 257900⟩)⟩ .empty) ⟨(-50), 407419, (some ⟨(-148094), (-468333), (-93633), 254728⟩)⟩ .empty))
private theorem g2lrrrrr_ok : g2lrrrrr.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := .node g2lrrrrl ⟨(-55), 394426, (some ⟨(-153206), (-475004), (-89942), 259835⟩)⟩ g2lrrrrr
private theorem g2lrrrr_point : checker2 ⟨(-55), 394426, (some ⟨(-153206), (-475004), (-89942), 259835⟩)⟩ = true := by decide +kernel
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrrr_point,g2lrrrrl_ok⟩,g2lrrrrr_ok⟩
def g2lrrr : Staircase := .node g2lrrrl ⟨(-62), 376827, (some ⟨(-164236), (-491179), (-82056), 270278⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-62), 376827, (some ⟨(-164236), (-491179), (-82056), 270278⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-82), 333775, (some ⟨(-205998), (-503637), (-46035), 274661⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-82), 333775, (some ⟨(-205998), (-503637), (-46035), 274661⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-191), 250816, (some ⟨(-277911), (-269701), 40324, 101156⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-191), 250816, (some ⟨(-277911), (-269701), 40324, 101156⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-252), 170422, (some ⟨(-254180), 112567, (-474), (-40496)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-252), 170422, (some ⟨(-254180), 112567, (-474), (-40496)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlllll : Staircase := (.node (.node (.node .empty ⟨(-48), 412726, (some ⟨(-144117), (-469153), (-97142), 256287⟩)⟩ .empty) ⟨(-47), 415421, (some ⟨(-143185), (-462684), (-97245), 251909⟩)⟩ (.node .empty ⟨(-46), 418092, (some ⟨(-142509), (-462033), (-97714), 251182⟩)⟩ .empty)) ⟨(-45), 420777, (some ⟨(-141658), (-457063), (-97893), 247793⟩)⟩ (.node (.node .empty ⟨(-44), 423463, (some ⟨(-141245), (-456235), (-98095), 246796⟩)⟩ .empty) ⟨(-43), 426102, (some ⟨(-140918), (-450401), (-97704), 242562⟩)⟩ .empty))
private theorem g2rlllll_ok : g2rlllll.pass checker2 = true := by decide +kernel
def g2rllllr : Staircase := (.node (.node (.node .empty ⟨(-41), 431441, (some ⟨(-139996), (-439538), (-97224), 234891⟩)⟩ .empty) ⟨(-40), 434125, (some ⟨(-139766), (-438657), (-97216), 233770⟩)⟩ (.node .empty ⟨(-39), 436816, (some ⟨(-139902), (-433075), (-96404), 229494⟩)⟩ .empty)) ⟨(-38), 439450, (some ⟨(-139784), (-427463), (-95805), 225402⟩)⟩ (.node (.node .empty ⟨(-37), 442049, (some ⟨(-139876), (-422031), (-95026), 221303⟩)⟩ .empty) ⟨(-36), 444749, (some ⟨(-140058), (-416753), (-94169), 217259⟩)⟩ .empty))
private theorem g2rllllr_ok : g2rllllr.pass checker2 = true := by decide +kernel
def g2rllll : Staircase := .node g2rlllll ⟨(-42), 428717, (some ⟨(-140226), (-445210), (-97698), 239014⟩)⟩ g2rllllr
private theorem g2rllll_point : checker2 ⟨(-42), 428717, (some ⟨(-140226), (-445210), (-97698), 239014⟩)⟩ = true := by decide +kernel
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllll_point,g2rlllll_ok⟩,g2rllllr_ok⟩
def g2rlllrl : Staircase := (.node (.node (.node .empty ⟨(-34), 449948, (some ⟨(-141094), (-400649), (-91283), 205480⟩)⟩ .empty) ⟨(-33), 452600, (some ⟨(-141428), (-396212), (-90327), 201899⟩)⟩ (.node .empty ⟨(-32), 455218, (some ⟨(-142376), (-390970), (-88723), 197419⟩)⟩ .empty)) ⟨(-31), 457789, (some ⟨(-142987), (-387278), (-87546), 194082⟩)⟩ (.node (.node .empty ⟨(-30), 460339, (some ⟨(-144089), (-383113), (-85857), 190113⟩)⟩ .empty) ⟨(-29), 462857, (some ⟨(-145165), (-379064), (-84176), 186221⟩)⟩ .empty))
private theorem g2rlllrl_ok : g2rlllrl.pass checker2 = true := by decide +kernel
def g2rlllrr : Staircase := (.node (.node (.node .empty ⟨(-27), 467930, (some ⟨(-147453), (-371061), (-80619), 178366⟩)⟩ .empty) ⟨(-26), 470420, (some ⟨(-144631), (-371429), (-82833), 179810⟩)⟩ (.node .empty ⟨(-25), 472889, (some ⟨(-145488), (-367888), (-81293), 176325⟩)⟩ .empty)) ⟨(-24), 475300, (some ⟨(-147444), (-363259), (-78605), 171393⟩)⟩ (.node (.node .empty ⟨(-23), 477683, (some ⟨(-148986), (-359148), (-76310), 167037⟩)⟩ .empty) ⟨(-22), 480012, (some ⟨(-150267), (-355386), (-74253), 163053⟩)⟩ .empty))
private theorem g2rlllrr_ok : g2rlllrr.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := .node g2rlllrl ⟨(-28), 465393, (some ⟨(-146251), (-375087), (-82466), 182355⟩)⟩ g2rlllrr
private theorem g2rlllr_point : checker2 ⟨(-28), 465393, (some ⟨(-146251), (-375087), (-82466), 182355⟩)⟩ = true := by decide +kernel
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlllr_point,g2rlllrl_ok⟩,g2rlllrr_ok⟩
def g2rlll : Staircase := .node g2rllll ⟨(-35), 447368, (some ⟨(-140380), (-406902), (-92738), 210417⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-35), 447368, (some ⟨(-140380), (-406902), (-92738), 210417⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrll : Staircase := (.node (.node (.node .empty ⟨(-20), 484543, (some ⟨(-153465), (-347423), (-69405), 154299⟩)⟩ .empty) ⟨(-19), 486743, (some ⟨(-155154), (-343458), (-66841), 149825⟩)⟩ (.node .empty ⟨(-18), 488891, (some ⟨(-156609), (-339801), (-64482), 145672⟩)⟩ .empty)) ⟨(-17), 491016, (some ⟨(-158960), (-335320), (-61176), 140358⟩)⟩ (.node (.node .empty ⟨(-16), 493135, (some ⟨(-160405), (-331806), (-58751), 136225⟩)⟩ .empty) ⟨(-15), 495202, (some ⟨(-162016), (-328193), (-56123), 131884⟩)⟩ .empty))
private theorem g2rllrll_ok : g2rllrll.pass checker2 = true := by decide +kernel
def g2rllrlr : Staircase := (.node (.node (.node .empty ⟨(-13), 499219, (some ⟨(-165016), (-321367), (-50973), 123485⟩)⟩ .empty) ⟨(-12), 501218, (some ⟨(-168198), (-316442), (-46631), 117132⟩)⟩ (.node .empty ⟨(-11), 503174, (some ⟨(-169105), (-313745), (-44548), 113675⟩)⟩ .empty)) ⟨(-10), 505092, (some ⟨(-170760), (-310392), (-41669), 109259⟩)⟩ (.node (.node .empty ⟨(-9), 506968, (some ⟨(-171115), (-308304), (-40073), 106488⟩)⟩ .empty) ⟨(-8), 508846, (some ⟨(-169143), (-308396), (-40820), 106659⟩)⟩ .empty))
private theorem g2rllrlr_ok : g2rllrlr.pass checker2 = true := by decide +kernel
def g2rllrl : Staircase := .node g2rllrll ⟨(-14), 497204, (some ⟨(-164151), (-324137), (-52922), 126869⟩)⟩ g2rllrlr
private theorem g2rllrl_point : checker2 ⟨(-14), 497204, (some ⟨(-164151), (-324137), (-52922), 126869⟩)⟩ = true := by decide +kernel
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrl_point,g2rllrll_ok⟩,g2rllrlr_ok⟩
def g2rllrrl : Staircase := (.node (.node (.node .empty ⟨(-6), 512608, (some ⟨(-165192), (-308595), (-42331), 107041⟩)⟩ .empty) ⟨(-5), 514497, (some ⟨(-163285), (-308637), (-43023), 107163⟩)⟩ (.node .empty ⟨(-4), 516312, (some ⟨(-178053), (-293756), (-26758), 86426⟩)⟩ .empty)) ⟨(-3), 517999, (some ⟨(-176056), (-293990), (-27317), 86501⟩)⟩ (.node (.node .empty ⟨(-2), 519686, (some ⟨(-174097), (-294190), (-27836), 86532⟩)⟩ .empty) ⟨(-1), 521373, (some ⟨(-172141), (-294389), (-28351), 86564⟩)⟩ .empty))
private theorem g2rllrrl_ok : g2rllrrl.pass checker2 = true := by decide +kernel
def g2rllrrr : Staircase := (.node (.node (.node .empty ⟨1, 524721, (some ⟨(-168160), (-294846), (-29446), 86725⟩)⟩ .empty) ⟨2, 526393, (some ⟨(-166245), (-295010), (-29915), 86718⟩)⟩ .empty) ⟨3, 528068, (some ⟨(-164223), (-295267), (-30492), 86847⟩)⟩ (.node (.node .empty ⟨4, 529750, (some ⟨(-163190), (-283913), (-29262), 80587⟩)⟩ .empty) ⟨5, 531317, (some ⟨(-162360), (-271228), (-27781), 73667⟩)⟩ .empty))
private theorem g2rllrrr_ok : g2rllrrr.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := .node g2rllrrl ⟨0, 523055, (some ⟨(-170185), (-294587), (-28864), 86599⟩)⟩ g2rllrrr
private theorem g2rllrr_point : checker2 ⟨0, 523055, (some ⟨(-170185), (-294587), (-28864), 86599⟩)⟩ = true := by decide +kernel
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllrr_point,g2rllrrl_ok⟩,g2rllrrr_ok⟩
def g2rllr : Staircase := .node g2rllrl ⟨(-7), 510726, (some ⟨(-167108), (-308549), (-41634), 106919⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-7), 510726, (some ⟨(-167108), (-308549), (-41634), 106919⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-21), 482298, (some ⟨(-151835), (-351400), (-71876), 158709⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-21), 482298, (some ⟨(-151835), (-351400), (-71876), 158709⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrlll : Staircase := (.node (.node (.node .empty ⟨7, 534442, (some ⟨(-161064), (-246478), (-24660), 60279⟩)⟩ .empty) ⟨8, 535908, (some ⟨(-168990), (-229153), (-14613), 44377⟩)⟩ (.node .empty ⟨9, 537131, (some ⟨(-168320), (-215767), (-13004), 37521⟩)⟩ .empty)) ⟨10, 538432, (some ⟨(-170389), (-202112), (-8766), 28354⟩)⟩ (.node (.node .empty ⟨11, 539822, (some ⟨(-170220), (-188490), (-6742), 21291⟩)⟩ .empty) ⟨12, 541032, (some ⟨(-170258), (-174596), (-4565), 14127⟩)⟩ .empty))
private theorem g2rlrlll_ok : g2rlrlll.pass checker2 = true := by decide +kernel
def g2rlrllr : Staircase := (.node (.node (.node .empty ⟨14, 543418, (some ⟨(-169012), (-158802), (-2399), 6238⟩)⟩ .empty) ⟨15, 544594, (some ⟨(-168114), (-153294), (-1793), 3614⟩)⟩ (.node .empty ⟨16, 545689, (some ⟨(-167095), (-149040), (-1406), 1641⟩)⟩ .empty)) ⟨17, 546863, (some ⟨(-165502), (-149521), (-1811), 1964⟩)⟩ (.node (.node .empty ⟨18, 548007, (some ⟨(-163950), (-149644), (-2161), 2122⟩)⟩ .empty) ⟨19, 549140, (some ⟨(-162394), (-149774), (-2516), 2289⟩)⟩ .empty))
private theorem g2rlrllr_ok : g2rlrllr.pass checker2 = true := by decide +kernel
def g2rlrll : Staircase := .node g2rlrlll ⟨13, 542236, (some ⟨(-169684), (-166268), (-3382), 9914⟩)⟩ g2rlrllr
private theorem g2rlrll_point : checker2 ⟨13, 542236, (some ⟨(-169684), (-166268), (-3382), 9914⟩)⟩ = true := by decide +kernel
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrll_point,g2rlrlll_ok⟩,g2rlrllr_ok⟩
def g2rlrlrl : Staircase := (.node (.node (.node .empty ⟨21, 551403, (some ⟨(-160061), (-144969), (-2291), 139⟩)⟩ .empty) ⟨22, 552550, (some ⟨(-158497), (-145420), (-2690), 461⟩)⟩ (.node .empty ⟨23, 553682, (some ⟨(-157188), (-144267), (-2789), 0⟩)⟩ .empty)) ⟨24, 554811, (some ⟨(-155739), (-144049), (-3063), 0⟩)⟩ (.node (.node .empty ⟨25, 555894, (some ⟨(-154296), (-143824), (-3335), 0⟩)⟩ .empty) ⟨26, 556983, (some ⟨(-152859), (-143592), (-3607), 0⟩)⟩ .empty))
private theorem g2rlrlrl_ok : g2rlrlrl.pass checker2 = true := by decide +kernel
def g2rlrlrr : Staircase := (.node (.node (.node .empty ⟨28, 559174, (some ⟨(-150006), (-143108), (-4148), 0⟩)⟩ .empty) ⟨29, 560246, (some ⟨(-148589), (-142856), (-4416), 0⟩)⟩ .empty) ⟨30, 561334, (some ⟨(-147179), (-142598), (-4684), 0⟩)⟩ (.node (.node .empty ⟨31, 562405, (some ⟨(-145775), (-142334), (-4951), 0⟩)⟩ .empty) ⟨32, 563458, (some ⟨(-144379), (-142063), (-5217), 0⟩)⟩ .empty))
private theorem g2rlrlrr_ok : g2rlrlrr.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := .node g2rlrlrl ⟨27, 558054, (some ⟨(-151429), (-143353), (-3878), 0⟩)⟩ g2rlrlrr
private theorem g2rlrlr_point : checker2 ⟨27, 558054, (some ⟨(-151429), (-143353), (-3878), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrlr_point,g2rlrlrl_ok⟩,g2rlrlrr_ok⟩
def g2rlrl : Staircase := .node g2rlrll ⟨20, 550271, (some ⟨(-161025), (-148639), (-2640), 1835⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨20, 550271, (some ⟨(-161025), (-148639), (-2640), 1835⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrll : Staircase := (.node (.node (.node .empty ⟨34, 565501, (some ⟨(-141608), (-141504), (-5745), 0⟩)⟩ .empty) ⟨35, 566499, (some ⟨(-140234), (-141216), (-6007), 0⟩)⟩ (.node .empty ⟨36, 567569, (some ⟨(-138868), (-140922), (-6269), 0⟩)⟩ .empty)) ⟨38, 569599, (some ⟨(-136158), (-140316), (-6788), 0⟩)⟩ (.node (.node .empty ⟨40, 571563, (some ⟨(-133480), (-139689), (-7302), 0⟩)⟩ .empty) ⟨42, 573583, (some ⟨(-130833), (-139042), (-7812), 0⟩)⟩ .empty))
private theorem g2rlrrll_ok : g2rlrrll.pass checker2 = true := by decide +kernel
def g2rlrrlr : Staircase := (.node (.node (.node .empty ⟨45, 576609, (some ⟨(-127768), (-135628), (-7817), (-1381)⟩)⟩ .empty) ⟨46, 577482, (some ⟨(-126959), (-133994), (-7652), (-2126)⟩)⟩ (.node .empty ⟨47, 578367, (some ⟨(-126162), (-132400), (-7492), (-2849)⟩)⟩ .empty)) ⟨48, 579358, (some ⟨(-125301), (-131047), (-7398), (-3438)⟩)⟩ (.node (.node .empty ⟨49, 580361, (some ⟨(-124524), (-129525), (-7246), (-4123)⟩)⟩ .empty) ⟨50, 581353, (some ⟨(-123683), (-128236), (-7159), (-4678)⟩)⟩ .empty))
private theorem g2rlrrlr_ok : g2rlrrlr.pass checker2 = true := by decide +kernel
def g2rlrrl : Staircase := .node g2rlrrll ⟨44, 575654, (some ⟨(-128511), (-137527), (-8055), (-486)⟩)⟩ g2rlrrlr
private theorem g2rlrrl_point : checker2 ⟨44, 575654, (some ⟨(-128511), (-137527), (-8055), (-486)⟩)⟩ = true := by decide +kernel
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrl_point,g2rlrrll_ok⟩,g2rlrrlr_ok⟩
def g2rlrrrl : Staircase := (.node (.node (.node .empty ⟨52, 583241, (some ⟨(-121963), (-125918), (-7043), (-5648)⟩)⟩ .empty) ⟨53, 584172, (some ⟨(-121154), (-124702), (-6959), (-6167)⟩)⟩ (.node .empty ⟨54, 585048, (some ⟨(-120283), (-123689), (-6931), (-6575)⟩)⟩ .empty)) ⟨55, 585846, (some ⟨(-119422), (-122696), (-6904), (-6972)⟩)⟩ (.node (.node .empty ⟨56, 586706, (some ⟨(-118242), (-122498), (-7123), (-6927)⟩)⟩ .empty) ⟨57, 587513, (some ⟨(-117210), (-121962), (-7233), (-7071)⟩)⟩ .empty))
private theorem g2rlrrrl_ok : g2rlrrrl.pass checker2 = true := by decide +kernel
def g2rlrrrr : Staircase := (.node (.node (.node .empty ⟨59, 589238, (some ⟨(-115470), (-120230), (-7226), (-7736)⟩)⟩ .empty) ⟨60, 590141, (some ⟨(-114651), (-119299), (-7195), (-8107)⟩)⟩ .empty) ⟨61, 591037, (some ⟨(-113768), (-118544), (-7216), (-8381)⟩)⟩ (.node (.node .empty ⟨62, 591873, (some ⟨(-112893), (-117801), (-7237), (-8648)⟩)⟩ .empty) ⟨63, 592612, (some ⟨(-120938), (-125639), (-938), 0⟩)⟩ .empty))
private theorem g2rlrrrr_ok : g2rlrrrr.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := .node g2rlrrrl ⟨58, 588359, (some ⟨(-116372), (-121004), (-7202), (-7455)⟩)⟩ g2rlrrrr
private theorem g2rlrrr_point : checker2 ⟨58, 588359, (some ⟨(-116372), (-121004), (-7202), (-7455)⟩)⟩ = true := by decide +kernel
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrrr_point,g2rlrrrl_ok⟩,g2rlrrrr_ok⟩
def g2rlrr : Staircase := .node g2rlrrl ⟨51, 582294, (some ⟨(-122854), (-126970), (-7071), (-5222)⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨51, 582294, (some ⟨(-122854), (-126970), (-7071), (-5222)⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨33, 564477, (some ⟨(-142990), (-141787), (-5481), 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨33, 564477, (some ⟨(-142990), (-141787), (-5481), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨6, 532910, (some ⟨(-161553), (-259830), (-26419), 67481⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨6, 532910, (some ⟨(-161553), (-259830), (-26419), 67481⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrllll : Staircase := (.node (.node (.node .empty ⟨65, 594074, (some ⟨(-120850), (-124465), 0, 0⟩)⟩ .empty) ⟨66, 594788, (some ⟨(-120153), (-124180), 0, 0⟩)⟩ (.node .empty ⟨67, 595492, (some ⟨(-119466), (-123900), 0, 0⟩)⟩ .empty)) ⟨68, 596188, (some ⟨(-118787), (-123625), 0, 0⟩)⟩ (.node (.node .empty ⟨69, 596876, (some ⟨(-118117), (-123355), 0, 0⟩)⟩ .empty) ⟨70, 597556, (some ⟨(-117456), (-123090), 0, 0⟩)⟩ .empty))
private theorem g2rrllll_ok : g2rrllll.pass checker2 = true := by decide +kernel
def g2rrlllr : Staircase := (.node (.node (.node .empty ⟨72, 598893, (some ⟨(-116158), (-122574), 0, 0⟩)⟩ .empty) ⟨73, 599550, (some ⟨(-115521), (-122323), 0, 0⟩)⟩ (.node .empty ⟨74, 600200, (some ⟨(-114893), (-122077), 0, 0⟩)⟩ .empty)) ⟨75, 600841, (some ⟨(-114273), (-121837), 0, 0⟩)⟩ (.node (.node .empty ⟨76, 601477, (some ⟨(-113660), (-121601), 0, 0⟩)⟩ .empty) ⟨77, 602105, (some ⟨(-113055), (-121369), 0, 0⟩)⟩ .empty))
private theorem g2rrlllr_ok : g2rrlllr.pass checker2 = true := by decide +kernel
def g2rrlll : Staircase := .node g2rrllll ⟨71, 598229, (some ⟨(-116802), (-122829), 0, 0⟩)⟩ g2rrlllr
private theorem g2rrlll_point : checker2 ⟨71, 598229, (some ⟨(-116802), (-122829), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlll_point,g2rrllll_ok⟩,g2rrlllr_ok⟩
def g2rrllrl : Staircase := (.node (.node (.node .empty ⟨79, 603340, (some ⟨(-111869), (-120922), 0, 0⟩)⟩ .empty) ⟨80, 603948, (some ⟨(-111287), (-120705), 0, 0⟩)⟩ (.node .empty ⟨81, 604548, (some ⟨(-110713), (-120493), 0, 0⟩)⟩ .empty)) ⟨82, 605137, (some ⟨(-110199), (-121670), 0, 1000⟩)⟩ (.node (.node .empty ⟨83, 605710, (some ⟨(-109741), (-123450), 0, 2446⟩)⟩ .empty) ⟨84, 606278, (some ⟨(-109232), (-123910), 0, 2930⟩)⟩ .empty))
private theorem g2rrllrl_ok : g2rrllrl.pass checker2 = true := by decide +kernel
def g2rrllrr : Staircase := (.node (.node (.node .empty ⟨86, 607368, (some ⟨(-108487), (-127928), 0, 6209⟩)⟩ .empty) ⟨87, 607889, (some ⟨(-108198), (-130159), 0, 8035⟩)⟩ (.node .empty ⟨88, 608392, (some ⟨(-108015), (-132920), 0, 10279⟩)⟩ .empty)) ⟨90, 609321, (some ⟨(-112535), (-143080), 2590, 18621⟩)⟩ (.node (.node .empty ⟨92, 610129, (some ⟨(-116392), (-150468), 4894, 24715⟩)⟩ .empty) ⟨95, 611120, (some ⟨(-123141), (-163518), 8651, 35270⟩)⟩ .empty))
private theorem g2rrllrr_ok : g2rrllrr.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := .node g2rrllrl ⟨85, 606830, (some ⟨(-108833), (-125848), 0, 4510⟩)⟩ g2rrllrr
private theorem g2rrllr_point : checker2 ⟨85, 606830, (some ⟨(-108833), (-125848), 0, 4510⟩)⟩ = true := by decide +kernel
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrllr_point,g2rrllrl_ok⟩,g2rrllrr_ok⟩
def g2rrll : Staircase := .node g2rrlll ⟨78, 602726, (some ⟨(-112458), (-121143), 0, 0⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨78, 602726, (some ⟨(-112458), (-121143), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrll : Staircase := (.node (.node (.node .empty ⟨108, 613998, (some ⟨(-127895), (-188231), 11120, 54260⟩)⟩ .empty) ⟨120, 616175, (some ⟨(-121601), (-205342), 6463, 66594⟩)⟩ (.node .empty ⟨132, 618703, (some ⟨(-115336), (-221682), 2084, 77645⟩)⟩ .empty)) ⟨143, 621318, (some ⟨(-111056), (-238111), 0, 86834⟩)⟩ (.node (.node .empty ⟨152, 624358, (some ⟨(-109130), (-254966), 0, 94921⟩)⟩ .empty) ⟨159, 627343, (some ⟨(-107237), (-268152), 0, 100537⟩)⟩ .empty))
private theorem g2rrlrll_ok : g2rrlrll.pass checker2 = true := by decide +kernel
def g2rrlrlr : Staircase := (.node (.node (.node .empty ⟨170, 633150, (some ⟨(-96484), (-287472), (-5575), 109905⟩)⟩ .empty) ⟨174, 635449, (some ⟨(-90508), (-291878), (-8814), 111880⟩)⟩ (.node .empty ⟨178, 637877, (some ⟨(-85391), (-298515), (-11512), 115153⟩)⟩ .empty)) ⟨181, 639753, (some ⟨(-80803), (-303020), (-14040), 117534⟩)⟩ (.node (.node .empty ⟨184, 641690, (some ⟨(-75542), (-304639), (-16769), 118076⟩)⟩ .empty) ⟨187, 643680, (some ⟨(-71178), (-308528), (-18951), 119866⟩)⟩ .empty))
private theorem g2rrlrlr_ok : g2rrlrlr.pass checker2 = true := by decide +kernel
def g2rrlrl : Staircase := .node g2rrlrll ⟨165, 630412, (some ⟨(-103147), (-280385), (-1888), 106464⟩)⟩ g2rrlrlr
private theorem g2rrlrl_point : checker2 ⟨165, 630412, (some ⟨(-103147), (-280385), (-1888), 106464⟩)⟩ = true := by decide +kernel
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrl_point,g2rrlrll_ok⟩,g2rrlrlr_ok⟩
def g2rrlrrl : Staircase := (.node (.node (.node .empty ⟨193, 647879, (some ⟨(-61842), (-313814), (-23415), 121905⟩)⟩ .empty) ⟨195, 649302, (some ⟨(-57951), (-314007), (-25365), 121926⟩)⟩ (.node .empty ⟨197, 650746, (some ⟨(-54427), (-312907), (-26847), 120869⟩)⟩ .empty)) ⟨199, 652234, (some ⟨(-51163), (-313688), (-28292), 121005⟩)⟩ (.node (.node .empty ⟨201, 653741, (some ⟨(-47115), (-312071), (-30152), 120001⟩)⟩ .empty) ⟨203, 655265, (some ⟨(-43872), (-312821), (-31552), 120164⟩)⟩ .empty))
private theorem g2rrlrrl_ok : g2rrlrrl.pass checker2 = true := by decide +kernel
def g2rrlrrr : Staircase := (.node (.node (.node .empty ⟨207, 658370, (some ⟨(-37137), (-311174), (-34210), 118630⟩)⟩ .empty) ⟨209, 659926, (some ⟨(-33727), (-309139), (-35444), 117170⟩)⟩ .empty) ⟨211, 661517, (some ⟨(-30362), (-307011), (-36626), 115685⟩)⟩ (.node (.node .empty ⟨213, 663096, (some ⟨(-26462), (-303580), (-38156), 113803⟩)⟩ .empty) ⟨215, 664692, (some ⟨(-23259), (-302428), (-39296), 112958⟩)⟩ .empty))
private theorem g2rrlrrr_ok : g2rrlrrr.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := .node g2rrlrrl ⟨205, 656813, (some ⟨(-40350), (-310456), (-32860), 118448⟩)⟩ g2rrlrrr
private theorem g2rrlrr_point : checker2 ⟨205, 656813, (some ⟨(-40350), (-310456), (-32860), 118448⟩)⟩ = true := by decide +kernel
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlrr_point,g2rrlrrl_ok⟩,g2rrlrrr_ok⟩
def g2rrlr : Staircase := .node g2rrlrl ⟨190, 645738, (some ⟨(-66290), (-309743), (-21234), 119966⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨190, 645738, (some ⟨(-66290), (-309743), (-21234), 119966⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨100, 612392, (some ⟨(-127905), (-176865), 11256, 45787⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨100, 612392, (some ⟨(-127905), (-176865), 11256, 45787⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrlll : Staircase := (.node (.node (.node .empty ⟨219, 667926, (some ⟨(-16835), (-296140), (-41205), 108997⟩)⟩ .empty) ⟨221, 669535, (some ⟨(-13155), (-289047), (-42226), 105117⟩)⟩ (.node .empty ⟨223, 671045, (some ⟨(-10146), (-284589), (-42912), 102462⟩)⟩ .empty)) ⟨225, 672572, (some ⟨(-7222), (-282426), (-43746), 101161⟩)⟩ (.node (.node .empty ⟨226, 673419, (some ⟨(-5781), (-280129), (-44036), 99819⟩)⟩ .empty) ⟨227, 674343, (some ⟨(-4378), (-275492), (-44086), 97146⟩)⟩ .empty))
private theorem g2rrrlll_ok : g2rrrlll.pass checker2 = true := by decide +kernel
def g2rrrllr : Staircase := (.node (.node (.node .empty ⟨229, 675947, (some ⟨(-1698), (-267119), (-44184), 92359⟩)⟩ .empty) ⟨230, 676754, (some ⟨(-342), (-266609), (-44586), 92069⟩)⟩ (.node .empty ⟨231, 677550, (some ⟨971, (-264444), (-44804), 90845⟩)⟩ .empty)) ⟨232, 678330, (some ⟨2200, (-259961), (-44751), 88320⟩)⟩ (.node (.node .empty ⟨233, 679103, (some ⟨3315, (-253370), (-44425), 84624⟩)⟩ .empty) ⟨234, 679865, (some ⟨4484, (-249976), (-44437), 82738⟩)⟩ .empty))
private theorem g2rrrllr_ok : g2rrrllr.pass checker2 = true := by decide +kernel
def g2rrrll : Staircase := .node g2rrrlll ⟨228, 675171, (some ⟨(-3023), (-270775), (-44096), 94443⟩)⟩ g2rrrllr
private theorem g2rrrll_point : checker2 ⟨228, 675171, (some ⟨(-3023), (-270775), (-44096), 94443⟩)⟩ = true := by decide +kernel
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrll_point,g2rrrlll_ok⟩,g2rrrllr_ok⟩
def g2rrrlrl : Staircase := (.node (.node (.node .empty ⟨236, 681423, (some ⟨7276, (-245626), (-45111), 80685⟩)⟩ .empty) ⟨237, 682158, (some ⟨8111, (-237290), (-44432), 76068⟩)⟩ (.node .empty ⟨238, 682927, (some ⟨9205, (-235111), (-44517), 74891⟩)⟩ .empty)) ⟨239, 683676, (some ⟨10317, (-233538), (-44674), 74055⟩)⟩ (.node (.node .empty ⟨240, 684416, (some ⟨11152, (-227714), (-44240), 70874⟩)⟩ .empty) ⟨241, 685123, (some ⟨11794, (-219915), (-43490), 66621⟩)⟩ .empty))
private theorem g2rrrlrl_ok : g2rrrlrl.pass checker2 = true := by decide +kernel
def g2rrrlrr : Staircase := (.node (.node (.node .empty ⟨243, 686375, (some ⟨13610, (-214203), (-43317), 63583⟩)⟩ .empty) ⟨244, 687093, (some ⟨14301, (-204515), (-42524), 58637⟩)⟩ .empty) ⟨245, 687784, (some ⟨15034, (-200810), (-42249), 56672⟩)⟩ (.node (.node .empty ⟨246, 688479, (some ⟨15676, (-196329), (-41838), 54292⟩)⟩ .empty) ⟨247, 689186, (some ⟨15695, (-185684), (-40411), 48579⟩)⟩ .empty))
private theorem g2rrrlrr_ok : g2rrrlrr.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := .node g2rrrlrl ⟨242, 685702, (some ⟨12577, (-215159), (-43135), 64058⟩)⟩ g2rrrlrr
private theorem g2rrrlr_point : checker2 ⟨242, 685702, (some ⟨12577, (-215159), (-43135), 64058⟩)⟩ = true := by decide +kernel
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrlr_point,g2rrrlrl_ok⟩,g2rrrlrr_ok⟩
def g2rrrl : Staircase := .node g2rrrll ⟨235, 680638, (some ⟨5737, (-249381), (-44771), 82425⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨235, 680638, (some ⟨5737, (-249381), (-44771), 82425⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrll : Staircase := (.node (.node (.node .empty ⟨249, 690270, (some ⟨16165, (-171130), (-38524), 40854⟩)⟩ .empty) ⟨250, 690760, (some ⟨16673, (-167453), (-38139), 38943⟩)⟩ (.node .empty ⟨251, 691355, (some ⟨16352, (-156211), (-36451), 32975⟩)⟩ .empty)) ⟨252, 691932, (some ⟨17103, (-155528), (-36543), 32679⟩)⟩ (.node (.node .empty ⟨253, 692472, (some ⟨15390, (-133017), (-32824), 20706⟩)⟩ .empty) ⟨255, 693484, (some ⟨15361, (-120632), (-30963), 14243⟩)⟩ .empty))
private theorem g2rrrrll_ok : g2rrrrll.pass checker2 = true := by decide +kernel
def g2rrrrlr : Staircase := (.node (.node (.node .empty ⟨259, 695235, (some ⟨14983, (-97740), (-27351), 2359⟩)⟩ .empty) ⟨261, 696096, (some ⟨16314, (-98081), (-27811), 2848⟩)⟩ (.node .empty ⟨263, 696957, (some ⟨17458, (-98347), (-28085), 3143⟩)⟩ .empty)) ⟨265, 697818, (some ⟨18798, (-98701), (-28556), 3645⟩)⟩ (.node (.node .empty ⟨267, 698679, (some ⟨19948, (-98979), (-28836), 3947⟩)⟩ .empty) ⟨269, 699542, (some ⟨21102, (-99264), (-29119), 4254⟩)⟩ .empty))
private theorem g2rrrrlr_ok : g2rrrrlr.pass checker2 = true := by decide +kernel
def g2rrrrl : Staircase := .node g2rrrrll ⟨257, 694378, (some ⟨13963, (-98473), (-27261), 2597⟩)⟩ g2rrrrlr
private theorem g2rrrrl_point : checker2 ⟨257, 694378, (some ⟨13963, (-98473), (-27261), 2597⟩)⟩ = true := by decide +kernel
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrl_point,g2rrrrll_ok⟩,g2rrrrlr_ok⟩
def g2rrrrrl : Staircase := (.node (.node (.node .empty ⟨272, 700838, (some ⟨23039, (-99788), (-29752), 4934⟩)⟩ .empty) ⟨274, 701701, (some ⟨22686, (-94907), (-28438), 2814⟩)⟩ (.node .empty ⟨276, 702518, (some ⟨23591, (-94530), (-28507), 2801⟩)⟩ .empty)) ⟨278, 703324, (some ⟨24488, (-94164), (-28578), 2792⟩)⟩ (.node (.node .empty ⟨280, 704096, (some ⟨23672, (-87554), (-26871), 1⟩)⟩ .empty) ⟨282, 704826, (some ⟨24643, (-86215), (-27114), 0⟩)⟩ .empty))
private theorem g2rrrrrl_ok : g2rrrrrl.pass checker2 = true := by decide +kernel
def g2rrrrrr : Staircase := (.node (.node (.node .empty ⟨286, 706230, (some ⟨26418, (-83885), (-27540), 1⟩)⟩ .empty) ⟨288, 706905, (some ⟨27262, (-82550), (-27780), 1⟩)⟩ .empty) ⟨290, 707563, (some ⟨28062, (-81218), (-28018), 0⟩)⟩ (.node (.node .empty ⟨293, 708542, (some ⟨13692, (-41095), (-14149), (-20257)⟩)⟩ .empty) ⟨297, 709239, (some ⟨13948, (-39583), (-13784), (-20879)⟩)⟩ .empty))
private theorem g2rrrrrr_ok : g2rrrrrr.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := .node g2rrrrrl ⟨284, 705536, (some ⟨25569, (-84878), (-27356), 0⟩)⟩ g2rrrrrr
private theorem g2rrrrr_point : checker2 ⟨284, 705536, (some ⟨25569, (-84878), (-27356), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrrr_point,g2rrrrrl_ok⟩,g2rrrrrr_ok⟩
def g2rrrr : Staircase := .node g2rrrrl ⟨270, 699973, (some ⟨21680, (-99409), (-29261), 4408⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨270, 699973, (some ⟨21680, (-99409), (-29261), 4408⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨248, 689820, (some ⟨16617, (-185253), (-40603), 48409⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨248, 689820, (some ⟨16617, (-185253), (-40603), 48409⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨217, 666325, (some ⟨(-20079), (-301017), (-40388), 111982⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨217, 666325, (some ⟨(-20079), (-301017), (-40388), 111982⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨64, 593353, (some ⟨(-121555), (-124755), 0, 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨64, 593353, (some ⟨(-121555), (-124755), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-49), 410068, (some ⟨(-144803), (-469833), (-96652), 257048⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-49), 410068, (some ⟨(-144803), (-469833), (-96652), 257048⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 11 c d
def g3llllll : Staircase := (.node (.node (.node .empty ⟨(-821), (-130922), (some ⟨3397, (-19735), (-3561), (-27020)⟩)⟩ .empty) ⟨(-695), (-130133), (some ⟨2782, (-16469), (-3995), (-28293)⟩)⟩ .empty) ⟨(-638), (-128693), (some ⟨2696, (-17606), (-5699), (-25948)⟩)⟩ (.node .empty ⟨(-612), (-126982), (some ⟨2798, (-22098), (-7343), (-21784)⟩)⟩ .empty))
private theorem g3llllll_ok : g3llllll.pass checker3 = true := by decide +kernel
def g3lllllr : Staircase := (.node (.node (.node .empty ⟨(-591), (-125384), (some ⟨2935, (-27197), (-9154), (-17119)⟩)⟩ .empty) ⟨(-582), (-124417), (some ⟨2968, (-27396), (-10289), (-15921)⟩)⟩ .empty) ⟨(-572), (-122842), (some ⟨2747, (-25912), (-11719), (-15276)⟩)⟩ (.node .empty ⟨(-561), (-120801), (some ⟨2380, (-26493), (-13322), (-13256)⟩)⟩ .empty))
private theorem g3lllllr_ok : g3lllllr.pass checker3 = true := by decide +kernel
def g3lllll : Staircase := .node g3llllll ⟨(-600), (-126102), (some ⟨2872, (-24883), (-8309), (-19259)⟩)⟩ g3lllllr
private theorem g3lllll_point : checker3 ⟨(-600), (-126102), (some ⟨2872, (-24883), (-8309), (-19259)⟩)⟩ = true := by decide +kernel
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllll_point,g3llllll_ok⟩,g3lllllr_ok⟩
def g3llllr : Staircase := (.node (.node (.node (.node .empty ⟨(-533), (-113728), (some ⟨1065, (-30952), (-18503), (-5243)⟩)⟩ .empty) ⟨(-517), (-108094), (some ⟨117, (-32784), (-22712), 0⟩)⟩ .empty) ⟨(-501), (-101483), (some ⟨(-2568), (-23490), (-27627), 0⟩)⟩ (.node .empty ⟨(-486), (-93461), (some ⟨(-6766), (-13262), (-32541), 0⟩)⟩ .empty)) ⟨(-472), (-84144), (some ⟨(-12747), (-2179), (-37212), 0⟩)⟩ (.node (.node .empty ⟨(-460), (-74348), (some ⟨(-18599), 6899, (-41965), 995⟩)⟩ .empty) ⟨(-450), (-64315), (some ⟨(-22983), 9137, (-47492), 6522⟩)⟩ (.node .empty ⟨(-442), (-55230), (some ⟨(-26461), 10609, (-53028), 12058⟩)⟩ .empty)))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-548), (-117748), (some ⟨1888, (-28986), (-15463), (-9590)⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-548), (-117748), (some ⟨1888, (-28986), (-15463), (-9590)⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node (.node .empty ⟨(-430), (-39609), (some ⟨(-33206), 13976, (-62453), 21483⟩)⟩ .empty) ⟨(-426), (-33638), (some ⟨(-35810), 15303, (-66033), 25063⟩)⟩ .empty) ⟨(-423), (-31436), (some ⟨(-49038), 22048, (-57094), 16124⟩)⟩ (.node .empty ⟨(-421), (-28734), (some ⟨(-66985), 30453, (-40970), 0⟩)⟩ .empty)) ⟨(-419), (-26153), (some ⟨(-69475), 31240, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-417), (-23562), (some ⟨(-71961), 32004, (-40970), 0⟩)⟩ .empty) ⟨(-415), (-20961), (some ⟨(-74442), 32745, (-40970), 0⟩)⟩ (.node .empty ⟨(-413), (-18767), (some ⟨(-90001), 39485, (-25041), (-15929)⟩)⟩ .empty)))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node (.node .empty ⟨(-411), (-16513), (some ⟨(-92855), 41238, (-24298), (-16672)⟩)⟩ .empty) ⟨(-410), (-15403), (some ⟨(-94025), 41513, (-24138), (-16832)⟩)⟩ .empty) ⟨(-409), (-14287), (some ⟨(-95830), 43043, (-23427), (-17543)⟩)⟩ (.node .empty ⟨(-408), (-13173), (some ⟨(-96940), 43280, (-23349), (-17621)⟩)⟩ .empty)) ⟨(-407), (-12161), (some ⟨(-104848), 46947, (-15192), (-25778)⟩)⟩ (.node (.node .empty ⟨(-406), (-11150), (some ⟨(-105929), 47380, (-15077), (-25893)⟩)⟩ .empty) ⟨(-405), (-10128), (some ⟨(-106833), 47616, (-15154), (-25816)⟩)⟩ (.node .empty ⟨(-404), (-9101), (some ⟨(-108143), 47917, (-14723), (-26247)⟩)⟩ .empty)))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-412), (-17619), (some ⟨(-91788), 41008, (-24336), (-16634)⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-412), (-17619), (some ⟨(-91788), 41008, (-24336), (-16634)⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-435), (-46457), (some ⟨(-30211), 12451, (-58304), 17334⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-435), (-46457), (some ⟨(-30211), 12451, (-58304), 17334⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node (.node .empty ⟨(-402), (-7139), (some ⟨(-110719), 49799, (-14193), (-26777)⟩)⟩ .empty) ⟨(-401), (-6100), (some ⟨(-111725), 49992, (-14152), (-26818)⟩)⟩ .empty) ⟨(-400), (-5181), (some ⟨(-120784), 53852, (-4452), (-36518)⟩)⟩ (.node .empty ⟨(-399), (-4253), (some ⟨(-121580), 53874, (-4497), (-36473)⟩)⟩ .empty)) ⟨(-398), (-3335), (some ⟨(-122468), 54091, (-4467), (-36503)⟩)⟩ (.node (.node .empty ⟨(-397), (-2447), (some ⟨(-123586), 54780, (-4250), (-36720)⟩)⟩ .empty) ⟨(-396), (-1504), (some ⟨(-124391), 54800, (-4294), (-36676)⟩)⟩ (.node .empty ⟨(-395), (-556), (some ⟨(-125197), 54821, (-4338), (-36632)⟩)⟩ .empty)))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-393), 1289, (some ⟨(-127246), 55722, (-4077), (-36893)⟩)⟩ .empty) ⟨(-392), 2316, (some ⟨(-128756), 57116, (-3552), (-37418)⟩)⟩ .empty) ⟨(-391), 3281, (some ⟨(-129585), 57132, (-3590), (-37380)⟩)⟩ (.node .empty ⟨(-389), 5230, (some ⟨(-131243), 57164, (-3668), (-37302)⟩)⟩ .empty)) ⟨(-387), 7250, (some ⟨(-133846), 58959, (-2984), (-37986)⟩)⟩ (.node (.node .empty ⟨(-385), 9235, (some ⟨(-135541), 58984, (-3051), (-37919)⟩)⟩ .empty) ⟨(-383), 11224, (some ⟨(-138012), 60409, (-2487), (-38483)⟩)⟩ (.node .empty ⟨(-381), 13284, (some ⟨(-140063), 61012, (-2276), (-38694)⟩)⟩ .empty)))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-394), 330, (some ⟨(-126431), 55703, (-4034), (-36936)⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-394), 330, (some ⟨(-126431), 55703, (-4034), (-36936)⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-377), 17459, (some ⟨(-144134), 62073, (-1890), (-39080)⟩)⟩ .empty) ⟨(-375), 19596, (some ⟨(-146832), 63691, (-1145), (-39825)⟩)⟩ .empty) ⟨(-373), 21691, (some ⟨(-148620), 63699, (-1174), (-39796)⟩)⟩ (.node .empty ⟨(-371), 23802, (some ⟨(-151055), 64767, (-654), (-40316)⟩)⟩ .empty)) ⟨(-369), 25898, (some ⟨(-153506), 65818, (-116), (-40854)⟩)⟩ (.node (.node .empty ⟨(-367), 28032, (some ⟨(-155471), 66039, 0, (-40970)⟩)⟩ .empty) ⟨(-365), 30203, (some ⟨(-157305), 66039, 0, (-40970)⟩)⟩ (.node .empty ⟨(-363), 32401, (some ⟨(-159140), 66039, 0, (-40970)⟩)⟩ .empty)))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-359), 36873, (some ⟨(-162809), 66039, 0, (-40970)⟩)⟩ .empty) ⟨(-357), 39146, (some ⟨(-164643), 66039, 0, (-40970)⟩)⟩ .empty) ⟨(-355), 41445, (some ⟨(-166477), 66039, 0, (-40970)⟩)⟩ (.node .empty ⟨(-353), 43771, (some ⟨(-168312), 66039, 0, (-40970)⟩)⟩ .empty)) ⟨(-351), 46121, (some ⟨(-170146), 66039, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-350), 47305, (some ⟨(-171063), 66039, 0, (-40970)⟩)⟩ .empty) ⟨(-349), 48498, (some ⟨(-171981), 66039, 0, (-40970)⟩)⟩ (.node .empty ⟨(-348), 49695, (some ⟨(-172898), 66039, 0, (-40970)⟩)⟩ .empty)))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-361), 34624, (some ⟨(-160974), 66039, 0, (-40970)⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-361), 34624, (some ⟨(-160974), 66039, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-379), 15367, (some ⟨(-142088), 61538, (-2091), (-38879)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-379), 15367, (some ⟨(-142088), 61538, (-2091), (-38879)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-403), (-8062), (some ⟨(-108945), 47979, (-14897), (-26073)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-403), (-8062), (some ⟨(-108945), 47979, (-14897), (-26073)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrllll : Staircase := (.node (.node (.node .empty ⟨(-346), 52108, (some ⟨(-174732), 66039, 0, (-40970)⟩)⟩ .empty) ⟨(-345), 53325, (some ⟨(-175649), 66039, 0, (-40970)⟩)⟩ .empty) ⟨(-344), 54549, (some ⟨(-176567), 66039, 0, (-40970)⟩)⟩ (.node .empty ⟨(-343), 55778, (some ⟨(-177484), 66039, 0, (-40970)⟩)⟩ .empty))
private theorem g3lrllll_ok : g3lrllll.pass checker3 = true := by decide +kernel
def g3lrlllr : Staircase := (.node (.node (.node .empty ⟨(-341), 58255, (some ⟨(-179318), 66039, 0, (-40970)⟩)⟩ .empty) ⟨(-340), 59390, (some ⟨(-180897), 65527, 444, (-40526)⟩)⟩ .empty) ⟨(-339), 60639, (some ⟨(-181814), 65522, 441, (-40529)⟩)⟩ (.node .empty ⟨(-338), 61751, (some ⟨(-184512), 17480, 13147, (-27823)⟩)⟩ .empty))
private theorem g3lrlllr_ok : g3lrlllr.pass checker3 = true := by decide +kernel
def g3lrlll : Staircase := .node g3lrllll ⟨(-342), 57013, (some ⟨(-178401), 66039, 0, (-40970)⟩)⟩ g3lrlllr
private theorem g3lrlll_point : checker3 ⟨(-342), 57013, (some ⟨(-178401), 66039, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlll_point,g3lrllll_ok⟩,g3lrlllr_ok⟩
def g3lrllr : Staircase := (.node (.node (.node (.node .empty ⟨(-336), 63648, (some ⟨(-186482), 15666, 13892, (-27078)⟩)⟩ .empty) ⟨(-335), 64570, (some ⟨(-187483), 11615, 15048, (-25922)⟩)⟩ .empty) ⟨(-334), 65479, (some ⟨(-188166), 1745, 17492, (-23478)⟩)⟩ (.node .empty ⟨(-333), 66297, (some ⟨(-188409), (-3853), 17859, (-20946)⟩)⟩ .empty)) ⟨(-332), 67079, (some ⟨(-186234), (-30383), 18877, (-9087)⟩)⟩ (.node (.node .empty ⟨(-331), 67801, (some ⟨(-187560), (-32437), 19501, (-7752)⟩)⟩ .empty) ⟨(-330), 68531, (some ⟨(-187496), (-33208), 19266, (-7608)⟩)⟩ (.node .empty ⟨(-329), 69281, (some ⟨(-188414), (-34898), 19639, (-6611)⟩)⟩ .empty)))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-337), 62710, (some ⟨(-185597), 16416, 13607, (-27363)⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-337), 62710, (some ⟨(-185597), 16416, 13607, (-27363)⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-327), 70675, (some ⟨(-188705), (-44942), 20140, (-1889)⟩)⟩ .empty) ⟨(-325), 72000, (some ⟨(-189614), (-46150), 20209, (-1290)⟩)⟩ .empty) ⟨(-323), 73461, (some ⟨(-190910), (-47767), 20518, (-329)⟩)⟩ (.node .empty ⟨(-321), 74933, (some ⟨(-191396), (-48755), 20336, 0⟩)⟩ .empty)) ⟨(-319), 76360, (some ⟨(-191454), (-49399), 19900, 0⟩)⟩ (.node (.node .empty ⟨(-317), 77775, (some ⟨(-191097), (-50314), 19278, 0⟩)⟩ .empty) ⟨(-315), 79245, (some ⟨(-191781), (-50458), 19139, 0⟩)⟩ (.node .empty ⟨(-313), 80695, (some ⟨(-191836), (-51031), 18714, 0⟩)⟩ .empty)))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-308), 84327, (some ⟨(-191494), (-60035), 18050, 3909⟩)⟩ .empty) ⟨(-304), 86974, (some ⟨(-182760), (-112883), 16823, 29290⟩)⟩ .empty) ⟨(-298), 89879, (some ⟨(-174777), (-157139), 14346, 51704⟩)⟩ (.node .empty ⟨(-290), 93044, (some ⟨(-169042), (-186477), 10999, 68194⟩)⟩ .empty)) ⟨(-280), 97165, (some ⟨(-163906), (-207434), 6270, 81908⟩)⟩ (.node (.node .empty ⟨(-270), 101370, (some ⟨(-159625), (-217400), 813, 90528⟩)⟩ .empty) ⟨(-261), 106125, (some ⟨(-164152), (-233314), 0, 105835⟩)⟩ (.node .empty ⟨(-252), 112150, (some ⟨(-165318), (-238884), (-3365), 114233⟩)⟩ .empty)))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-311), 82155, (some ⟨(-191864), (-51599), 18280, 0⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-311), 82155, (some ⟨(-191864), (-51599), 18280, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-328), 70005, (some ⟨(-188127), (-38142), 19502, (-5316)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-328), 70005, (some ⟨(-188127), (-38142), 19502, (-5316)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node (.node .empty ⟨(-234), 127900, (some ⟨(-158271), (-242406), (-17910), 125149⟩)⟩ .empty) ⟨(-225), 137730, (some ⟨(-154818), (-244067), (-26256), 131326⟩)⟩ .empty) ⟨(-217), 147448, (some ⟨(-152606), (-242043), (-33389), 134089⟩)⟩ (.node .empty ⟨(-209), 159232, (some ⟨(-149193), (-240314), (-41592), 136728⟩)⟩ .empty)) ⟨(-202), 170679, (some ⟨(-149378), (-235613), (-45981), 135093⟩)⟩ (.node (.node .empty ⟨(-196), 181102, (some ⟨(-149377), (-229250), (-49473), 131583⟩)⟩ .empty) ⟨(-191), 190140, (some ⟨(-147718), (-217060), (-52717), 123811⟩)⟩ (.node .empty ⟨(-186), 199571, (some ⟨(-147816), (-204138), (-54242), 115100⟩)⟩ .empty)))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-177), 216814, (some ⟨(-152655), (-178972), (-52219), 96259⟩)⟩ .empty) ⟨(-173), 224481, (some ⟨(-157299), (-166360), (-48687), 85581⟩)⟩ .empty) ⟨(-169), 232208, (some ⟨(-160201), (-157170), (-46797), 78213⟩)⟩ (.node .empty ⟨(-165), 239842, (some ⟨(-165938), (-145387), (-41859), 67275⟩)⟩ .empty)) ⟨(-161), 247240, (some ⟨(-172047), (-133749), (-36262), 56015⟩)⟩ (.node (.node .empty ⟨(-157), 254395, (some ⟨(-178635), (-122537), (-29938), 44510⟩)⟩ .empty) ⟨(-153), 261242, (some ⟨(-181218), (-116647), (-27435), 38766⟩)⟩ (.node .empty ⟨(-149), 268026, (some ⟨(-185645), (-109270), (-22987), 30813⟩)⟩ .empty)))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-181), 209144, (some ⟨(-149022), (-191525), (-54651), 106352⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-181), 209144, (some ⟨(-149022), (-191525), (-54651), 106352⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-141), 281252, (some ⟨(-187606), (-102947), (-20350), 24089⟩)⟩ .empty) ⟨(-137), 287706, (some ⟨(-191235), (-97596), (-16200), 17448⟩)⟩ .empty) ⟨(-133), 293704, (some ⟨(-199582), (-88225), (-6811), 4619⟩)⟩ (.node .empty ⟨(-129), 299458, (some ⟨(-201284), (-85425), (-3850), 90⟩)⟩ .empty)) ⟨(-125), 305163, (some ⟨(-199250), (-86075), (-4536), 154⟩)⟩ (.node (.node .empty ⟨(-121), 310858, (some ⟨(-197375), (-86575), (-5016), 0⟩)⟩ .empty) ⟨(-117), 316520, (some ⟨(-195345), (-87198), (-5593), 0⟩)⟩ (.node .empty ⟨(-114), 320742, (some ⟨(-193799), (-87675), (-6008), 0⟩)⟩ .empty)))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-108), 329469, (some ⟨(-190663), (-88637), (-6798), 0⟩)⟩ .empty) ⟨(-105), 333808, (some ⟨(-189065), (-89128), (-7174), 0⟩)⟩ .empty) ⟨(-102), 338065, (some ⟨(-187453), (-89620), (-7539), 0⟩)⟩ (.node .empty ⟨(-99), 342251, (some ⟨(-185817), (-90122), (-7890), 0⟩)⟩ .empty)) ⟨(-96), 346402, (some ⟨(-184168), (-90623), (-8233), 0⟩)⟩ (.node (.node .empty ⟨(-93), 350576, (some ⟨(-182493), (-91132), (-8564), 0⟩)⟩ .empty) ⟨(-91), 353289, (some ⟨(-182035), (-90999), (-8009), (-872)⟩)⟩ (.node .empty ⟨(-89), 356006, (some ⟨(-180348), (-91733), (-8836), (-172)⟩)⟩ .empty)))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-111), 325058, (some ⟨(-192242), (-88151), (-6410), 0⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-111), 325058, (some ⟨(-192242), (-88151), (-6410), 0⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-145), 274610, (some ⟨(-187688), (-104893), (-20602), 25981⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-145), 274610, (some ⟨(-187688), (-104893), (-20602), 25981⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-243), 119410, (some ⟨(-162021), (-240151), (-10118), 119058⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-243), 119410, (some ⟨(-162021), (-240151), (-10118), 119058⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-347), 50898, (some ⟨(-173815), 66039, 0, (-40970)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-347), 50898, (some ⟨(-173815), 66039, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlllll : Staircase := (.node (.node (.node .empty ⟨(-85), 361289, (some ⟨(-177994), (-92465), (-9274), (-135)⟩)⟩ .empty) ⟨(-83), 363697, (some ⟨(-177598), (-92292), (-8542), (-1173)⟩)⟩ .empty) ⟨(-81), 366359, (some ⟨(-179110), (-80662), (-6068), (-7684)⟩)⟩ (.node .empty ⟨(-79), 368832, (some ⟨(-184199), (-59813), 0, (-20289)⟩)⟩ .empty))
private theorem g3rlllll_ok : g3rlllll.pass checker3 = true := by decide +kernel
def g3rllllr : Staircase := (.node (.node (.node .empty ⟨(-75), 373741, (some ⟨(-182656), (-57579), 0, (-21381)⟩)⟩ .empty) ⟨(-73), 376118, (some ⟨(-181906), (-56581), 0, (-21874)⟩)⟩ .empty) ⟨(-71), 378554, (some ⟨(-181101), (-56268), 0, (-22154)⟩)⟩ (.node .empty ⟨(-69), 380970, (some ⟨(-180241), (-56407), 0, (-22297)⟩)⟩ .empty))
private theorem g3rllllr_ok : g3rllllr.pass checker3 = true := by decide +kernel
def g3rllll : Staircase := .node g3rlllll ⟨(-77), 371306, (some ⟨(-183420), (-58654), 0, (-20853)⟩)⟩ g3rllllr
private theorem g3rllll_point : checker3 ⟨(-77), 371306, (some ⟨(-183420), (-58654), 0, (-20853)⟩)⟩ = true := by decide +kernel
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllll_point,g3rlllll_ok⟩,g3rllllr_ok⟩
def g3rlllr : Staircase := (.node (.node (.node (.node .empty ⟨(-65), 385671, (some ⟨(-178779), (-54709), 0, (-23145)⟩)⟩ .empty) ⟨(-64), 386824, (some ⟨(-178419), (-54320), 0, (-23342)⟩)⟩ .empty) ⟨(-63), 387964, (some ⟨(-178061), (-53945), 0, (-23533)⟩)⟩ (.node .empty ⟨(-62), 389272, (some ⟨(-176952), (-58068), 0, (-22448)⟩)⟩ .empty)) ⟨(-61), 390421, (some ⟨(-176565), (-57676), 0, (-22648)⟩)⟩ (.node (.node .empty ⟨(-60), 391577, (some ⟨(-176039), (-58080), 0, (-22622)⟩)⟩ .empty) ⟨(-59), 392728, (some ⟨(-175651), (-57703), 0, (-22816)⟩)⟩ (.node .empty ⟨(-58), 393871, (some ⟨(-175264), (-57338), 0, (-23005)⟩)⟩ .empty)))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-67), 383329, (some ⟨(-179505), (-55529), 0, (-22733)⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-67), 383329, (some ⟨(-179505), (-55529), 0, (-22733)⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node (.node .empty ⟨(-56), 396185, (some ⟨(-172614), (-65667), 0, (-20852)⟩)⟩ .empty) ⟨(-55), 397289, (some ⟨(-171894), (-66555), 0, (-20700)⟩)⟩ .empty) ⟨(-54), 398410, (some ⟨(-171437), (-66164), 0, (-20907)⟩)⟩ (.node .empty ⟨(-53), 399510, (some ⟨(-170800), (-66597), 0, (-20883)⟩)⟩ .empty)) ⟨(-52), 400604, (some ⟨(-170341), (-66221), 0, (-21083)⟩)⟩ (.node (.node .empty ⟨(-51), 401706, (some ⟨(-169721), (-66542), 0, (-21090)⟩)⟩ .empty) ⟨(-50), 402797, (some ⟨(-169259), (-66181), 0, (-21284)⟩)⟩ (.node .empty ⟨(-49), 403890, (some ⟨(-168632), (-66500), 0, (-21291)⟩)⟩ .empty)))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node (.node .empty ⟨(-47), 406041, (some ⟨(-167506), (-66579), 0, (-21456)⟩)⟩ .empty) ⟨(-46), 407117, (some ⟨(-167040), (-66247), 0, (-21638)⟩)⟩ .empty) ⟨(-45), 408172, (some ⟨(-166427), (-66456), 0, (-21673)⟩)⟩ (.node .empty ⟨(-44), 409133, (some ⟨(-169100), (-60044), 2889, (-26260)⟩)⟩ .empty)) ⟨(-43), 410161, (some ⟨(-168526), (-60041), 2812, (-26270)⟩)⟩ (.node (.node .empty ⟨(-42), 411184, (some ⟨(-167952), (-60039), 2735, (-26279)⟩)⟩ .empty) ⟨(-41), 412242, (some ⟨(-167074), (-60879), 2554, (-25968)⟩)⟩ (.node .empty ⟨(-40), 413004, (some ⟨(-172623), (-67492), 6280, (-20196)⟩)⟩ .empty)))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-48), 404980, (some ⟨(-168168), (-66154), 0, (-21479)⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-48), 404980, (some ⟨(-168168), (-66154), 0, (-21479)⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-57), 395059, (some ⟨(-173065), (-66071), 0, (-20640)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-57), 395059, (some ⟨(-173065), (-66071), 0, (-20640)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node (.node .empty ⟨(-38), 414873, (some ⟨(-171638), (-69203), 6260, (-19315)⟩)⟩ .empty) ⟨(-37), 415783, (some ⟨(-172338), (-71606), 7008, (-17608)⟩)⟩ .empty) ⟨(-36), 416608, (some ⟨(-176634), (-76895), 9903, (-13027)⟩)⟩ (.node .empty ⟨(-35), 417359, (some ⟨(-182107), (-83539), 13500, (-7314)⟩)⟩ .empty)) ⟨(-34), 418175, (some ⟨(-181818), (-84651), 13538, (-6718)⟩)⟩ (.node (.node .empty ⟨(-33), 419011, (some ⟨(-181525), (-85770), 13573, (-6118)⟩)⟩ .empty) ⟨(-32), 419831, (some ⟨(-181248), (-86713), 13604, (-5601)⟩)⟩ (.node .empty ⟨(-31), 420654, (some ⟨(-181472), (-88556), 13967, (-4416)⟩)⟩ .empty)))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-29), 422295, (some ⟨(-181898), (-94118), 14781, (-1051)⟩)⟩ .empty) ⟨(-28), 423080, (some ⟨(-181139), (-95482), 14559, (-478)⟩)⟩ .empty) ⟨(-27), 423841, (some ⟨(-180609), (-96494), 14441, 0⟩)⟩ (.node .empty ⟨(-26), 424586, (some ⟨(-180008), (-96658), 14232, 0⟩)⟩ .empty)) ⟨(-25), 425336, (some ⟨(-179172), (-96974), 13904, 0⟩)⟩ (.node (.node .empty ⟨(-23), 426828, (some ⟨(-177762), (-97403), 13386, 0⟩)⟩ .empty) ⟨(-21), 428285, (some ⟨(-177361), (-97180), 13370, 0⟩)⟩ (.node .empty ⟨(-19), 429723, (some ⟨(-176918), (-97021), 13318, 0⟩)⟩ .empty)))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-30), 421501, (some ⟨(-182570), (-92693), 14952, (-1680)⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-30), 421501, (some ⟨(-182570), (-92693), 14952, (-1680)⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-15), 432610, (some ⟨(-175143), (-97251), 12764, 0⟩)⟩ .empty) ⟨(-13), 433996, (some ⟨(-183176), (-109331), 17571, 9341⟩)⟩ .empty) ⟨(-10), 435861, (some ⟨(-186649), (-120066), 19909, 16620⟩)⟩ (.node .empty ⟨(-6), 438177, (some ⟨(-189412), (-137295), 21996, 27567⟩)⟩ .empty)) ⟨0, 441278, (some ⟨(-187290), (-165035), 21399, 44099⟩)⟩ (.node (.node .empty ⟨10, 445607, (some ⟨(-181975), (-190883), 17702, 60522⟩)⟩ .empty) ⟨24, 450929, (some ⟨(-173707), (-212659), 10353, 76522⟩)⟩ (.node .empty ⟨35, 456303, (some ⟨(-160123), (-219156), 0, 81844⟩)⟩ .empty)))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node (.node .empty ⟨51, 472224, (some ⟨(-142078), (-237389), (-12124), 91257⟩)⟩ .empty) ⟨57, 478770, (some ⟨(-134088), (-242589), (-17323), 94235⟩)⟩ .empty) ⟨62, 484449, (some ⟨(-127919), (-244951), (-20959), 95159⟩)⟩ (.node .empty ⟨66, 489130, (some ⟨(-122971), (-243898), (-23523), 93986⟩)⟩ .empty)) ⟨70, 493884, (some ⟨(-118146), (-242543), (-25919), 92694⟩)⟩ (.node (.node .empty ⟨74, 498710, (some ⟨(-112785), (-241909), (-28841), 92370⟩)⟩ .empty) ⟨77, 502244, (some ⟨(-109471), (-237447), (-29984), 89217⟩)⟩ (.node .empty ⟨80, 505805, (some ⟨(-106389), (-234634), (-31078), 87084⟩)⟩ .empty)))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨44, 465001, (some ⟨(-151005), (-232264), (-6400), 88893⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨44, 465001, (some ⟨(-151005), (-232264), (-6400), 88893⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨(-17), 431181, (some ⟨(-175750), (-97293), 12908, 0⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-17), 431181, (some ⟨(-175750), (-97293), 12908, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-39), 413938, (some ⟨(-172169), (-68379), 6293, (-19726)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-39), 413938, (some ⟨(-172169), (-68379), 6293, (-19726)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node (.node .empty ⟨86, 512831, (some ⟨(-100602), (-221630), (-32189), 78438⟩)⟩ .empty) ⟨89, 516441, (some ⟨(-98085), (-219667), (-32830), 76754⟩)⟩ .empty) ⟨91, 518733, (some ⟨(-96852), (-212810), (-32335), 72149⟩)⟩ (.node .empty ⟨93, 521086, (some ⟨(-94444), (-211370), (-33407), 71576⟩)⟩ .empty)) ⟨95, 523277, (some ⟨(-92958), (-205411), (-33230), 67831⟩)⟩ (.node (.node .empty ⟨97, 525643, (some ⟨(-92078), (-203659), (-32857), 66022⟩)⟩ .empty) ⟨99, 527995, (some ⟨(-90822), (-202347), (-32854), 64747⟩)⟩ (.node .empty ⟨100, 529156, (some ⟨(-90351), (-201557), (-32686), 63917⟩)⟩ .empty)))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node (.node .empty ⟨102, 531539, (some ⟨(-88998), (-200419), (-32757), 62813⟩)⟩ .empty) ⟨103, 532694, (some ⟨(-89252), (-196637), (-31640), 59817⟩)⟩ .empty) ⟨104, 533785, (some ⟨(-88675), (-189273), (-30996), 55583⟩)⟩ (.node .empty ⟨105, 534953, (some ⟨(-88973), (-183328), (-29666), 51483⟩)⟩ .empty)) ⟨106, 536126, (some ⟨(-88765), (-177021), (-28786), 47633⟩)⟩ (.node (.node .empty ⟨107, 537255, (some ⟨(-88625), (-173955), (-28110), 45435⟩)⟩ .empty) ⟨108, 538179, (some ⟨(-89481), (-164958), (-26016), 39435⟩)⟩ (.node .empty ⟨109, 539014, (some ⟨(-89959), (-155183), (-24227), 33412⟩)⟩ .empty)))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨101, 530345, (some ⟨(-89584), (-201071), (-32815), 63479⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨101, 530345, (some ⟨(-89584), (-201071), (-32815), 63479⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node (.node .empty ⟨111, 541135, (some ⟨(-90597), (-152623), (-22293), 30229⟩)⟩ .empty) ⟨112, 542169, (some ⟨(-89971), (-152250), (-22266), 29830⟩)⟩ .empty) ⟨113, 543197, (some ⟨(-89560), (-151687), (-22017), 29163⟩)⟩ (.node .empty ⟨114, 544209, (some ⟨(-88671), (-151572), (-22251), 29103⟩)⟩ .empty)) ⟨115, 545236, (some ⟨(-87639), (-151589), (-22631), 29225⟩)⟩ (.node (.node .empty ⟨116, 546250, (some ⟨(-86758), (-151471), (-22860), 29165⟩)⟩ .empty) ⟨117, 547265, (some ⟨(-85807), (-151419), (-23161), 29197⟩)⟩ (.node .empty ⟨118, 548283, (some ⟨(-84990), (-150523), (-23272), 28713⟩)⟩ .empty)))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node (.node .empty ⟨120, 550296, (some ⟨(-83612), (-144934), (-22978), 25730⟩)⟩ .empty) ⟨121, 551275, (some ⟨(-82873), (-142727), (-22936), 24592⟩)⟩ .empty) ⟨122, 552239, (some ⟨(-82211), (-140577), (-22831), 23433⟩)⟩ (.node .empty ⟨123, 553059, (some ⟨(-81811), (-134389), (-22192), 20163⟩)⟩ .empty)) ⟨124, 554024, (some ⟨(-81452), (-129328), (-21611), 17430⟩)⟩ (.node (.node .empty ⟨125, 554978, (some ⟨(-81146), (-123581), (-20940), 14359⟩)⟩ .empty) ⟨126, 555911, (some ⟨(-81853), (-106973), (-18555), 5445⟩)⟩ (.node .empty ⟨127, 556817, (some ⟨(-82061), (-96750), (-17139), 0⟩)⟩ .empty)))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨119, 549301, (some ⟨(-84052), (-150443), (-23563), 28731⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨119, 549301, (some ⟨(-84052), (-150443), (-23563), 28731⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨110, 540079, (some ⟨(-89885), (-154262), (-23665), 32319⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨110, 540079, (some ⟨(-89885), (-154262), (-23665), 32319⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node (.node .empty ⟨129, 558588, (some ⟨(-80574), (-96158), (-17608), 0⟩)⟩ .empty) ⟨130, 559474, (some ⟨(-79735), (-95660), (-17929), 0⟩)⟩ .empty) ⟨131, 560356, (some ⟨(-79186), (-95708), (-18002), 0⟩)⟩ (.node .empty ⟨132, 561213, (some ⟨(-79106), (-96696), (-17656), 0⟩)⟩ .empty)) ⟨133, 562085, (some ⟨(-78267), (-96195), (-17975), 0⟩)⟩ (.node (.node .empty ⟨134, 562954, (some ⟨(-77650), (-96132), (-18097), 0⟩)⟩ .empty) ⟨135, 563816, (some ⟨(-77083), (-96174), (-18173), 0⟩)⟩ (.node .empty ⟨137, 565543, (some ⟨(-75718), (-95752), (-18540), 0⟩)⟩ .empty)))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node (.node .empty ⟨141, 568929, (some ⟨(-73492), (-96071), (-18768), 0⟩)⟩ .empty) ⟨143, 570602, (some ⟨(-72355), (-96238), (-18879), 0⟩)⟩ .empty) ⟨145, 572258, (some ⟨(-71003), (-95842), (-19219), 0⟩)⟩ (.node .empty ⟨147, 573913, (some ⟨(-69678), (-95490), (-19534), 0⟩)⟩ .empty)) ⟨149, 575602, (some ⟨(-68290), (-94907), (-19934), 0⟩)⟩ (.node (.node .empty ⟨151, 577377, (some ⟨(-67191), (-95225), (-19976), 0⟩)⟩ .empty) ⟨153, 579028, (some ⟨(-67852), (-86234), (-18313), (-4822)⟩)⟩ (.node .empty ⟨155, 580623, (some ⟨(-68885), (-77893), (-16273), (-9683)⟩)⟩ .empty)))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨139, 567254, (some ⟨(-74274), (-95104), (-18994), 0⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨139, 567254, (some ⟨(-74274), (-95104), (-18994), 0⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node (.node .empty ⟨159, 583595, (some ⟨(-72122), (-73263), (-10079), (-17177)⟩)⟩ .empty) ⟨161, 584929, (some ⟨(-70698), (-73885), (-10402), (-16780)⟩)⟩ .empty) ⟨163, 586261, (some ⟨(-69421), (-74040), (-10594), (-16589)⟩)⟩ (.node .empty ⟨165, 587553, (some ⟨(-69920), (-69673), (-9174), (-18727)⟩)⟩ .empty)) ⟨168, 589384, (some ⟨(-70475), (-63866), (-7290), (-21567)⟩)⟩ (.node (.node .empty ⟨171, 590835, (some ⟨(-72790), (-61520), (-2662), (-26538)⟩)⟩ .empty) ⟨175, 593083, (some ⟨(-70310), (-61417), (-2971), (-26298)⟩)⟩ (.node .empty ⟨180, 595994, (some ⟨(-67887), (-59483), (-2873), (-26768)⟩)⟩ .empty)))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node (.node .empty ⟨196, 603915, (some ⟨(-58779), (-58260), (-3974), (-26061)⟩)⟩ .empty) ⟨209, 609634, (some ⟨(-52800), (-55079), (-4164), (-26526)⟩)⟩ .empty) ⟨225, 615432, (some ⟨(-46360), (-52519), (-4254), (-26230)⟩)⟩ (.node .empty ⟨247, 622044, (some ⟨(-44293), (-58363), (-976), (-18066)⟩)⟩ .empty)) ⟨285, 630147, (some ⟨(-40691), (-78010), 0, 0⟩)⟩ (.node (.node .empty ⟨326, 638953, (some ⟨(-24084), (-84767), (-6388), 708⟩)⟩ .empty) ⟨363, 648309, (some ⟨(-4631), (-82681), (-14093), 0⟩)⟩ (.node .empty ⟨401, 656962, (some ⟨6709, (-50915), (-14373), (-16284)⟩)⟩ .empty)))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨187, 599597, (some ⟨(-63836), (-58994), (-3344), (-26463)⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨187, 599597, (some ⟨(-63836), (-58994), (-3344), (-26463)⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨157, 582165, (some ⟨(-72424), (-73110), (-11064), (-16212)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨157, 582165, (some ⟨(-72424), (-73110), (-11064), (-16212)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨128, 557706, (some ⟨(-81209), (-96263), (-17462), 0⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨128, 557706, (some ⟨(-81209), (-96263), (-17462), 0⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨83, 509394, (some ⟨(-103564), (-230861), (-31833), 84280⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨83, 509394, (some ⟨(-103564), (-230861), (-31833), 84280⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-87), 358633, (some ⟨(-179438), (-91916), (-8752), (-497)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-87), 358633, (some ⟨(-179438), (-91916), (-8752), (-497)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 11 c d
def g4lll : Staircase := (.node (.node (.node (.node .empty ⟨(-443), (-44949), (some ⟨(-113369), (-28207), 8051, (-13299)⟩)⟩ .empty) ⟨(-369), (-3386), (some ⟨(-114700), (-113350), (-6697), 43372⟩)⟩ .empty) ⟨(-322), 38595, (some ⟨(-116542), (-84513), (-27846), 37980⟩)⟩ (.node .empty ⟨(-290), 77731, (some ⟨(-138237), (-35247), (-18175), 0⟩)⟩ .empty)) ⟨(-267), 106782, (some ⟨(-151703), (-21988), (-10916), (-13716)⟩)⟩ (.node (.node .empty ⟨(-249), 128433, (some ⟨(-158335), (-14755), (-7657), (-20575)⟩)⟩ .empty) ⟨(-235), 144614, (some ⟨(-162251), (-12802), (-6065), (-23468)⟩)⟩ (.node .empty ⟨(-224), 157886, (some ⟨(-165165), (-11666), (-4659), (-25692)⟩)⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-207), 176222, (some ⟨(-170743), (-9514), 0, (-31538)⟩)⟩ .empty) ⟨(-200), 184306, (some ⟨(-171003), (-10077), 0, (-31696)⟩)⟩ (.node .empty ⟨(-195), 190071, (some ⟨(-171115), (-10507), 0, (-31799)⟩)⟩ .empty)) ⟨(-190), 195841, (some ⟨(-171165), (-10960), 0, (-31893)⟩)⟩ (.node (.node .empty ⟨(-186), 200425, (some ⟨(-171163), (-11336), 0, (-31963)⟩)⟩ .empty) ⟨(-182), 204987, (some ⟨(-171127), (-11720), 0, (-32029)⟩)⟩ (.node .empty ⟨(-179), 208368, (some ⟨(-170904), (-13747), 0, (-31248)⟩)⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-215), 167165, (some ⟨(-170128), (-9055), (-204), (-31104)⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-215), 167165, (some ⟨(-170128), (-9055), (-204), (-31104)⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-173), 214947, (some ⟨(-170245), (-18014), 0, (-29682)⟩)⟩ .empty) ⟨(-170), 218037, (some ⟨(-169607), (-21656), 0, (-28266)⟩)⟩ (.node .empty ⟨(-168), 220130, (some ⟨(-169303), (-22745), 0, (-27952)⟩)⟩ .empty)) ⟨(-166), 222336, (some ⟨(-169150), (-22524), 0, (-28228)⟩)⟩ (.node (.node .empty ⟨(-164), 224560, (some ⟨(-168909), (-22892), 0, (-28240)⟩)⟩ .empty) ⟨(-162), 226982, (some ⟨(-172130), (-12837), 3570, (-36037)⟩)⟩ (.node .empty ⟨(-160), 229157, (some ⟨(-171998), (-13067), 3697, (-36184)⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-157), 232044, (some ⟨(-171495), (-15406), 4007, (-35679)⟩)⟩ .empty) ⟨(-156), 233119, (some ⟨(-171366), (-15436), 3976, (-35707)⟩)⟩ (.node .empty ⟨(-155), 234217, (some ⟨(-171182), (-16113), 4057, (-35570)⟩)⟩ .empty)) ⟨(-154), 235787, (some ⟨(-170711), (-20017), 4692, (-34609)⟩)⟩ (.node (.node .empty ⟨(-153), 236732, (some ⟨(-178392), (-29447), 9623, (-26796)⟩)⟩ .empty) ⟨(-152), 237520, (some ⟨(-178154), (-34016), 9845, (-24557)⟩)⟩ (.node .empty ⟨(-151), 238471, (some ⟨(-178245), (-34420), 9926, (-24324)⟩)⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-158), 230938, (some ⟨(-171686), (-14428), 3870, (-35897)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-158), 230938, (some ⟨(-171686), (-14428), 3870, (-35897)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-176), 211740, (some ⟨(-170738), (-14593), 0, (-31055)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-176), 211740, (some ⟨(-170738), (-14593), 0, (-31055)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-147), 241669, (some ⟨(-182729), (-68814), 14485, (-4196)⟩)⟩ .empty) ⟨(-145), 243317, (some ⟨(-182373), (-71667), 14365, (-2728)⟩)⟩ (.node .empty ⟨(-143), 244941, (some ⟨(-183056), (-76076), 14894, 0⟩)⟩ .empty)) ⟨(-140), 247270, (some ⟨(-182677), (-76215), 14559, 0⟩)⟩ (.node (.node .empty ⟨(-137), 249596, (some ⟨(-181762), (-76671), 13939, 0⟩)⟩ .empty) ⟨(-134), 251912, (some ⟨(-180974), (-77018), 13387, 0⟩)⟩ (.node .empty ⟨(-130), 255234, (some ⟨(-179633), (-77582), 12505, 0⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-120), 263696, (some ⟨(-175494), (-87622), 10197, 5228⟩)⟩ .empty) ⟨(-113), 269479, (some ⟨(-176964), (-94451), 10726, 10207⟩)⟩ (.node .empty ⟨(-104), 276651, (some ⟨(-183447), (-116221), 13456, 25746⟩)⟩ .empty)) ⟨(-91), 285828, (some ⟨(-175655), (-157134), 6227, 52824⟩)⟩ (.node (.node .empty ⟨(-78), 295649, (some ⟨(-171086), (-159902), 0, 56780⟩)⟩ .empty) ⟨(-66), 307863, (some ⟨(-155983), (-142784), (-10698), 46563⟩)⟩ (.node .empty ⟨(-55), 321209, (some ⟨(-147050), (-132658), (-16756), 40790⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-125), 259445, (some ⟨(-177032), (-83280), 11121, 2785⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-125), 259445, (some ⟨(-177032), (-83280), 11121, 2785⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-35), 346136, (some ⟨(-145700), (-97906), (-12015), 13213⟩)⟩ .empty) ⟨(-26), 356602, (some ⟨(-142747), (-82433), (-11574), 3603⟩)⟩ (.node .empty ⟨(-17), 367114, (some ⟨(-141736), (-79844), (-10352), 0⟩)⟩ .empty)) ⟨(-8), 377422, (some ⟨(-138480), (-81450), (-11093), 0⟩)⟩ (.node (.node .empty ⟨1, 387584, (some ⟨(-134150), (-81150), (-12696), 0⟩)⟩ .empty) ⟨10, 397492, (some ⟨(-131841), (-74872), (-12025), (-4262)⟩)⟩ (.node .empty ⟨19, 407259, (some ⟨(-129977), (-72578), (-10736), (-7310)⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨41, 429117, (some ⟨(-126634), (-64428), (-4055), (-18600)⟩)⟩ .empty) ⟨54, 441831, (some ⟨(-120623), (-62070), (-4110), (-20476)⟩)⟩ (.node .empty ⟨70, 455655, (some ⟨(-117327), (-44467), (-422), (-30692)⟩)⟩ .empty)) ⟨90, 471787, (some ⟨(-109661), (-43037), 0, (-31512)⟩)⟩ (.node (.node .empty ⟨118, 492620, (some ⟨(-98082), (-44081), 0, (-31579)⟩)⟩ .empty) ⟨166, 519460, (some ⟨(-84736), (-88018), 457, 0⟩)⟩ (.node .empty ⟨233, 551715, (some ⟨(-51806), (-85013), (-12789), 0⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨29, 417326, (some ⟨(-128915), (-68403), (-7499), (-12865)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨29, 417326, (some ⟨(-128915), (-68403), (-7499), (-12865)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-45), 333892, (some ⟨(-144333), (-124084), (-17286), 33413⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-45), 333892, (some ⟨(-144333), (-124084), (-17286), 33413⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-149), 239656, (some ⟨(-180295), (-50004), 12076, (-15308)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-149), 239656, (some ⟨(-180295), (-50004), 12076, (-15308)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box013
