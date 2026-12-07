module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box012
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨0,2500,11000,12000⟩
def d : ℤ := 48
def c : ℤ := 40970
def checker1 := pointPass box start 0 9 c d
def g1llll : Staircase := (.node (.node (.node (.node .empty ⟨(-192), (-43245), (some ⟨1799, (-24669), (-1854), (-24169)⟩)⟩ .empty) ⟨(-165), (-41956), (some ⟨3221, (-41218), (-3361), (-12698)⟩)⟩ .empty) ⟨(-148), (-40450), (some ⟨5070, (-59098), (-5386), 0⟩)⟩ (.node .empty ⟨(-140), (-38907), (some ⟨9005, (-55785), (-10407), 389⟩)⟩ .empty)) ⟨(-136), (-37778), (some ⟨9999, (-61940), (-11555), 4953⟩)⟩ (.node (.node .empty ⟨(-132), (-36472), (some ⟨11146, (-69046), (-12881), 10222⟩)⟩ .empty) ⟨(-129), (-35359), (some ⟨12504, (-72741), (-14551), 13393⟩)⟩ (.node .empty ⟨(-127), (-34545), (some ⟨13242, (-77033), (-15409), 16601⟩)⟩ .empty)))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-123), (-32716), (some ⟨14923, (-84272), (-17624), 22662⟩)⟩ .empty) ⟨(-121), (-31678), (some ⟨15858, (-89550), (-18727), 26647⟩)⟩ (.node .empty ⟨(-119), (-30568), (some ⟨16873, (-95283), (-19926), 30977⟩)⟩ .empty)) ⟨(-117), (-29355), (some ⟨17961, (-98512), (-21546), 34223⟩)⟩ (.node (.node .empty ⟨(-115), (-28033), (some ⟨19123, (-101987), (-23293), 37724⟩)⟩ .empty) ⟨(-113), (-26597), (some ⟨20423, (-108921), (-24877), 43074⟩)⟩ (.node .empty ⟨(-111), (-25024), (some ⟨21845, (-116508), (-26610), 48928⟩)⟩ .empty)))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-125), (-33657), (some ⟨14062, (-79407), (-16606), 18988⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-125), (-33657), (some ⟨14062, (-79407), (-16606), 18988⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node (.node .empty ⟨(-107), (-21420), (some ⟨24875, (-125683), (-31289), 58247⟩)⟩ .empty) ⟨(-105), (-19356), (some ⟨26725, (-135033), (-33617), 65627⟩)⟩ .empty) ⟨(-104), (-18246), (some ⟨27721, (-140063), (-34869), 69598⟩)⟩ (.node .empty ⟨(-103), (-17079), (some ⟨28767, (-145350), (-36185), 73772⟩)⟩ .empty)) ⟨(-102), (-15855), (some ⟨29644, (-145918), (-37921), 75614⟩)⟩ (.node (.node .empty ⟨(-100), (-13221), (some ⟨31727, (-152288), (-41260), 82179⟩)⟩ .empty) ⟨(-98), (-10311), (some ⟨34296, (-164620), (-44601), 92151⟩)⟩ (.node .empty ⟨(-96), (-7081), (some ⟨36763, (-172134), (-48652), 100005⟩)⟩ .empty)))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-92), 492, (some ⟨42338, (-189020), (-58043), 117934⟩)⟩ .empty) ⟨(-90), 4932, (some ⟨45498, (-198538), (-63496), 128196⟩)⟩ (.node .empty ⟨(-88), 9909, (some ⟨48899, (-208611), (-69545), 139317⟩)⟩ .empty)) ⟨(-86), 15462, (some ⟨52642, (-219722), (-76269), 151640⟩)⟩ (.node (.node .empty ⟨(-84), 21709, (some ⟨55642, (-222570), (-83826), 160094⟩)⟩ .empty) ⟨(-82), 28722, (some ⟨60826, (-233572), (-92854), 173310⟩)⟩ (.node .empty ⟨(-80), 36614, (some ⟨65586, (-246941), (-102167), 189243⟩)⟩ .empty)))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-94), (-3501), (some ⟨39452, (-180353), (-53113), 108628⟩)⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-94), (-3501), (some ⟨39452, (-180353), (-53113), 108628⟩)⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-109), (-23304), (some ⟨23305, (-120916), (-28853), 53398⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-109), (-23304), (some ⟨23305, (-120916), (-28853), 53398⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node (.node .empty ⟨(-76), 55555, (some ⟨72638, (-253601), (-123478), 212641⟩)⟩ .empty) ⟨(-74), 66899, (some ⟨73988, (-244926), (-135103), 218823⟩)⟩ .empty) ⟨(-72), 79694, (some ⟨75764, (-234623), (-148288), 224591⟩)⟩ (.node .empty ⟨(-70), 94118, (some ⟨78751, (-236253), (-162784), 239277⟩)⟩ .empty)) ⟨(-68), 110345, (some ⟨75667, (-213648), (-176119), 240243⟩)⟩ (.node (.node .empty ⟨(-67), 119190, (some ⟨73711, (-202178), (-183046), 240993⟩)⟩ .empty) ⟨(-66), 128548, (some ⟨71477, (-190605), (-190165), 241946⟩)⟩ (.node .empty ⟨(-65), 138426, (some ⟨65717, (-168221), (-195801), 236020⟩)⟩ .empty)))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-63), 159798, (some ⟨53718, (-125779), (-207618), 225781⟩)⟩ .empty) ⟨(-62), 171305, (some ⟨44314, (-97788), (-211937), 215993⟩)⟩ (.node .empty ⟨(-61), 183362, (some ⟨34696, (-73199), (-216252), 208613⟩)⟩ .empty)) ⟨(-60), 195967, (some ⟨22977, (-45954), (-219456), 199118⟩)⟩ (.node (.node .empty ⟨(-59), 209133, (some ⟨10633, (-19822), (-222420), 190120⟩)⟩ .empty) ⟨(-58), 222901, (some ⟨2082, (-3634), (-228151), 188729⟩)⟩ (.node .empty ⟨(-57), 237479, (some ⟨0, 0, (-238869), 197899⟩)⟩ .empty)))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-64), 148835, (some ⟨60188, (-146292), (-201899), 230277⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-64), 148835, (some ⟨60188, (-146292), (-201899), 230277⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node (.node .empty ⟨(-55), 269900, (some ⟨0, 0, (-265886), 224916⟩)⟩ .empty) ⟨(-54), 287956, (some ⟨0, 0, (-280933), 239963⟩)⟩ .empty) ⟨(-53), 307401, (some ⟨0, 0, (-297137), 256167⟩)⟩ (.node .empty ⟨(-52), 320126, (some ⟨(-318918), 173955, (-40970), 0⟩)⟩ .empty)) ⟨(-51), 330713, none⟩ (.node (.node .empty ⟨(-50), 338614, none⟩ .empty) ⟨(-49), 346687, none⟩ (.node .empty ⟨(-48), 354933, none⟩ .empty)))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-46), 371947, none⟩ .empty) ⟨(-45), 380713, none⟩ (.node .empty ⟨(-44), 389650, none⟩ .empty)) ⟨(-43), 398757, none⟩ (.node (.node .empty ⟨(-42), 408031, none⟩ .empty) ⟨(-41), 417468, none⟩ (.node .empty ⟨(-40), 424351, (some ⟨(-483010), 54380, 40970, 0⟩)⟩ .empty)))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-47), 363354, none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-47), 363354, none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-56), 253111, (some ⟨0, 0, (-251895), 210925⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-56), 253111, (some ⟨0, 0, (-251895), 210925⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-78), 45513, (some ⟨69093, (-250326), (-112321), 200478⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-78), 45513, (some ⟨69093, (-250326), (-112321), 200478⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node (.node .empty ⟨(-38), 435415, (some ⟨(-502933), (-125733), 84338, 53846⟩)⟩ .empty) ⟨(-37), 438455, (some ⟨(-507880), (-202666), 99322, 81680⟩)⟩ .empty) ⟨(-36), 441144, (some ⟨(-509399), (-249318), 105782, 100858⟩)⟩ (.node .empty ⟨(-35), 443425, (some ⟨(-509652), (-286915), 109782, 117306⟩)⟩ .empty)) ⟨(-34), 445388, (some ⟨(-505254), (-315697), 109758, 128685⟩)⟩ (.node (.node .empty ⟨(-33), 447125, (some ⟨(-504244), (-342275), 111184, 141336⟩)⟩ .empty) ⟨(-32), 448695, (some ⟨(-502903), (-366240), 111970, 153148⟩)⟩ (.node .empty ⟨(-31), 450130, (some ⟨(-497468), (-382490), 109613, 159538⟩)⟩ .empty)))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-28), 453947, (some ⟨(-492986), (-432926), 108997, 186097⟩)⟩ .empty) ⟨(-26), 456254, (some ⟨(-489808), (-461824), 107815, 202013⟩)⟩ (.node .empty ⟨(-24), 458478, (some ⟨(-486871), (-487286), 106417, 216365⟩)⟩ .empty)) ⟨(-22), 460659, (some ⟨(-478869), (-507671), 101617, 226436⟩)⟩ (.node (.node .empty ⟨(-20), 462859, (some ⟨(-476033), (-529925), 99889, 239340⟩)⟩ .empty) ⟨(-18), 465104, (some ⟨(-467718), (-548291), 94596, 248597⟩)⟩ (.node .empty ⟨(-16), 467435, (some ⟨(-464337), (-571154), 92286, 262204⟩)⟩ .empty)))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-30), 451468, (some ⟨(-496077), (-400301), 109624, 168730⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-30), 451468, (some ⟨(-496077), (-400301), 109624, 168730⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node (.node .empty ⟨(-12), 472525, (some ⟨(-457974), (-617238), 87737, 289614⟩)⟩ .empty) ⟨(-10), 475329, (some ⟨(-448996), (-636414), 81730, 299641⟩)⟩ .empty) ⟨(-8), 478366, (some ⟨(-439252), (-657256), 75124, 310894⟩)⟩ (.node .empty ⟨(-6), 481679, (some ⟨(-435263), (-684917), 72124, 327373⟩)⟩ .empty)) ⟨(-4), 485341, (some ⟨(-430716), (-715651), 68677, 345775⟩)⟩ (.node (.node .empty ⟨(-2), 489404, (some ⟨(-420329), (-741243), 61644, 359572⟩)⟩ .empty) ⟨(-1), 491596, (some ⟨(-411239), (-752189), 55552, 365117⟩)⟩ (.node .empty ⟨0, 493921, (some ⟨(-409023), (-769925), 53951, 375298⟩)⟩ .empty)))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨2, 499045, (some ⟨(-396595), (-802472), 45430, 393562⟩)⟩ .empty) ⟨3, 501817, (some ⟨(-393728), (-823645), 43352, 405765⟩)⟩ (.node .empty ⟨4, 504730, (some ⟨(-382939), (-838792), 36005, 414222⟩)⟩ .empty)) ⟨5, 507804, (some ⟨(-379516), (-862269), 33514, 427809⟩)⟩ (.node (.node .empty ⟨6, 511048, (some ⟨(-370865), (-875331), 28242, 433554⟩)⟩ .empty) ⟨7, 514448, (some ⟨(-361979), (-888900), 22858, 439584⟩)⟩ (.node .empty ⟨8, 518006, (some ⟨(-357809), (-915587), 19867, 454954⟩)⟩ .empty)))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨1, 496407, (some ⟨(-406653), (-788877), 52239, 386178⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨1, 496407, (some ⟨(-406653), (-788877), 52239, 386178⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-14), 469896, (some ⟨(-461410), (-593241), 90223, 275249⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-14), 469896, (some ⟨(-461410), (-593241), 90223, 275249⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node (.node .empty ⟨10, 525677, (some ⟨(-335303), (-950556), 5268, 473755⟩)⟩ .empty) ⟨11, 529764, (some ⟨(-330093), (-980865), 1542, 491257⟩)⟩ .empty) ⟨12, 534111, (some ⟨(-325941), (-1000672), 0, 499331⟩)⟩ (.node .empty ⟨13, 538818, (some ⟨(-325151), (-1032134), 0, 515191⟩)⟩ .empty)) ⟨14, 543891, (some ⟨(-324208), (-1064481), 0, 531210⟩)⟩ (.node (.node .empty ⟨15, 549391, (some ⟨(-321280), (-1081131), 0, 535102⟩)⟩ .empty) ⟨16, 555309, (some ⟨(-320126), (-1114386), 0, 550905⟩)⟩ (.node .empty ⟨17, 561674, (some ⟨(-317784), (-1138246), 0, 559388⟩)⟩ .empty)))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨19, 575911, (some ⟨(-314557), (-1203055), 0, 587440⟩)⟩ .empty) ⟨20, 583838, (some ⟨(-311302), (-1219764), 0, 589796⟩)⟩ (.node .empty ⟨21, 592232, (some ⟨(-299621), (-1245578), (-6356), 601304⟩)⟩ .empty)) ⟨22, 600931, (some ⟨(-282136), (-1250609), (-15247), 599781⟩)⟩ (.node (.node .empty ⟨23, 609896, (some ⟨(-264614), (-1255593), (-23943), 598432⟩)⟩ .empty) ⟨24, 619089, (some ⟨(-242403), (-1239033), (-34187), 584193⟩)⟩ (.node .empty ⟨25, 628479, (some ⟨(-220766), (-1222581), (-43764), 570536⟩)⟩ .empty)))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨18, 568542, (some ⟨(-315649), (-1164378), 0, 569154⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨18, 568542, (some ⟨(-315649), (-1164378), 0, 569154⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node (.node .empty ⟨27, 647727, (some ⟨(-173638), (-1195391), (-65315), 550755⟩)⟩ .empty) ⟨28, 657473, (some ⟨(-150700), (-1160147), (-73647), 527658⟩)⟩ .empty) ⟨29, 667223, (some ⟨(-126481), (-1108379), (-81267), 495903⟩)⟩ (.node .empty ⟨30, 676892, (some ⟨(-98988), (-1064110), (-91609), 471934⟩)⟩ .empty)) ⟨31, 686391, (some ⟨(-77016), (-1003237), (-96466), 436791⟩)⟩ (.node (.node .empty ⟨32, 695634, (some ⟨(-56082), (-933846), (-99671), 397978⟩)⟩ .empty) ⟨33, 704506, (some ⟨(-36868), (-859518), (-101110), 357554⟩)⟩ (.node .empty ⟨34, 712897, (some ⟨(-19250), (-773325), (-100217), 312010⟩)⟩ .empty)))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨36, 727764, (some ⟨8127, (-581058), (-90841), 214660⟩)⟩ .empty) ⟨37, 734013, (some ⟨16934, (-485938), (-82919), 168534⟩)⟩ (.node .empty ⟨38, 739323, (some ⟨24300, (-385243), (-73501), 122496⟩)⟩ .empty)) ⟨39, 743626, (some ⟨25201, (-287168), (-59937), 77635⟩)⟩ (.node (.node .empty ⟨40, 746880, (some ⟨22513, (-196099), (-44830), 37544⟩)⟩ .empty) ⟨41, 749418, (some ⟨24979, (-179624), (-42932), 31379⟩)⟩ (.node .empty ⟨42, 751470, (some ⟨15689, (-101211), (-24428), 0⟩)⟩ .empty)))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨35, 720692, (some ⟨(-3876), (-674613), (-96442), 261338⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨35, 720692, (some ⟨(-3876), (-674613), (-96442), 261338⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨26, 638046, (some ⟨(-194117), (-1211495), (-56971), 563260⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨26, 638046, (some ⟨(-194117), (-1211495), (-56971), 563260⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨9, 521765, (some ⟨(-348452), (-930706), 14248, 461885⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨9, 521765, (some ⟨(-348452), (-930706), 14248, 461885⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-39), 430942, (some ⟨(-492308), 0, 55244, 14274⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-39), 430942, (some ⟨(-492308), 0, 55244, 14274⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 9 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-256), (-86487), (some ⟨1795, (-24613), (-1849), (-24207)⟩)⟩ .empty) ⟨(-211), (-84498), (some ⟨1558, (-21508), (-2401), (-25534)⟩)⟩ .empty) ⟨(-191), (-82657), (some ⟨1769, (-28921), (-3768), (-19578)⟩)⟩ (.node (.node .empty ⟨(-181), (-81167), (some ⟨2065, (-32526), (-5641), (-15530)⟩)⟩ .empty) ⟨(-175), (-79613), (some ⟨1895, (-37590), (-6704), (-11240)⟩)⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-168), (-77440), (some ⟨1846, (-42722), (-8621), (-6088)⟩)⟩ .empty) ⟨(-165), (-76070), (some ⟨1691, (-46885), (-9397), (-2654)⟩)⟩ .empty) ⟨(-162), (-74566), (some ⟨1685, (-49222), (-10583), 0⟩)⟩ (.node .empty ⟨(-159), (-72825), (some ⟨2370, (-46737), (-12882), 0⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-171), (-78410), (some ⟨1941, (-39644), (-7846), (-8822)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-171), (-78410), (some ⟨1941, (-39644), (-7846), (-8822)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-153), (-68299), (some ⟨2970, (-40540), (-17716), 0⟩)⟩ .empty) ⟨(-150), (-65434), (some ⟨2704, (-40901), (-19781), 2336⟩)⟩ .empty) ⟨(-147), (-62167), (some ⟨2333, (-41339), (-22064), 4977⟩)⟩ (.node (.node .empty ⟨(-144), (-58389), (some ⟨2141, (-44984), (-24533), 9656⟩)⟩ .empty) ⟨(-141), (-53982), (some ⟨1564, (-45263), (-27459), 12899⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-135), (-43680), (some ⟨415, (-44157), (-34883), 19423⟩)⟩ .empty) ⟨(-132), (-37402), (some ⟨(-1078), (-38620), (-39236), 20513⟩)⟩ .empty) ⟨(-129), (-30021), (some ⟨(-2910), (-37326), (-43698), 24874⟩)⟩ (.node .empty ⟨(-127), (-24553), (some ⟨(-4335), (-35313), (-47061), 27400⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-138), (-49092), (some ⟨1453, (-43938), (-31310), 15273⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-138), (-49092), (some ⟨1453, (-43938), (-31310), 15273⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-156), (-70734), (some ⟨2819, (-43856), (-15262), 0⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-156), (-70734), (some ⟨2819, (-43856), (-15262), 0⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-123), (-12235), (some ⟨(-9979), (-20762), (-53737), 26855⟩)⟩ .empty) ⟨(-121), (-5213), (some ⟨(-13447), (-13327), (-57247), 26859⟩)⟩ .empty) ⟨(-119), 2442, (some ⟨(-17245), (-5609), (-60989), 26918⟩)⟩ (.node (.node .empty ⟨(-117), 10660, (some ⟨(-22864), 5639, (-64100), 24920⟩)⟩ .empty) ⟨(-115), 19823, (some ⟨(-26486), 10175, (-68828), 27858⟩)⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-113), 30029, (some ⟨(-29772), 11994, (-74414), 33444⟩)⟩ .empty) ⟨(-112), 35493, (some ⟨(-32099), 13671, (-77008), 36038⟩)⟩ .empty) ⟨(-111), 41333, (some ⟨(-33830), 14564, (-80273), 39303⟩)⟩ (.node .empty ⟨(-110), 47459, (some ⟨(-36073), 16068, (-83373), 42403⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-114), 24743, (some ⟨(-28632), 11695, (-71167), 30197⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-114), 24743, (some ⟨(-28632), 11695, (-71167), 30197⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-108), 60785, (some ⟨(-40554), 18885, (-90368), 49398⟩)⟩ .empty) ⟨(-107), 68015, (some ⟨(-42872), 20274, (-94247), 53277⟩)⟩ .empty) ⟨(-106), 73461, (some ⟨(-92891), 48204, (-57462), 16492⟩)⟩ (.node (.node .empty ⟨(-105), 78862, (some ⟨(-118080), 60707, (-40970), 0⟩)⟩ .empty) ⟨(-104), 84116, (some ⟨(-123375), 62165, (-40970), 0⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-102), 93682, (some ⟨(-161247), 81306, (-14993), (-25977)⟩)⟩ .empty) ⟨(-101), 97858, (some ⟨(-175795), 88676, (-5493), (-35477)⟩)⟩ .empty) ⟨(-100), 101820, (some ⟨(-180157), 90318, (-5121), (-35849)⟩)⟩ (.node .empty ⟨(-99), 105797, (some ⟨(-184670), 92218, (-4635), (-36335)⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-103), 89179, (some ⟨(-148737), 75189, (-22370), (-18600)⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-103), 89179, (some ⟨(-148737), 75189, (-22370), (-18600)⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-109), 53950, (some ⟨(-38173), 17324, (-86849), 45879⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-109), 53950, (some ⟨(-38173), 17324, (-86849), 45879⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-125), (-18671), (some ⟨(-6881), (-28004), (-50400), 26957⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-125), (-18671), (some ⟨(-6881), (-28004), (-50400), 26957⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-97), 114045, (some ⟨(-193489), 94638, (-4074), (-36896)⟩)⟩ .empty) ⟨(-96), 118249, (some ⟨(-198033), 95968, (-3717), (-37253)⟩)⟩ .empty) ⟨(-95), 122639, (some ⟨(-203130), 98598, (-2827), (-38143)⟩)⟩ (.node (.node .empty ⟨(-94), 127134, (some ⟨(-208992), 102996, (-1173), (-39797)⟩)⟩ .empty) ⟨(-93), 131507, (some ⟨(-214450), 105961, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-91), 140626, (some ⟨(-223280), 105961, 0, (-40970)⟩)⟩ .empty) ⟨(-90), 145324, (some ⟨(-227695), 105961, 0, (-40970)⟩)⟩ .empty) ⟨(-89), 150113, (some ⟨(-232110), 105961, 0, (-40970)⟩)⟩ (.node .empty ⟨(-88), 154995, (some ⟨(-236525), 105961, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-92), 136020, (some ⟨(-218865), 105961, 0, (-40970)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-92), 136020, (some ⟨(-218865), 105961, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-86), 165034, (some ⟨(-245355), 105961, 0, (-40970)⟩)⟩ .empty) ⟨(-85), 170191, (some ⟨(-249770), 105961, 0, (-40970)⟩)⟩ .empty) ⟨(-84), 175441, (some ⟨(-254185), 105961, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-83), 180796, (some ⟨(-268298), 40097, 19267, (-21703)⟩)⟩ .empty) ⟨(-82), 184779, (some ⟨(-275143), 23841, 24729, (-16241)⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-80), 192044, (some ⟨(-286819), (-29132), 38542, 0⟩)⟩ .empty) ⟨(-79), 195175, (some ⟨(-287400), (-32768), 38239, 0⟩)⟩ .empty) ⟨(-78), 198453, (some ⟨(-290527), (-39086), 39985, 2273⟩)⟩ (.node .empty ⟨(-77), 201543, (some ⟨(-293271), (-40585), 40549, 2962⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-81), 188815, (some ⟨(-282679), 0, 32282, (-8688)⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-81), 188815, (some ⟨(-282679), 0, 32282, (-8688)⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-87), 159968, (some ⟨(-240940), 105961, 0, (-40970)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-87), 159968, (some ⟨(-240940), 105961, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-75), 207586, (some ⟨(-296352), (-42687), 40162, 2750⟩)⟩ .empty) ⟨(-74), 210454, (some ⟨(-296066), (-73714), 42207, 17110⟩)⟩ .empty) ⟨(-73), 213578, (some ⟨(-295884), (-100169), 43836, 29513⟩)⟩ (.node (.node .empty ⟨(-72), 215750, (some ⟨(-291316), (-158181), 46409, 57033⟩)⟩ .empty) ⟨(-71), 217466, (some ⟨(-290250), (-179644), 47142, 67467⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-68), 222622, (some ⟨(-285601), (-239399), 47957, 97269⟩)⟩ .empty) ⟨(-66), 225907, (some ⟨(-284342), (-255803), 47278, 106216⟩)⟩ .empty) ⟨(-64), 229117, (some ⟨(-282138), (-273512), 46095, 115975⟩)⟩ (.node .empty ⟨(-62), 231913, (some ⟨(-280572), (-284746), 44630, 122788⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-70), 219272, (some ⟨(-288429), (-204473), 47757, 79642⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-70), 219272, (some ⟨(-288429), (-204473), 47757, 79642⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-57), 239548, (some ⟨(-271360), (-300361), 36407, 131908⟩)⟩ .empty) ⟨(-54), 245081, (some ⟨(-268270), (-313042), 32586, 140912⟩)⟩ .empty) ⟨(-51), 251093, (some ⟨(-264592), (-326857), 27987, 150978⟩)⟩ (.node .empty ⟨(-48), 257353, (some ⟨(-255685), (-335898), 19596, 157166⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-42), 272829, (some ⟨(-239760), (-366418), 2214, 180542⟩)⟩ .empty) ⟨(-40), 280996, (some ⟨(-241634), (-394240), 0, 202459⟩)⟩ .empty) ⟨(-38), 290612, (some ⟨(-245798), (-433688), (-1008), 233791⟩)⟩ (.node .empty ⟨(-36), 301908, (some ⟨(-239395), (-452630), (-9405), 248836⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-45), 264669, (some ⟨(-250722), (-353609), 13093, 170619⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-45), 264669, (some ⟨(-250722), (-353609), 13093, 170619⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-60), 234773, (some ⟨(-278770), (-293807), 42743, 128585⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-60), 234773, (some ⟨(-278770), (-293807), 42743, 128585⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-76), 204669, (some ⟨(-293320), (-41021), 39428, 1877⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-76), 204669, (some ⟨(-293320), (-41021), 39428, 1877⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-98), 109992, (some ⟨(-188676), 92303, (-4767), (-36203)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-98), 109992, (some ⟨(-188676), 92303, (-4767), (-36203)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-33), 320824, (some ⟨(-228752), (-447877), (-22404), 243685⟩)⟩ .empty) ⟨(-32), 327675, (some ⟨(-218724), (-445483), (-31061), 242659⟩)⟩ .empty) ⟨(-31), 334650, (some ⟨(-212933), (-435359), (-36334), 235111⟩)⟩ (.node (.node .empty ⟨(-30), 342204, (some ⟨(-208262), (-424478), (-40627), 227074⟩)⟩ .empty) ⟨(-29), 349864, (some ⟨(-204455), (-413035), (-44133), 218696⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-27), 365732, (some ⟨(-193188), (-399656), (-53858), 210880⟩)⟩ .empty) ⟨(-26), 373818, (some ⟨(-191973), (-387080), (-55064), 201599⟩)⟩ .empty) ⟨(-25), 381866, (some ⟨(-191995), (-373804), (-55192), 191560⟩)⟩ (.node .empty ⟨(-24), 390072, (some ⟨(-193163), (-360032), (-54303), 180885⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-28), 357645, (some ⟨(-195645), (-411434), (-51584), 219385⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-28), 357645, (some ⟨(-195645), (-411434), (-51584), 219385⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-22), 406068, (some ⟨(-199584), (-330229), (-48874), 156582⟩)⟩ .empty) ⟨(-21), 413863, (some ⟨(-204682), (-314530), (-44409), 143114⟩)⟩ .empty) ⟨(-20), 421319, (some ⟨(-211087), (-298299), (-38698), 128666⟩)⟩ (.node (.node .empty ⟨(-19), 428694, (some ⟨(-218387), (-282044), (-32039), 113680⟩)⟩ .empty) ⟨(-18), 435735, (some ⟨(-226650), (-265459), (-24316), 97875⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-16), 448784, (some ⟨(-243885), (-234582), (-7429), 66660⟩)⟩ .empty) ⟨(-15), 454640, (some ⟨(-248022), (-225437), (-2142), 56622⟩)⟩ .empty) ⟨(-14), 460510, (some ⟨(-247988), (-221274), 0, 51422⟩)⟩ (.node .empty ⟨(-13), 466366, (some ⟨(-245093), (-220348), 0, 49443⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-17), 442431, (some ⟨(-235274), (-249520), (-16020), 82085⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-17), 442431, (some ⟨(-235274), (-249520), (-16020), 82085⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-23), 398039, (some ⟨(-195737), (-345421), (-52169), 169170⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-23), 398039, (some ⟨(-195737), (-345421), (-52169), 169170⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨(-11), 477435, (some ⟨(-238809), (-219231), 0, 45916⟩)⟩ .empty) ⟨(-10), 482610, (some ⟨(-235460), (-218958), 0, 44325⟩)⟩ .empty) ⟨(-9), 487460, (some ⟨(-232055), (-218792), 0, 42824⟩)⟩ (.node (.node .empty ⟨(-8), 492148, (some ⟨(-228463), (-218833), 0, 41431⟩)⟩ .empty) ⟨(-7), 496647, (some ⟨(-224708), (-219045), 0, 40128⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨(-5), 505325, (some ⟨(-216787), (-219866), 0, 37750⟩)⟩ .empty) ⟨(-4), 509640, (some ⟨(-212544), (-220534), 0, 36687⟩)⟩ .empty) ⟨(-3), 513699, (some ⟨(-207616), (-214630), 0, 32912⟩)⟩ (.node .empty ⟨(-2), 517710, (some ⟨(-203070), (-196424), 1116, 23391⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨(-6), 500902, (some ⟨(-220841), (-219370), 0, 38897⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-6), 500902, (some ⟨(-220841), (-219370), 0, 38897⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨0, 525263, (some ⟨(-194338), (-171354), 2078, 10968⟩)⟩ .empty) ⟨1, 528925, (some ⟨(-190168), (-162766), 2157, 6930⟩)⟩ .empty) ⟨2, 532547, (some ⟨(-186001), (-156918), 1953, 4270⟩)⟩ (.node (.node .empty ⟨3, 536180, (some ⟨(-182024), (-151615), 1755, 1901⟩)⟩ .empty) ⟨4, 539725, (some ⟨(-178129), (-147316), 1486, 25⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨6, 546507, (some ⟨(-169485), (-145730), 0, (-400)⟩)⟩ .empty) ⟨7, 549999, (some ⟨(-165202), (-145034), (-753), (-530)⟩)⟩ .empty) ⟨8, 553530, (some ⟨(-161946), (-140444), (-754), (-2531)⟩)⟩ (.node .empty ⟨9, 556952, (some ⟨(-158532), (-137259), (-961), (-3848)⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨5, 543116, (some ⟨(-173701), (-146946), 671, 0⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨5, 543116, (some ⟨(-173701), (-146946), 671, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨(-1), 521520, (some ⟨(-198621), (-182547), 1735, 16405⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-1), 521520, (some ⟨(-198621), (-182547), 1735, 16405⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-12), 471990, (some ⟨(-242045), (-219664), 0, 47611⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-12), 471990, (some ⟨(-242045), (-219664), 0, 47611⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨11, 563483, (some ⟨(-152381), (-134973), (-867), (-3723)⟩)⟩ .empty) ⟨12, 566556, (some ⟨(-150234), (-137120), 0, (-1076)⟩)⟩ .empty) ⟨13, 569524, (some ⟨(-147257), (-137652), 0, 0⟩)⟩ (.node (.node .empty ⟨14, 572430, (some ⟨(-144474), (-136564), 0, 0⟩)⟩ .empty) ⟨15, 575245, (some ⟨(-141789), (-135519), 0, 0⟩)⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨17, 580616, (some ⟨(-136698), (-133563), 0, 0⟩)⟩ .empty) ⟨18, 583181, (some ⟨(-134286), (-132651), 0, 0⟩)⟩ .empty) ⟨19, 585669, (some ⟨(-131960), (-131784), 0, 0⟩)⟩ (.node .empty ⟨20, 588086, (some ⟨(-129716), (-130961), 0, 0⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨16, 577973, (some ⟨(-139198), (-134519), 0, 0⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨16, 577973, (some ⟨(-139198), (-134519), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨23, 593575, (some ⟨(-155256), (-170952), 19032, 35911⟩)⟩ .empty) ⟨26, 597326, (some ⟨(-161304), (-191064), 24409, 52028⟩)⟩ .empty) ⟨30, 601351, (some ⟨(-156635), (-207406), 22697, 63013⟩)⟩ (.node (.node .empty ⟨35, 605750, (some ⟨(-148484), (-226490), 18595, 74830⟩)⟩ .empty) ⟨40, 610942, (some ⟨(-138662), (-247569), 13403, 86828⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨48, 622618, (some ⟨(-114957), (-291235), 0, 111287⟩)⟩ .empty) ⟨51, 628228, (some ⟨(-111769), (-308971), 0, 118080⟩)⟩ .empty) ⟨54, 635265, (some ⟨(-108148), (-325216), 0, 122825⟩)⟩ (.node .empty ⟨56, 640538, (some ⟨(-102435), (-333849), (-2123), 125140⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨44, 616363, (some ⟨(-127648), (-268754), 7109, 98928⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨44, 616363, (some ⟨(-127648), (-268754), 7109, 98928⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨21, 590320, (some ⟨(-139134), (-143245), 7187, 11751⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨21, 590320, (some ⟨(-139134), (-143245), 7187, 11751⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨60, 652020, (some ⟨(-80142), (-330080), (-11980), 118750⟩)⟩ .empty) ⟨62, 657921, (some ⟨(-67214), (-325472), (-17631), 115138⟩)⟩ .empty) ⟨63, 660992, (some ⟨(-61794), (-323555), (-19694), 113350⟩)⟩ (.node (.node .empty ⟨64, 664057, (some ⟨(-55989), (-318636), (-21748), 109909⟩)⟩ .empty) ⟨65, 667047, (some ⟨(-50070), (-311740), (-23677), 105461⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨67, 673005, (some ⟨(-35895), (-284304), (-27863), 90190⟩)⟩ .empty) ⟨68, 675932, (some ⟨(-30230), (-270554), (-28912), 82484⟩)⟩ .empty) ⟨69, 678775, (some ⟨(-25061), (-257857), (-29711), 75523⟩)⟩ (.node .empty ⟨70, 681610, (some ⟨(-20950), (-256253), (-30825), 74541⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨66, 670036, (some ⟨(-42005), (-298293), (-26500), 98233⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨66, 670036, (some ⟨(-42005), (-298293), (-26500), 98233⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨72, 686326, (some ⟨(-10687), (-200361), (-29328), 45620⟩)⟩ .empty) ⟨73, 688220, (some ⟨(-7378), (-194704), (-29653), 42814⟩)⟩ .empty) ⟨74, 690440, (some ⟨(-3183), (-139544), (-25412), 15473⟩)⟩ (.node .empty ⟨75, 692313, (some ⟨(-856), (-135270), (-25445), 13520⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨78, 697175, (some ⟨5736, (-107922), (-24114), 1012⟩)⟩ .empty) ⟨80, 700377, (some ⟨10043, (-108935), (-25286), 2263⟩)⟩ .empty) ⟨82, 703745, (some ⟨13219, (-100327), (-24524), 0⟩)⟩ (.node .empty ⟨84, 706755, (some ⟨17035, (-96843), (-25184), 0⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨76, 694058, (some ⟨1688, (-107073), (-23160), 1⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨76, 694058, (some ⟨1688, (-107073), (-23160), 1⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨71, 684420, (some ⟨(-15636), (-232956), (-30672), 62288⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨71, 684420, (some ⟨(-15636), (-232956), (-30672), 62288⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨58, 646164, (some ⟨(-91206), (-332080), (-7232), 121853⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨58, 646164, (some ⟨(-91206), (-332080), (-7232), 121853⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨10, 560303, (some ⟨(-155241), (-134221), (-1146), (-5090)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨10, 560303, (some ⟨(-155241), (-134221), (-1146), (-5090)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-34), 314259, (some ⟨(-234752), (-456343), (-16577), 250588⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-34), 314259, (some ⟨(-234752), (-456343), (-16577), 250588⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 9 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-275), (-127801), (some ⟨1896, (-23481), (-2071), (-24726)⟩)⟩ .empty) ⟨(-228), (-125256), (some ⟨742, (-16294), (-3235), (-27730)⟩)⟩ .empty) ⟨(-207), (-120415), (some ⟨(-482), (-21260), (-6613), (-20876)⟩)⟩ (.node (.node .empty ⟨(-194), (-113013), (some ⟨(-2207), (-19615), (-11159), (-16852)⟩)⟩ .empty) ⟨(-184), (-103052), (some ⟨(-5062), (-17783), (-16327), (-12391)⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-168), (-77552), (some ⟨(-16995), 2532, (-27964), (-10044)⟩)⟩ .empty) ⟨(-164), (-68485), (some ⟨(-22222), 9811, (-31467), (-9503)⟩)⟩ .empty) ⟨(-161), (-60339), (some ⟨(-26232), 12077, (-34796), (-6174)⟩)⟩ (.node .empty ⟨(-158), (-54380), (some ⟨(-34614), 15856, (-35087), (-5883)⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-175), (-90198), (some ⟨(-10024), (-11535), (-22430), (-8764)⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-175), (-90198), (some ⟨(-10024), (-11535), (-22430), (-8764)⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-154), (-44577), (some ⟨(-71418), 35114, (-10652), (-30318)⟩)⟩ .empty) ⟨(-152), (-40615), (some ⟨(-82353), 40939, (-4320), (-36650)⟩)⟩ .empty) ⟨(-150), (-36530), (some ⟨(-86111), 41116, (-4536), (-36434)⟩)⟩ (.node (.node .empty ⟨(-148), (-31937), (some ⟨(-90810), 44070, (-3857), (-37113)⟩)⟩ .empty) ⟨(-146), (-27444), (some ⟨(-95348), 45867, (-3497), (-37473)⟩)⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-142), (-18315), (some ⟨(-104769), 49104, (-2758), (-38212)⟩)⟩ .empty) ⟨(-140), (-13710), (some ⟨(-109845), 51038, (-2175), (-38795)⟩)⟩ .empty) ⟨(-138), (-9297), (some ⟨(-115717), 54398, (-888), (-40082)⟩)⟩ (.node .empty ⟨(-136), (-4164), (some ⟨(-121131), 56177, (-139), (-40831)⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-144), (-22913), (some ⟨(-99681), 46679, (-3447), (-37523)⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-144), (-22913), (some ⟨(-99681), 46679, (-3447), (-37523)⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-156), (-49172), (some ⟨(-55036), 26385, (-21333), (-19637)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-156), (-49172), (some ⟨(-55036), 26385, (-21333), (-19637)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-132), 6345, (some ⟨(-130680), 56481, 0, (-40970)⟩)⟩ .empty) ⟨(-130), 11888, (some ⟨(-135387), 56481, 0, (-40970)⟩)⟩ .empty) ⟨(-128), 17627, (some ⟨(-140093), 56481, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-126), 23562, (some ⟨(-144800), 56481, 0, (-40970)⟩)⟩ .empty) ⟨(-124), 29111, (some ⟨(-156113), 18145, 12081, (-28889)⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-122), 33488, (some ⟨(-161377), 11853, 14439, (-26531)⟩)⟩ .empty) ⟨(-121), 35571, (some ⟨(-163479), 11349, 14765, (-26205)⟩)⟩ .empty) ⟨(-120), 37747, (some ⟨(-164838), (-20840), 17536, (-10593)⟩)⟩ (.node .empty ⟨(-119), 39794, (some ⟨(-166231), (-30003), 18265, (-6004)⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-123), 31389, (some ⟨(-159168), 12378, 14030, (-26940)⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-123), 31389, (some ⟨(-159168), 12378, 14030, (-26940)⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-117), 43663, (some ⟨(-169351), (-36023), 18912, (-2688)⟩)⟩ .empty) ⟨(-116), 45411, (some ⟨(-170807), (-37552), 19043, (-1810)⟩)⟩ .empty) ⟨(-115), 47398, (some ⟨(-172426), (-39312), 19295, (-722)⟩)⟩ (.node .empty ⟨(-113), 51473, (some ⟨(-173862), (-41663), 18529, 0⟩)⟩ .empty))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-109), 60237, (some ⟨(-175928), (-45089), 16460, 661⟩)⟩ .empty) ⟨(-107), 64707, (some ⟨(-178421), (-49016), 16466, 2934⟩)⟩ .empty) ⟨(-105), 69101, (some ⟨(-173307), (-97988), 15522, 28721⟩)⟩ (.node .empty ⟨(-103), 73029, (some ⟨(-169750), (-126253), 13668, 44504⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-111), 55733, (some ⟨(-174764), (-42956), 17368, 0⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-111), 55733, (some ⟨(-174764), (-42956), 17368, 0⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-118), 41796, (some ⟨(-167883), (-34552), 18777, (-3531)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-118), 41796, (some ⟨(-167883), (-34552), 18777, (-3531)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-134), 998, (some ⟨(-125973), 56481, 0, (-40970)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-134), 998, (some ⟨(-125973), 56481, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-99), 80736, (some ⟨(-165156), (-153316), 8792, 61407⟩)⟩ .empty) ⟨(-96), 86924, (some ⟨(-158202), (-169315), 2208, 71843⟩)⟩ .empty) ⟨(-93), 93833, (some ⟨(-159829), (-180985), 0, 83334⟩)⟩ (.node (.node .empty ⟨(-90), 102502, (some ⟨(-166400), (-175383), 0, 84746⟩)⟩ .empty) ⟨(-88), 109309, (some ⟨(-168159), (-173852), (-1782), 86375⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-84), 124071, (some ⟨(-167991), (-162073), (-8645), 81601⟩)⟩ .empty) ⟨(-82), 132188, (some ⟨(-170743), (-152102), (-10296), 76166⟩)⟩ .empty) ⟨(-80), 140931, (some ⟨(-161792), (-156492), (-19997), 81318⟩)⟩ (.node .empty ⟨(-78), 150270, (some ⟨(-160734), (-141240), (-23819), 70587⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-86), 116651, (some ⟨(-167132), (-173241), (-5620), 88025⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-86), 116651, (some ⟨(-167132), (-173241), (-5620), 88025⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-75), 164645, (some ⟨(-170855), (-105017), (-19403), 42308⟩)⟩ .empty) ⟨(-74), 169587, (some ⟨(-169255), (-104193), (-21726), 42585⟩)⟩ .empty) ⟨(-73), 174315, (some ⟨(-174181), (-93005), (-18666), 33336⟩)⟩ (.node (.node .empty ⟨(-72), 178905, (some ⟨(-179364), (-82442), (-15276), 24393⟩)⟩ .empty) ⟨(-71), 183604, (some ⟨(-184498), (-72854), (-11810), 16074⟩)⟩ .empty))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-69), 192751, (some ⟨(-190551), (-61659), (-8057), 6265⟩)⟩ .empty) ⟨(-68), 197308, (some ⟨(-192477), (-58143), (-6994), 3128⟩)⟩ .empty) ⟨(-67), 201787, (some ⟨(-194513), (-54752), (-5798), 0⟩)⟩ (.node .empty ⟨(-66), 206309, (some ⟨(-194075), (-54631), (-6565), 0⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-70), 188121, (some ⟨(-188056), (-66277), (-9534), 10330⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-70), 188121, (some ⟨(-188056), (-66277), (-9534), 10330⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-76), 159796, (some ⟨(-166877), (-116576), (-21472), 51474⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-76), 159796, (some ⟨(-166877), (-116576), (-21472), 51474⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-64), 215476, (some ⟨(-193304), (-54338), (-8020), 0⟩)⟩ .empty) ⟨(-63), 220125, (some ⟨(-192951), (-54180), (-8711), 0⟩)⟩ .empty) ⟨(-62), 224754, (some ⟨(-192808), (-53822), (-9198), (-234)⟩)⟩ (.node (.node .empty ⟨(-61), 229309, (some ⟨(-196591), (-49292), (-6129), (-5237)⟩)⟩ .empty) ⟨(-60), 233814, (some ⟨(-198416), (-47059), (-4758), (-7797)⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-58), 242751, (some ⟨(-201608), (-43423), (-2258), (-12303)⟩)⟩ .empty) ⟨(-57), 247124, (some ⟨(-203415), (-41552), (-721), (-14800)⟩)⟩ .empty) ⟨(-56), 251456, (some ⟨(-204223), (-40718), 0, (-16172)⟩)⟩ (.node .empty ⟨(-55), 255733, (some ⟨(-204145), (-40748), 0, (-16572)⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-59), 238259, (some ⟨(-199574), (-45633), (-3921), (-9543)⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-59), 238259, (some ⟨(-199574), (-45633), (-3921), (-9543)⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-53), 264218, (some ⟨(-203868), (-40938), 0, (-17298)⟩)⟩ .empty) ⟨(-52), 268441, (some ⟨(-203670), (-41090), 0, (-17630)⟩)⟩ .empty) ⟨(-51), 272637, (some ⟨(-203422), (-41285), 0, (-17941)⟩)⟩ (.node .empty ⟨(-50), 276800, (some ⟨(-203122), (-41522), 0, (-18232)⟩)⟩ .empty))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-48), 285082, (some ⟨(-202403), (-42087), 0, (-18765)⟩)⟩ .empty) ⟨(-47), 289206, (some ⟨(-201975), (-42416), 0, (-19009)⟩)⟩ .empty) ⟨(-46), 293308, (some ⟨(-201501), (-42773), 0, (-19240)⟩)⟩ (.node .empty ⟨(-45), 297389, (some ⟨(-200984), (-43155), 0, (-19459)⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-49), 280945, (some ⟨(-202791), (-41784), 0, (-18507)⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-49), 280945, (some ⟨(-202791), (-41784), 0, (-18507)⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-54), 259992, (some ⟨(-204034), (-40816), 0, (-16948)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-54), 259992, (some ⟨(-204034), (-40816), 0, (-16948)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-65), 210850, (some ⟨(-193681), (-54491), (-7303), 0⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-65), 210850, (some ⟨(-193681), (-54491), (-7303), 0⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-101), 76844, (some ⟨(-167708), (-139781), 11478, 52745⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-101), 76844, (some ⟨(-167708), (-139781), 11478, 52745⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-43), 305447, (some ⟨(-200542), (-43467), 854, (-20830)⟩)⟩ .empty) ⟨(-42), 309431, (some ⟨(-200248), (-43674), 1283, (-21496)⟩)⟩ .empty) ⟨(-41), 313383, (some ⟨(-199574), (-44145), 1319, (-21706)⟩)⟩ (.node (.node .empty ⟨(-40), 317367, (some ⟨(-198278), (-45037), 655, (-21125)⟩)⟩ .empty) ⟨(-39), 321349, (some ⟨(-196988), (-45900), 0, (-20556)⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-37), 329302, (some ⟨(-195499), (-46835), 0, (-20880)⟩)⟩ .empty) ⟨(-36), 333247, (some ⟨(-195073), (-47080), 455, (-21536)⟩)⟩ .empty) ⟨(-35), 336908, (some ⟨(-199573), (-28689), 5808, (-32771)⟩)⟩ (.node .empty ⟨(-34), 340705, (some ⟨(-198781), (-28769), 5696, (-32876)⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-38), 325340, (some ⟨(-196266), (-46358), 0, (-20722)⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-38), 325340, (some ⟨(-196266), (-46358), 0, (-20722)⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-32), 347991, (some ⟨(-197105), (-31252), 5741, (-32624)⟩)⟩ .empty) ⟨(-31), 351432, (some ⟨(-196087), (-34263), 5955, (-32159)⟩)⟩ .empty) ⟨(-30), 355089, (some ⟨(-195121), (-34360), 5843, (-32263)⟩)⟩ (.node (.node .empty ⟨(-29), 358685, (some ⟨(-193936), (-36766), 5980, (-31926)⟩)⟩ .empty) ⟨(-28), 362211, (some ⟨(-192891), (-36872), 5869, (-32028)⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-26), 370157, (some ⟨(-199427), (-43759), 12005, (-25318)⟩)⟩ .empty) ⟨(-25), 373134, (some ⟨(-206860), (-54409), 18086, (-16051)⟩)⟩ .empty) ⟨(-24), 375537, (some ⟨(-207976), (-60511), 19525, (-12357)⟩)⟩ (.node .empty ⟨(-23), 378212, (some ⟨(-208326), (-65769), 20360, (-9426)⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-27), 366857, (some ⟨(-197008), (-42337), 9875, (-27566)⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-27), 366857, (some ⟨(-197008), (-42337), 9875, (-27566)⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-33), 344265, (some ⟨(-197973), (-31164), 5852, (-32521)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-33), 344265, (some ⟨(-197973), (-31164), 5852, (-32521)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-20), 386901, (some ⟨(-205850), (-75580), 20122, (-5128)⟩)⟩ .empty) ⟨(-18), 392338, (some ⟨(-206796), (-83559), 21817, 0⟩)⟩ .empty) ⟨(-16), 397458, (some ⟨(-203999), (-85371), 20539, 0⟩)⟩ (.node (.node .empty ⟨(-14), 402404, (some ⟨(-210259), (-94786), 25104, 7887⟩)⟩ .empty) ⟨(-12), 407012, (some ⟨(-213289), (-106743), 27601, 15778⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-6), 419632, (some ⟨(-205548), (-168245), 25440, 51444⟩)⟩ .empty) ⟨(-2), 427262, (some ⟨(-200096), (-192344), 21535, 67293⟩)⟩ .empty) ⟨2, 436285, (some ⟨(-181611), (-206702), 8309, 76215⟩)⟩ (.node .empty ⟨5, 444413, (some ⟨(-167888), (-198481), (-440), 68826⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-9), 413799, (some ⟨(-211702), (-147645), 28823, 39864⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-9), 413799, (some ⟨(-211702), (-147645), 28823, 39864⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨10, 462763, (some ⟨(-153962), (-195364), (-8422), 63483⟩)⟩ .empty) ⟨12, 470697, (some ⟨(-148359), (-180663), (-10265), 53105⟩)⟩ .empty) ⟨14, 478742, (some ⟨(-144819), (-176912), (-11331), 49286⟩)⟩ (.node .empty ⟨16, 486498, (some ⟨(-142120), (-161447), (-10613), 38085⟩)⟩ .empty))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨18, 494133, (some ⟨(-140367), (-149159), (-9200), 28666⟩)⟩ .empty) ⟨19, 497894, (some ⟨(-141685), (-141611), (-6706), 22081⟩)⟩ .empty) ⟨20, 501406, (some ⟨(-141029), (-132269), (-5312), 15491⟩)⟩ (.node .empty ⟨21, 504968, (some ⟨(-138686), (-127508), (-5460), 12459⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨17, 490286, (some ⟨(-140914), (-153322), (-9989), 32315⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨17, 490286, (some ⟨(-140914), (-153322), (-9989), 32315⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨8, 455763, (some ⟨(-160029), (-201879), (-5377), 68846⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨8, 455763, (some ⟨(-160029), (-201879), (-5377), 68846⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-22), 381014, (some ⟨(-207715), (-67274), 20266, (-8869)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-22), 381014, (some ⟨(-207715), (-67274), 20266, (-8869)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨23, 511870, (some ⟨(-133410), (-126850), (-6998), 11886⟩)⟩ .empty) ⟨24, 515147, (some ⟨(-130290), (-118236), (-7295), 7338⟩)⟩ .empty) ⟨25, 518524, (some ⟨(-128341), (-117745), (-7587), 6753⟩)⟩ (.node (.node .empty ⟨26, 521737, (some ⟨(-124865), (-111345), (-8369), 3846⟩)⟩ .empty) ⟨27, 525001, (some ⟨(-123496), (-105980), (-7748), 402⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨29, 531692, (some ⟨(-119272), (-105618), (-8591), 0⟩)⟩ .empty) ⟨30, 534975, (some ⟨(-117068), (-105710), (-9085), 0⟩)⟩ .empty) ⟨31, 538167, (some ⟨(-114739), (-105613), (-9660), 0⟩)⟩ (.node .empty ⟨32, 541384, (some ⟨(-113195), (-106627), (-9656), 0⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨28, 528443, (some ⟨(-121836), (-105926), (-7855), 0⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨28, 528443, (some ⟨(-121836), (-105926), (-7855), 0⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨34, 547371, (some ⟨(-111364), (-102738), (-7998), (-3860)⟩)⟩ .empty) ⟨36, 552230, (some ⟨(-112087), (-81729), (-2830), (-17499)⟩)⟩ .empty) ⟨37, 553805, (some ⟨(-113270), (-79209), 0, (-21235)⟩)⟩ (.node .empty ⟨38, 556084, (some ⟨(-111151), (-78084), 0, (-21976)⟩)⟩ .empty))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨40, 560597, (some ⟨(-106877), (-73703), 0, (-24168)⟩)⟩ .empty) ⟨41, 562818, (some ⟨(-104783), (-71413), 0, (-25253)⟩)⟩ .empty) ⟨42, 565060, (some ⟨(-102600), (-69373), (-174), (-26062)⟩)⟩ (.node .empty ⟨43, 567161, (some ⟨(-100279), (-69847), (-513), (-25821)⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨39, 558388, (some ⟨(-108975), (-75527), 0, (-23223)⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨39, 558388, (some ⟨(-108975), (-75527), 0, (-23223)⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨33, 544451, (some ⟨(-110257), (-105683), (-10629), 0⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨33, 544451, (some ⟨(-110257), (-105683), (-10629), 0⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨45, 571424, (some ⟨(-96064), (-67092), (-883), (-26864)⟩)⟩ .empty) ⟨46, 573401, (some ⟨(-93710), (-67953), (-1260), (-26432)⟩)⟩ .empty) ⟨47, 575441, (some ⟨(-91891), (-66880), (-1248), (-26660)⟩)⟩ (.node (.node .empty ⟨48, 577357, (some ⟨(-89601), (-67540), (-1588), (-26258)⟩)⟩ .empty) ⟨49, 579366, (some ⟨(-88144), (-65552), (-1376), (-26832)⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨53, 586391, (some ⟨(-81912), (-70218), (-523), (-22232)⟩)⟩ .empty) ⟨55, 589712, (some ⟨(-78241), (-70485), (-825), (-21502)⟩)⟩ .empty) ⟨57, 592982, (some ⟨(-73674), (-69436), (-1949), (-22058)⟩)⟩ (.node .empty ⟨60, 597783, (some ⟨(-68335), (-68962), (-2408), (-21305)⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨51, 582956, (some ⟨(-84849), (-68193), (-1019), (-24478)⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨51, 582956, (some ⟨(-84849), (-68193), (-1019), (-24478)⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrrl : Staircase := (.node (.node (.node .empty ⟨66, 606405, (some ⟨(-62703), (-71319), 0, (-15753)⟩)⟩ .empty) ⟨70, 611636, (some ⟨(-57938), (-71494), 0, (-14083)⟩)⟩ .empty) ⟨76, 618800, (some ⟨(-52090), (-76389), 0, (-8083)⟩)⟩ (.node .empty ⟨84, 625877, (some ⟨(-48262), (-85873), 837, 0⟩)⟩ .empty))
private theorem g3rrrrl_ok : g3rrrrl.pass checker3 = true := by decide +kernel
def g3rrrrr : Staircase := (.node (.node (.node .empty ⟨100, 641391, (some ⟨(-27340), (-91837), (-5888), 0⟩)⟩ .empty) ⟨107, 648873, (some ⟨(-14731), (-91565), (-10480), 0⟩)⟩ .empty) ⟨114, 655006, (some ⟨(-3636), (-65186), (-12318), (-13461)⟩)⟩ (.node .empty ⟨121, 660729, (some ⟨3583, (-57778), (-13131), (-16790)⟩)⟩ .empty))
private theorem g3rrrrr_ok : g3rrrrr.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := .node g3rrrrl ⟨92, 633201, (some ⟨(-42480), (-96242), (-41), 4199⟩)⟩ g3rrrrr
private theorem g3rrrr_point : checker3 ⟨92, 633201, (some ⟨(-42480), (-96242), (-41), 4199⟩)⟩ = true := by decide +kernel
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrr_point,g3rrrrl_ok⟩,g3rrrrr_ok⟩
def g3rrr : Staircase := .node g3rrrl ⟨63, 602293, (some ⟨(-65379), (-69894), (-1140), (-18625)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨63, 602293, (some ⟨(-65379), (-69894), (-1140), (-18625)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨44, 569283, (some ⟨(-98069), (-69102), (-760), (-26080)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨44, 569283, (some ⟨(-98069), (-69102), (-760), (-26080)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨22, 508422, (some ⟨(-136059), (-127643), (-6266), 12411⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨22, 508422, (some ⟨(-136059), (-127643), (-6266), 12411⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-44), 301434, (some ⟨(-200633), (-43407), 249, (-19949)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-44), 301434, (some ⟨(-200633), (-43407), 249, (-19949)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 9 c d
def g4lll : Staircase := (.node (.node (.node (.node .empty ⟨(-152), (-53367), (some ⟨(-100019), (-32770), 5447, (-8045)⟩)⟩ .empty) ⟨(-129), (-2188), (some ⟨(-110900), (-35839), (-7549), 0⟩)⟩ .empty) ⟨(-114), 41040, (some ⟨(-125962), (-2440), (-9635), (-20974)⟩)⟩ (.node .empty ⟨(-104), 70908, (some ⟨(-145075), 11884, (-2224), (-33947)⟩)⟩ .empty)) ⟨(-96), 95882, (some ⟨(-154781), 14439, 0, (-37310)⟩)⟩ (.node (.node .empty ⟨(-90), 115347, (some ⟨(-159754), 14181, 102, (-37648)⟩)⟩ .empty) ⟨(-85), 131694, (some ⟨(-164669), 14499, 1575, (-39395)⟩)⟩ (.node .empty ⟨(-81), 142914, (some ⟨(-167829), 11800, 2171, (-38799)⟩)⟩ .empty)))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-75), 162157, (some ⟨(-171907), 2239, 4218, (-36752)⟩)⟩ .empty) ⟨(-72), 172030, (some ⟨(-172791), 533, 4306, (-36664)⟩)⟩ (.node .empty ⟨(-70), 178626, (some ⟨(-173228), (-1492), 4494, (-36351)⟩)⟩ .empty)) ⟨(-68), 184228, (some ⟨(-182121), (-15873), 12074, (-27573)⟩)⟩ (.node (.node .empty ⟨(-66), 190012, (some ⟨(-184020), (-18137), 13074, (-26384)⟩)⟩ .empty) ⟨(-64), 195181, (some ⟨(-188398), (-33881), 16602, (-16663)⟩)⟩ (.node .empty ⟨(-62), 200864, (some ⟨(-189192), (-54486), 17962, (-5573)⟩)⟩ .empty)))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-78), 152255, (some ⟨(-170536), 5127, 3785, (-37185)⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-78), 152255, (some ⟨(-170536), 5127, 3785, (-37185)⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node (.node .empty ⟨(-58), 210927, (some ⟨(-189525), (-64982), 17686, 0⟩)⟩ .empty) ⟨(-56), 215925, (some ⟨(-188087), (-66310), 16274, 0⟩)⟩ .empty) ⟨(-54), 221006, (some ⟨(-186730), (-67380), 14944, 0⟩)⟩ (.node .empty ⟨(-51), 228801, (some ⟨(-184263), (-68872), 12736, 0⟩)⟩ .empty)) ⟨(-48), 236852, (some ⟨(-182765), (-73376), 11224, 2534⟩)⟩ (.node (.node .empty ⟨(-45), 245092, (some ⟨(-186011), (-86780), 12533, 12622⟩)⟩ .empty) ⟨(-42), 253243, (some ⟨(-185481), (-96138), 10960, 19285⟩)⟩ (.node .empty ⟨(-39), 261755, (some ⟨(-178560), (-99243), 5154, 20864⟩)⟩ .empty)))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-34), 276234, (some ⟨(-170708), (-78085), 0, 4943⟩)⟩ .empty) ⟨(-32), 283110, (some ⟨(-169875), (-72462), (-110), 0⟩)⟩ (.node .empty ⟨(-30), 290524, (some ⟨(-167991), (-73402), (-1351), 0⟩)⟩ .empty)) ⟨(-28), 297918, (some ⟨(-167206), (-75211), (-1740), 0⟩)⟩ (.node (.node .empty ⟨(-26), 305337, (some ⟨(-165776), (-76725), (-2415), 0⟩)⟩ .empty) ⟨(-24), 312840, (some ⟨(-163057), (-77043), (-3925), 0⟩)⟩ (.node .empty ⟨(-22), 320326, (some ⟨(-161341), (-78352), (-4624), 0⟩)⟩ .empty)))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-36), 270535, (some ⟨(-171973), (-93328), 0, 16595⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-36), 270535, (some ⟨(-171973), (-93328), 0, 16595⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-60), 205950, (some ⟨(-189356), (-60581), 17873, (-2385)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-60), 205950, (some ⟨(-189356), (-60581), 17873, (-2385)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node (.node .empty ⟨(-20), 327864, (some ⟨(-159074), (-71803), (-5217), (-3957)⟩)⟩ .empty) ⟨(-19), 331797, (some ⟨(-158267), (-70287), (-5340), (-5100)⟩)⟩ .empty) ⟨(-18), 335822, (some ⟨(-159055), (-63947), (-3778), (-9874)⟩)⟩ (.node .empty ⟨(-17), 339564, (some ⟨(-160052), (-58598), (-2033), (-14234)⟩)⟩ .empty)) ⟨(-16), 343023, (some ⟨(-160464), (-57534), (-998), (-15977)⟩)⟩ (.node (.node .empty ⟨(-15), 346282, (some ⟨(-160717), (-55851), 0, (-17962)⟩)⟩ .empty) ⟨(-14), 349575, (some ⟨(-159855), (-55975), 0, (-18309)⟩)⟩ (.node .empty ⟨(-13), 352829, (some ⟨(-158894), (-54832), 0, (-19195)⟩)⟩ .empty)))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-11), 359147, (some ⟨(-156997), (-54429), 0, (-20106)⟩)⟩ .empty) ⟨(-10), 362241, (some ⟨(-156001), (-54036), 0, (-20623)⟩)⟩ (.node .empty ⟨(-9), 365308, (some ⟨(-154973), (-53467), 0, (-21202)⟩)⟩ .empty)) ⟨(-8), 368327, (some ⟨(-153941), (-52921), 0, (-21753)⟩)⟩ (.node (.node .empty ⟨(-7), 371389, (some ⟨(-152873), (-51665), 0, (-22567)⟩)⟩ .empty) ⟨(-6), 374323, (some ⟨(-151832), (-51286), 0, (-23020)⟩)⟩ (.node .empty ⟨(-5), 377386, (some ⟨(-150754), (-49772), 0, (-23894)⟩)⟩ .empty)))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-12), 356032, (some ⟨(-157936), (-54237), 0, (-19822)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-12), 356032, (some ⟨(-157936), (-54237), 0, (-19822)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-2), 385878, (some ⟨(-147572), (-49602), 0, (-24781)⟩)⟩ .empty) ⟨0, 392030, (some ⟨(-145398), (-48004), 0, (-25869)⟩)⟩ (.node .empty ⟨2, 398236, (some ⟨(-143204), (-47055), 0, (-26681)⟩)⟩ .empty)) ⟨4, 404335, (some ⟨(-141086), (-46331), 132, (-27502)⟩)⟩ (.node (.node .empty ⟨6, 410405, (some ⟨(-139268), (-45622), 691, (-28683)⟩)⟩ .empty) ⟨8, 416912, (some ⟨(-136904), (-46156), 755, (-28976)⟩)⟩ (.node .empty ⟨11, 425198, (some ⟨(-132604), (-46316), 0, (-28813)⟩)⟩ .empty)))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨18, 445112, (some ⟨(-126469), (-38574), 1916, (-33822)⟩)⟩ .empty) ⟨22, 455164, (some ⟨(-121356), (-39839), 1516, (-33317)⟩)⟩ (.node .empty ⟨28, 470114, (some ⟨(-115677), (-47238), 2620, (-28316)⟩)⟩ .empty)) ⟨37, 488835, (some ⟨(-113297), (-67602), 7032, (-12736)⟩)⟩ (.node (.node .empty ⟨49, 509203, (some ⟨(-95725), (-86728), 0, 0⟩)⟩ .empty) ⟨64, 537699, (some ⟨(-72887), (-87848), (-7392), (-2722)⟩)⟩ (.node .empty ⟨82, 566367, (some ⟨(-57653), (-40594), (-685), (-32318)⟩)⟩ .empty)))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨14, 434421, (some ⟨(-131195), (-37331), 1994, (-34008)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨14, 434421, (some ⟨(-131195), (-37331), 1994, (-34008)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-4), 380309, (some ⟨(-149702), (-49114), 0, (-24422)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-4), 380309, (some ⟨(-149702), (-49114), 0, (-24422)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-21), 324132, (some ⟨(-160818), (-74920), (-4414), (-2480)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-21), 324132, (some ⟨(-160818), (-74920), (-4414), (-2480)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box012
