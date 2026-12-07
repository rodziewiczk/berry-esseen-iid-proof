module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box019
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-5000),0,12000,14000⟩
def d : ℤ := 48
def c : ℤ := 40970
def checker1 := pointPass box start 0 9 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-768), (-46051), none⟩ .empty) ⟨(-767), (-46043), none⟩ (.node .empty ⟨(-766), (-46034), none⟩ .empty)) ⟨(-765), (-46026), none⟩ (.node (.node .empty ⟨(-764), (-46018), none⟩ .empty) ⟨(-763), (-46010), none⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-761), (-45993), none⟩ .empty) ⟨(-760), (-45985), none⟩ .empty) ⟨(-759), (-45977), none⟩ (.node (.node .empty ⟨(-758), (-45968), none⟩ .empty) ⟨(-757), (-45960), none⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-762), (-46002), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-762), (-46002), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-755), (-45943), none⟩ .empty) ⟨(-754), (-45934), none⟩ (.node .empty ⟨(-753), (-45926), none⟩ .empty)) ⟨(-752), (-45917), none⟩ (.node (.node .empty ⟨(-751), (-45909), none⟩ .empty) ⟨(-750), (-45900), none⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-748), (-45883), none⟩ .empty) ⟨(-747), (-45874), none⟩ .empty) ⟨(-746), (-45865), none⟩ (.node (.node .empty ⟨(-745), (-45856), none⟩ .empty) ⟨(-744), (-45847), none⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-749), (-45891), none⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-749), (-45891), none⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-756), (-45951), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-756), (-45951), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-742), (-45830), none⟩ .empty) ⟨(-741), (-45821), none⟩ (.node .empty ⟨(-740), (-45812), none⟩ .empty)) ⟨(-739), (-45803), none⟩ (.node (.node .empty ⟨(-738), (-45794), none⟩ .empty) ⟨(-737), (-45784), none⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-735), (-45766), none⟩ .empty) ⟨(-734), (-45757), none⟩ .empty) ⟨(-733), (-45748), none⟩ (.node (.node .empty ⟨(-732), (-45738), none⟩ .empty) ⟨(-731), (-45729), none⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-736), (-45775), none⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-736), (-45775), none⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-729), (-45710), none⟩ .empty) ⟨(-728), (-45701), none⟩ .empty) ⟨(-727), (-45691), none⟩ (.node (.node .empty ⟨(-726), (-45682), none⟩ .empty) ⟨(-725), (-45672), none⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-723), (-45653), none⟩ .empty) ⟨(-722), (-45643), none⟩ .empty) ⟨(-721), (-45633), none⟩ (.node (.node .empty ⟨(-720), (-45624), none⟩ .empty) ⟨(-719), (-45614), none⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-724), (-45663), none⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-724), (-45663), none⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-730), (-45720), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-730), (-45720), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-743), (-45839), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-743), (-45839), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-717), (-45594), none⟩ .empty) ⟨(-716), (-45584), none⟩ (.node .empty ⟨(-715), (-45574), none⟩ .empty)) ⟨(-714), (-45564), none⟩ (.node (.node .empty ⟨(-713), (-45554), none⟩ .empty) ⟨(-712), (-45544), none⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-710), (-45524), none⟩ .empty) ⟨(-709), (-45513), none⟩ .empty) ⟨(-708), (-45503), none⟩ (.node (.node .empty ⟨(-707), (-45493), none⟩ .empty) ⟨(-706), (-45483), none⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-711), (-45534), none⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-711), (-45534), none⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-704), (-45462), none⟩ .empty) ⟨(-703), (-45451), none⟩ .empty) ⟨(-702), (-45441), none⟩ (.node (.node .empty ⟨(-701), (-45430), none⟩ .empty) ⟨(-700), (-45419), none⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-698), (-45398), none⟩ .empty) ⟨(-697), (-45387), none⟩ .empty) ⟨(-696), (-45377), none⟩ (.node (.node .empty ⟨(-695), (-45366), none⟩ .empty) ⟨(-694), (-45355), none⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-699), (-45409), none⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-699), (-45409), none⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-705), (-45472), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-705), (-45472), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-692), (-45333), none⟩ .empty) ⟨(-691), (-45322), none⟩ (.node .empty ⟨(-690), (-45311), none⟩ .empty)) ⟨(-689), (-45300), none⟩ (.node (.node .empty ⟨(-688), (-45288), none⟩ .empty) ⟨(-687), (-45277), none⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-685), (-45255), none⟩ .empty) ⟨(-195), (-45253), (some ⟨0, (-27751), 0, (-21665)⟩)⟩ .empty) ⟨(-175), (-43724), (some ⟨0, (-38599), 0, (-14118)⟩)⟩ (.node (.node .empty ⟨(-163), (-42125), (some ⟨0, (-49950), 0, (-6222)⟩)⟩ .empty) ⟨(-155), (-40672), (some ⟨0, (-57160), 0, 0⟩)⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-686), (-45266), none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-686), (-45266), none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-144), (-36231), (some ⟨4931, (-53162), (-6420), 0⟩)⟩ .empty) ⟨(-140), (-34005), (some ⟨5807, (-55750), (-7768), 2736⟩)⟩ .empty) ⟨(-137), (-32122), (some ⟨6415, (-58632), (-8711), 5431⟩)⟩ (.node (.node .empty ⟨(-134), (-30035), (some ⟨7080, (-61786), (-9755), 8391⟩)⟩ .empty) ⟨(-132), (-28512), (some ⟨7597, (-63399), (-10633), 10187⟩)⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-128), (-25128), (some ⟨8926, (-68567), (-12563), 14752⟩)⟩ .empty) ⟨(-126), (-23256), (some ⟨9543, (-70469), (-13652), 16913⟩)⟩ .empty) ⟨(-124), (-21237), (some ⟨10194, (-72509), (-14817), 19230⟩)⟩ (.node (.node .empty ⟨(-123), (-20161), (some ⟨10562, (-72422), (-15612), 19842⟩)⟩ .empty) ⟨(-122), (-19046), (some ⟨10877, (-74584), (-16078), 21657⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-130), (-26889), (some ⟨8141, (-65124), (-11568), 12108⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-130), (-26889), (some ⟨8141, (-65124), (-11568), 12108⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-149), (-38551), (some ⟨2635, (-54989), (-3269), 0⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-149), (-38551), (some ⟨2635, (-54989), (-3269), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-693), (-45344), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-693), (-45344), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-718), (-45604), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-718), (-45604), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-120), (-16707), (some ⟨11600, (-76814), (-17431), 24266⟩)⟩ .empty) ⟨(-119), (-15456), (some ⟨11987, (-76717), (-18332), 24970⟩)⟩ (.node .empty ⟨(-118), (-14167), (some ⟨12357, (-79085), (-18898), 27006⟩)⟩ .empty)) ⟨(-117), (-12821), (some ⟨12760, (-79047), (-19851), 27796⟩)⟩ (.node (.node .empty ⟨(-115), (-9970), (some ⟨13570, (-81421), (-21501), 30769⟩)⟩ .empty) ⟨(-113), (-6885), (some ⟨14802, (-83589), (-23662), 33484⟩)⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-109), 82, (some ⟨16564, (-85940), (-28050), 38852⟩)⟩ .empty) ⟨(-107), 4015, (some ⟨17561, (-88730), (-30323), 42653⟩)⟩ .empty) ⟨(-105), 8287, (some ⟨18411, (-88372), (-33127), 44934⟩)⟩ (.node (.node .empty ⟨(-103), 12925, (some ⟨19229, (-87902), (-36123), 47345⟩)⟩ .empty) ⟨(-101), 17972, (some ⟨20009, (-87312), (-39328), 49896⟩)⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-111), (-3543), (some ⟨15631, (-83363), (-25947), 35342⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-111), (-3543), (some ⟨15631, (-83363), (-25947), 35342⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-97), 29442, (some ⟨21763, (-85286), (-46780), 54981⟩)⟩ .empty) ⟨(-95), 35944, (some ⟨21835, (-80621), (-50895), 55994⟩)⟩ (.node .empty ⟨(-93), 43023, (some ⟨21998, (-75421), (-55509), 56757⟩)⟩ .empty)) ⟨(-91), 50729, (some ⟨21599, (-70280), (-60036), 58055⟩)⟩ (.node (.node .empty ⟨(-89), 59113, (some ⟨20998, (-65027), (-64813), 59593⟩)⟩ .empty) ⟨(-87), 68224, (some ⟨19468, (-55794), (-70010), 59010⟩)⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-83), 88839, (some ⟨13126, (-32311), (-80332), 56009⟩)⟩ .empty) ⟨(-81), 100463, (some ⟨8633, (-19274), (-85575), 54150⟩)⟩ .empty) ⟨(-79), 113054, (some ⟨3484, (-7115), (-90794), 53237⟩)⟩ (.node (.node .empty ⟨(-78), 119747, (some ⟨1224, (-2374), (-93618), 53762⟩)⟩ .empty) ⟨(-77), 126749, (some ⟨0, 0, (-96897), 55927⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-85), 78113, (some ⟨16551, (-43526), (-75192), 56995⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-85), 78113, (some ⟨16551, (-43526), (-75192), 56995⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-99), 23469, (some ⟨20746, (-86591), (-42758), 52600⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-99), 23469, (some ⟨20746, (-86591), (-42758), 52600⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨(-75), 141873, (some ⟨0, 0, (-104858), 63888⟩)⟩ .empty) ⟨(-74), 150060, (some ⟨0, 0, (-109166), 68196⟩)⟩ (.node .empty ⟨(-73), 158701, (some ⟨0, 0, (-113714), 72744⟩)⟩ .empty)) ⟨(-72), 167829, (some ⟨0, 0, (-118519), 77549⟩)⟩ (.node (.node .empty ⟨(-71), 177478, (some ⟨0, 0, (-123597), 82627⟩)⟩ .empty) ⟨(-70), 187687, (some ⟨0, 0, (-128970), 88000⟩)⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨(-68), 209060, (some ⟨(-177892), 125571, (-40970), 0⟩)⟩ .empty) ⟨(-67), 216245, (some ⟨(-185545), 129075, (-40970), 0⟩)⟩ .empty) ⟨(-66), 223552, (some ⟨(-193342), 132577, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-65), 233146, none⟩ .empty) ⟨(-64), 238836, none⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-69), 198497, (some ⟨0, 0, (-134659), 93689⟩)⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-69), 198497, (some ⟨0, 0, (-134659), 93689⟩)⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨(-62), 250641, none⟩ .empty) ⟨(-61), 256762, none⟩ .empty) ⟨(-60), 263032, none⟩ (.node (.node .empty ⟨(-59), 269454, none⟩ .empty) ⟨(-58), 276031, none⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨(-56), 289660, none⟩ .empty) ⟨(-55), 296718, none⟩ .empty) ⟨(-54), 303940, none⟩ (.node (.node .empty ⟨(-53), 311329, none⟩ .empty) ⟨(-52), 318888, none⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨(-57), 282765, none⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨(-57), 282765, none⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-63), 244667, none⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-63), 244667, none⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-76), 134111, (some ⟨0, 0, (-100773), 59803⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-76), 134111, (some ⟨0, 0, (-100773), 59803⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨(-50), 334517, none⟩ .empty) ⟨(-49), 342590, none⟩ (.node .empty ⟨(-48), 350836, none⟩ .empty)) ⟨(-47), 359257, none⟩ (.node (.node .empty ⟨(-46), 367850, none⟩ .empty) ⟨(-45), 376616, none⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨(-43), 394660, none⟩ .empty) ⟨(-42), 400061, (some ⟨(-474853), 66374, 40970, 0⟩)⟩ .empty) ⟨(-41), 407074, (some ⟨(-479699), 62190, 40970, 0⟩)⟩ (.node (.node .empty ⟨(-40), 413847, (some ⟨(-492308), 0, 58186, 17216⟩)⟩ .empty) ⟨(-39), 419940, (some ⟨(-494421), 0, 56438, 15468⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨(-44), 385553, none⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨(-44), 385553, none⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨(-37), 429179, (some ⟨(-513131), (-128283), 88617, 58338⟩)⟩ .empty) ⟨(-36), 432926, (some ⟨(-514515), (-204637), 102016, 84434⟩)⟩ .empty) ⟨(-35), 436116, (some ⟨(-514421), (-205670), 100742, 83334⟩)⟩ (.node (.node .empty ⟨(-34), 439396, (some ⟨(-517717), (-209875), 101860, 85223⟩)⟩ .empty) ⟨(-33), 442568, (some ⟨(-519676), (-231911), 105296, 94170⟩)⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨(-31), 448487, (some ⟨(-518561), (-269160), 108257, 108043⟩)⟩ .empty) ⟨(-29), 453928, (some ⟨(-515818), (-301982), 109572, 120556⟩)⟩ .empty) ⟨(-27), 459079, (some ⟨(-516423), (-332332), 112181, 134263⟩)⟩ (.node (.node .empty ⟨(-25), 464043, (some ⟨(-512239), (-357698), 111503, 144222⟩)⟩ .empty) ⟨(-23), 468896, (some ⟨(-507453), (-381056), 110173, 153492⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨(-32), 445604, (some ⟨(-521228), (-252069), 108167, 102575⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨(-32), 445604, (some ⟨(-521228), (-252069), 108167, 102575⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨(-38), 425006, (some ⟨(-508729), (-127182), 87857, 57486⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-38), 425006, (some ⟨(-508729), (-127182), 87857, 57486⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨(-17), 483611, (some ⟨(-495232), (-447958), 106325, 182852⟩)⟩ .empty) ⟨(-13), 494119, (some ⟨(-483354), (-485952), 100755, 198637⟩)⟩ (.node .empty ⟨(-8), 508844, (some ⟨(-469557), (-537478), 94075, 221737⟩)⟩ .empty)) ⟨(-3), 526276, (some ⟨(-444847), (-581783), 81227, 238310⟩)⟩ (.node (.node .empty ⟨2, 547711, (some ⟨(-416617), (-635240), 66795, 260367⟩)⟩ .empty) ⟨6, 568302, (some ⟨(-382366), (-658619), 50179, 263947⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨12, 604569, (some ⟨(-320390), (-694144), 22143, 271758⟩)⟩ .empty) ⟨15, 624699, (some ⟨(-279282), (-685253), 5828, 260817⟩)⟩ .empty) ⟨17, 638745, (some ⟨(-261699), (-686145), 0, 256684⟩)⟩ (.node (.node .empty ⟨19, 654016, (some ⟨(-255741), (-688420), 0, 251036⟩)⟩ .empty) ⟨21, 670648, (some ⟨(-248685), (-681100), 0, 240080⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨9, 585684, (some ⟨(-356323), (-683894), 38002, 272169⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨9, 585684, (some ⟨(-356323), (-683894), 38002, 272169⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨23, 688562, (some ⟨(-241343), (-669262), 0, 227151⟩)⟩ .empty) ⟨24, 697945, (some ⟨(-229764), (-646736), (-2373), 213139⟩)⟩ .empty) ⟨25, 706957, (some ⟨(-194775), (-576519), (-10881), 178315⟩)⟩ (.node (.node .empty ⟨26, 715176, (some ⟨(-160366), (-501348), (-17510), 143047⟩)⟩ .empty) ⟨27, 722467, (some ⟨(-125754), (-424967), (-22781), 109719⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨29, 733812, (some ⟨(-66024), (-263527), (-24557), 44594⟩)⟩ .empty) ⟨30, 737717, (some ⟨(-42146), (-184349), (-21138), 15560⟩)⟩ .empty) ⟨31, 740566, (some ⟨(-30285), (-148883), (-19147), 3622⟩)⟩ (.node (.node .empty ⟨32, 743238, (some ⟨(-24578), (-135450), (-17883), 1⟩)⟩ .empty) ⟨33, 745649, (some ⟨(-19692), (-132418), (-18490), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨28, 728711, (some ⟨(-93234), (-343961), (-25380), 76276⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨28, 728711, (some ⟨(-93234), (-343961), (-25380), 76276⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨22, 679452, (some ⟨(-245305), (-677632), 0, 234903⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨22, 679452, (some ⟨(-245305), (-677632), 0, 234903⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-20), 476181, (some ⟨(-501700), (-415309), 108654, 168365⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-20), 476181, (some ⟨(-501700), (-415309), 108654, 168365⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-51), 326616, none⟩ g1rr
private theorem g1r_point : checker1 ⟨(-51), 326616, none⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-121), (-17901), (some ⟨11258, (-74551), (-16917), 22344⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-121), (-17901), (some ⟨11258, (-74551), (-16917), 22344⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 9 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-261), (-90525), (some ⟨0, (-27615), 0, (-21759)⟩)⟩ .empty) ⟨(-217), (-88342), (some ⟨(-1123), (-25171), 0, (-22432)⟩)⟩ (.node .empty ⟨(-197), (-83765), (some ⟨(-2670), (-25260), (-588), (-19447)⟩)⟩ .empty)) ⟨(-188), (-80869), (some ⟨(-3852), (-27334), (-1708), (-16169)⟩)⟩ (.node (.node .empty ⟨(-182), (-77863), (some ⟨(-5068), (-29505), (-2498), (-13128)⟩)⟩ .empty) ⟨(-178), (-75740), (some ⟨(-6004), (-30952), (-3174), (-10895)⟩)⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-172), (-71308), (some ⟨(-7835), (-33986), (-4241), (-6624)⟩)⟩ .empty) ⟨(-169), (-68740), (some ⟨(-8449), (-33437), (-5420), (-5593)⟩)⟩ .empty) ⟨(-167), (-66823), (some ⟨(-9563), (-36233), (-5506), (-2816)⟩)⟩ (.node (.node .empty ⟨(-165), (-64656), (some ⟨(-9973), (-35239), (-6537), (-2373)⟩)⟩ .empty) ⟨(-163), (-62377), (some ⟨(-10391), (-33685), (-7718), (-2213)⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-175), (-73695), (some ⟨(-7246), (-34009), (-3262), (-7854)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-175), (-73695), (some ⟨(-7246), (-34009), (-3262), (-7854)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-159), (-57284), (some ⟨(-11956), (-33151), (-9634), 0⟩)⟩ .empty) ⟨(-157), (-54488), (some ⟨(-12485), (-31262), (-11215), 0⟩)⟩ (.node .empty ⟨(-155), (-51498), (some ⟨(-13259), (-28979), (-12708), 0⟩)⟩ .empty)) ⟨(-153), (-48294), (some ⟨(-14271), (-26356), (-14140), 0⟩)⟩ (.node (.node .empty ⟨(-151), (-44753), (some ⟨(-14745), (-24842), (-16420), 0⟩)⟩ .empty) ⟨(-149), (-41003), (some ⟨(-15531), (-19889), (-18683), (-1653)⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-145), (-32742), (some ⟨(-18253), (-8947), (-22873), (-5071)⟩)⟩ .empty) ⟨(-143), (-28188), (some ⟨(-20419), (-3031), (-24563), (-6656)⟩)⟩ .empty) ⟨(-141), (-23402), (some ⟨(-22748), 4774, (-26718), (-9802)⟩)⟩ (.node (.node .empty ⟨(-139), (-18303), (some ⟨(-25450), 11698, (-28694), (-12276)⟩)⟩ .empty) ⟨(-137), (-12573), (some ⟨(-28461), 14221, (-29927), (-11043)⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-147), (-36980), (some ⟨(-16730), (-15566), (-20706), (-2681)⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-147), (-36980), (some ⟨(-16730), (-15566), (-20706), (-2681)⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-161), (-59890), (some ⟨(-11173), (-33703), (-8592), (-969)⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-161), (-59890), (some ⟨(-11173), (-33703), (-8592), (-969)⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-135), (-6577), (some ⟨(-31175), 15948, (-31682), (-9288)⟩)⟩ .empty) ⟨(-134), (-3396), (some ⟨(-32962), 17563, (-32291), (-8679)⟩)⟩ (.node .empty ⟨(-133), (-35), (some ⟨(-34384), 18348, (-33326), (-7644)⟩)⟩ .empty)) ⟨(-132), 3294, (some ⟨(-62810), 36944, (-17553), (-23417)⟩)⟩ (.node (.node .empty ⟨(-131), 6082, (some ⟨(-65559), 38594, (-17433), (-23537)⟩)⟩ .empty) ⟨(-130), 8885, (some ⟨(-68199), 39573, (-17557), (-23413)⟩)⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-128), 13269, (some ⟨(-90249), 54450, (-6940), (-34030)⟩)⟩ .empty) ⟨(-127), 15755, (some ⟨(-92780), 55925, (-6787), (-34183)⟩)⟩ .empty) ⟨(-126), 18243, (some ⟨(-95369), 57501, (-6606), (-34364)⟩)⟩ (.node (.node .empty ⟨(-125), 20729, (some ⟨(-98027), 59027, (-6428), (-34542)⟩)⟩ .empty) ⟨(-124), 23247, (some ⟨(-100753), 60473, (-6260), (-34710)⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-129), 11697, (some ⟨(-71046), 42580, (-17104), (-23866)⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-129), 11697, (some ⟨(-71046), 42580, (-17104), (-23866)⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-122), 28890, (some ⟨(-106403), 63430, (-5884), (-35086)⟩)⟩ .empty) ⟨(-121), 31849, (some ⟨(-109314), 66363, (-5333), (-35637)⟩)⟩ (.node .empty ⟨(-120), 34582, (some ⟨(-112322), 66523, (-5436), (-35534)⟩)⟩ .empty)) ⟨(-119), 37388, (some ⟨(-115338), 66679, (-5545), (-35425)⟩)⟩ (.node (.node .empty ⟨(-118), 40261, (some ⟨(-118383), 67488, (-5491), (-35479)⟩)⟩ .empty) ⟨(-117), 43168, (some ⟨(-121471), 68509, (-5380), (-35590)⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-115), 49145, (some ⟨(-127910), 72017, (-4737), (-36233)⟩)⟩ .empty) ⟨(-114), 52305, (some ⟨(-131228), 73694, (-4412), (-36558)⟩)⟩ .empty) ⟨(-113), 55454, (some ⟨(-134581), 74952, (-4189), (-36781)⟩)⟩ (.node (.node .empty ⟨(-112), 58610, (some ⟨(-138093), 77229, (-3657), (-37313)⟩)⟩ .empty) ⟨(-111), 61774, (some ⟨(-141570), 78348, (-3440), (-37530)⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-116), 46054, (some ⟨(-124689), 71035, (-4862), (-36108)⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-116), 46054, (some ⟨(-124689), 71035, (-4862), (-36108)⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-123), 26160, (some ⟨(-103523), 62641, (-5917), (-35053)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-123), 26160, (some ⟨(-103523), 62641, (-5917), (-35053)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-136), (-9623), (some ⟨(-29917), 15318, (-30678), (-10292)⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-136), (-9623), (some ⟨(-29917), 15318, (-30678), (-10292)⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-109), 68070, (some ⟨(-148825), 81572, (-2658), (-38312)⟩)⟩ .empty) ⟨(-108), 71351, (some ⟨(-156043), 85686, 0, (-40970)⟩)⟩ (.node .empty ⟨(-107), 74639, (some ⟨(-159613), 85686, 0, (-40970)⟩)⟩ .empty)) ⟨(-106), 77990, (some ⟨(-162300), 87529, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-105), 81410, (some ⟨(-165947), 87529, 0, (-40970)⟩)⟩ .empty) ⟨(-104), 84905, (some ⟨(-169594), 87529, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-102), 92083, (some ⟨(-176651), 88241, 0, (-40970)⟩)⟩ .empty) ⟨(-101), 95801, (some ⟨(-180328), 88241, 0, (-40970)⟩)⟩ .empty) ⟨(-100), 99438, (some ⟨(-183520), 90032, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-99), 103300, (some ⟨(-187271), 90032, 0, (-40970)⟩)⟩ .empty) ⟨(-98), 107241, (some ⟨(-191022), 90032, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-103), 88440, (some ⟨(-172974), 88241, 0, (-40970)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-103), 88440, (some ⟨(-172974), 88241, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-96), 115356, (some ⟨(-198525), 90032, 0, (-40970)⟩)⟩ .empty) ⟨(-95), 119531, (some ⟨(-202276), 90032, 0, (-40970)⟩)⟩ (.node .empty ⟨(-94), 123785, (some ⟨(-206028), 90032, 0, (-40970)⟩)⟩ .empty)) ⟨(-93), 128080, (some ⟨(-209779), 90312, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-92), 132525, (some ⟨(-213530), 90032, 0, (-40970)⟩)⟩ .empty) ⟨(-91), 137013, (some ⟨(-217282), 90032, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-89), 146222, (some ⟨(-224784), 90032, 0, (-40970)⟩)⟩ .empty) ⟨(-88), 150759, (some ⟨(-233827), 70487, 6955, (-34015)⟩)⟩ .empty) ⟨(-87), 154937, (some ⟨(-242989), 50655, 14262, (-26708)⟩)⟩ (.node (.node .empty ⟨(-86), 159044, (some ⟨(-246948), 49476, 15026, (-25944)⟩)⟩ .empty) ⟨(-85), 162916, (some ⟨(-252834), 39873, 18518, (-22452)⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-90), 141579, (some ⟨(-221033), 90032, 0, (-40970)⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-90), 141579, (some ⟨(-221033), 90032, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-97), 111260, (some ⟨(-194774), 90032, 0, (-40970)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-97), 111260, (some ⟨(-194774), 90032, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-83), 169948, (some ⟨(-269461), 0, 32772, (-8198)⟩)⟩ .empty) ⟨(-82), 172765, (some ⟨(-276216), (-20985), 39014, (-207)⟩)⟩ (.node .empty ⟨(-81), 175900, (some ⟨(-276878), (-22376), 38100, (-1005)⟩)⟩ .empty)) ⟨(-80), 178977, (some ⟨(-279434), (-23649), 38571, (-428)⟩)⟩ (.node (.node .empty ⟨(-79), 182207, (some ⟨(-281803), (-24879), 38897, 1⟩)⟩ .empty) ⟨(-78), 185483, (some ⟨(-283630), (-25910), 38811, 1⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-76), 192124, (some ⟨(-287242), (-28033), 38634, 1⟩)⟩ .empty) ⟨(-75), 195527, (some ⟨(-289014), (-29119), 38543, 0⟩)⟩ .empty) ⟨(-74), 198901, (some ⟨(-290769), (-30227), 38451, 0⟩)⟩ (.node (.node .empty ⟨(-73), 202366, (some ⟨(-292495), (-31350), 38357, 0⟩)⟩ .empty) ⟨(-72), 205905, (some ⟨(-294208), (-32498), 38262, 1⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-77), 188736, (some ⟨(-285449), (-26964), 38723, 0⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-77), 188736, (some ⟨(-285449), (-26964), 38723, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-70), 212981, (some ⟨(-297547), (-34852), 38066, 1⟩)⟩ .empty) ⟨(-69), 216653, (some ⟨(-299183), (-36063), 37965, 1⟩)⟩ .empty) ⟨(-68), 220292, (some ⟨(-300786), (-37295), 37862, 0⟩)⟩ (.node (.node .empty ⟨(-67), 223892, (some ⟨(-302354), (-38544), 37758, 0⟩)⟩ .empty) ⟨(-66), 227521, (some ⟨(-303540), (-40057), 37468, 0⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-64), 234729, (some ⟨(-305837), (-43049), 36917, 0⟩)⟩ .empty) ⟨(-63), 238079, (some ⟨(-308335), (-43767), 37323, 1⟩)⟩ .empty) ⟨(-62), 241951, (some ⟨(-308200), (-45951), 36468, 0⟩)⟩ (.node (.node .empty ⟨(-61), 245877, (some ⟨(-310735), (-46720), 36913, 0⟩)⟩ .empty) ⟨(-60), 249834, (some ⟨(-309101), (-52125), 35665, 1612⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-65), 231029, (some ⟨(-305412), (-41106), 37544, 0⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-65), 231029, (some ⟨(-305412), (-41106), 37544, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-71), 209419, (some ⟨(-295899), (-33668), 38164, 0⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-71), 209419, (some ⟨(-295899), (-33668), 38164, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-84), 166660, (some ⟨(-262212), 16691, 26809, (-14161)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-84), 166660, (some ⟨(-262212), 16691, 26809, (-14161)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-110), 64892, (some ⟨(-145214), 80397, (-2928), (-38042)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-110), 64892, (some ⟨(-145214), 80397, (-2928), (-38042)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-58), 258569, (some ⟨(-300595), (-91739), 33197, 22038⟩)⟩ .empty) ⟨(-57), 262805, (some ⟨(-300842), (-96968), 32875, 24576⟩)⟩ (.node .empty ⟨(-56), 266712, (some ⟨(-299011), (-98932), 31204, 24563⟩)⟩ .empty)) ⟨(-55), 270789, (some ⟨(-293105), (-119278), 28957, 35584⟩)⟩ (.node (.node .empty ⟨(-54), 274721, (some ⟨(-293945), (-121762), 28663, 36778⟩)⟩ .empty) ⟨(-53), 278777, (some ⟨(-283400), (-150756), 24447, 53227⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-51), 286862, (some ⟨(-281560), (-152709), 21668, 53552⟩)⟩ .empty) ⟨(-50), 291147, (some ⟨(-281871), (-155105), 20979, 54923⟩)⟩ .empty) ⟨(-49), 295388, (some ⟨(-282108), (-157580), 20243, 56348⟩)⟩ (.node (.node .empty ⟨(-48), 299862, (some ⟨(-282216), (-160083), 19429, 57786⟩)⟩ .empty) ⟨(-47), 304274, (some ⟨(-279833), (-159914), 17213, 57072⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-52), 282784, (some ⟨(-283812), (-153034), 23825, 54502⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-52), 282784, (some ⟨(-283812), (-153034), 23825, 54502⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-45), 313390, (some ⟨(-277386), (-162508), 14091, 58098⟩)⟩ .empty) ⟨(-44), 318290, (some ⟨(-277163), (-165401), 13057, 59817⟩)⟩ (.node .empty ⟨(-43), 323151, (some ⟨(-276924), (-168528), 12001, 61714⟩)⟩ .empty)) ⟨(-42), 328052, (some ⟨(-288715), (-147065), 16850, 46381⟩)⟩ (.node (.node .empty ⟨(-41), 333134, (some ⟨(-288233), (-150389), 15848, 48107⟩)⟩ .empty) ⟨(-40), 338149, (some ⟨(-289464), (-146091), 15718, 44378⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-38), 348345, (some ⟨(-298302), (-136120), 19204, 35165⟩)⟩ .empty) ⟨(-37), 353217, (some ⟨(-307546), (-113691), 24085, 17577⟩)⟩ .empty) ⟨(-36), 358232, (some ⟨(-305307), (-113906), 22840, 16622⟩)⟩ (.node (.node .empty ⟨(-35), 363312, (some ⟨(-305527), (-109775), 23099, 12410⟩)⟩ .empty) ⟨(-34), 368250, (some ⟨(-311099), (-97782), 26776, 1875⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-39), 343210, (some ⟨(-298705), (-131637), 19952, 32971⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-39), 343210, (some ⟨(-298705), (-131637), 19952, 32971⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-46), 308775, (some ⟨(-279816), (-162566), 16314, 58638⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-46), 308775, (some ⟨(-279816), (-162566), 16314, 58638⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨(-32), 378660, (some ⟨(-307608), (-98930), 25657, 77⟩)⟩ .empty) ⟨(-31), 383681, (some ⟨(-305188), (-100512), 24764, 0⟩)⟩ (.node .empty ⟨(-30), 388708, (some ⟨(-302681), (-102156), 23861, 0⟩)⟩ .empty)) ⟨(-29), 393749, (some ⟨(-300150), (-103769), 22987, 0⟩)⟩ (.node (.node .empty ⟨(-28), 398795, (some ⟨(-297594), (-105353), 22142, 0⟩)⟩ .empty) ⟨(-27), 403847, (some ⟨(-295015), (-106914), 21330, 0⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨(-25), 413939, (some ⟨(-289762), (-109983), 19789, 0⟩)⟩ .empty) ⟨(-24), 418968, (some ⟨(-287081), (-111498), 19059, 0⟩)⟩ .empty) ⟨(-23), 423971, (some ⟨(-284363), (-113002), 18353, 0⟩)⟩ (.node (.node .empty ⟨(-22), 428947, (some ⟨(-281812), (-114272), 17832, (-227)⟩)⟩ .empty) ⟨(-21), 433843, (some ⟨(-279245), (-115525), 17348, (-466)⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨(-26), 408898, (some ⟨(-292405), (-108456), 20546, 0⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-26), 408898, (some ⟨(-292405), (-108456), 20546, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨(-19), 442791, (some ⟨(-278926), (-113059), 20547, (-6468)⟩)⟩ .empty) ⟨(-18), 447365, (some ⟨(-275873), (-114797), 20001, (-6405)⟩)⟩ .empty) ⟨(-17), 451895, (some ⟨(-272732), (-116561), 19452, (-6313)⟩)⟩ (.node (.node .empty ⟨(-16), 456377, (some ⟨(-269502), (-118349), 18896, (-6192)⟩)⟩ .empty) ⟨(-15), 460810, (some ⟨(-266180), (-120161), 18332, (-6042)⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨(-13), 469528, (some ⟨(-259252), (-123856), 17172, (-5650)⟩)⟩ .empty) ⟨(-12), 473810, (some ⟨(-255642), (-125738), 16572, (-5407)⟩)⟩ .empty) ⟨(-11), 478037, (some ⟨(-251934), (-127643), 15955, (-5130)⟩)⟩ (.node (.node .empty ⟨(-10), 482210, (some ⟨(-248126), (-129570), 15320, (-4819)⟩)⟩ .empty) ⟨(-9), 486330, (some ⟨(-244215), (-131520), 14664, (-4472)⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨(-14), 465195, (some ⟨(-262763), (-121997), 17758, (-5861)⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨(-14), 465195, (some ⟨(-262763), (-121997), 17758, (-5861)⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨(-20), 438174, (some ⟨(-281893), (-111347), 21090, (-6502)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-20), 438174, (some ⟨(-281893), (-111347), 21090, (-6502)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-33), 373687, (some ⟨(-310138), (-97112), 26660, 0⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-33), 373687, (some ⟨(-310138), (-97112), 26660, 0⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨(-7), 494405, (some ⟨(-236081), (-135491), 13277, (-3656)⟩)⟩ .empty) ⟨(-6), 498360, (some ⟨(-231854), (-137511), 12540, (-3185)⟩)⟩ (.node .empty ⟨(-5), 502262, (some ⟨(-227519), (-139552), 11770, (-2667)⟩)⟩ .empty)) ⟨(-4), 506112, (some ⟨(-223074), (-141615), 10962, (-2099)⟩)⟩ (.node (.node .empty ⟨(-3), 509912, (some ⟨(-218517), (-143700), 10112, (-1478)⟩)⟩ .empty) ⟨(-2), 513663, (some ⟨(-213847), (-145806), 9215, (-799)⟩)⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨0, 521145, (some ⟨(-204424), (-148369), 7399, 0⟩)⟩ .empty) ⟨1, 524879, (some ⟨(-199810), (-148592), 6545, 0⟩)⟩ .empty) ⟨2, 528561, (some ⟨(-195209), (-148740), 5694, 0⟩)⟩ (.node (.node .empty ⟨3, 532193, (some ⟨(-190627), (-148812), 4848, 0⟩)⟩ .empty) ⟨4, 535775, (some ⟨(-186069), (-148812), 4007, 0⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨(-1), 517403, (some ⟨(-209062), (-147934), 8266, (-57)⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨(-1), 517403, (some ⟨(-209062), (-147934), 8266, (-57)⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨6, 542788, (some ⟨(-177048), (-148604), 2345, 0⟩)⟩ .empty) ⟨7, 546219, (some ⟨(-172594), (-148402), 1524, 0⟩)⟩ (.node .empty ⟨8, 549600, (some ⟨(-168183), (-148138), 712, 0⟩)⟩ .empty)) ⟨9, 552946, (some ⟨(-163991), (-147391), 0, (-214)⟩)⟩ (.node (.node .empty ⟨10, 556299, (some ⟨(-160823), (-146637), 0, 0⟩)⟩ .empty) ⟨11, 559631, (some ⟨(-157715), (-145551), 0, 0⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨13, 566071, (some ⟨(-151743), (-143487), 0, 0⟩)⟩ .empty) ⟨14, 569177, (some ⟨(-148885), (-142515), 0, 0⟩)⟩ .empty) ⟨15, 572202, (some ⟨(-146122), (-141589), 0, 0⟩)⟩ (.node (.node .empty ⟨16, 575151, (some ⟨(-143451), (-140710), 0, 0⟩)⟩ .empty) ⟨17, 578028, (some ⟨(-140868), (-139877), 0, 0⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨12, 562878, (some ⟨(-154699), (-144506), 0, 0⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨12, 562878, (some ⟨(-154699), (-144506), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨5, 539306, (some ⟨(-181541), (-148742), 3172, 0⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨5, 539306, (some ⟨(-181541), (-148742), 3172, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨21, 588984, (some ⟨(-131269), (-136955), 0, 0⟩)⟩ .empty) ⟨23, 594179, (some ⟨(-127714), (-135568), 410, 0⟩)⟩ (.node .empty ⟨25, 599233, (some ⟨(-139559), (-155412), 9367, 16410⟩)⟩ .empty)) ⟨27, 603643, (some ⟨(-138476), (-162187), 10519, 21336⟩)⟩ (.node (.node .empty ⟨29, 607888, (some ⟨(-134674), (-168614), 10033, 25536⟩)⟩ .empty) ⟨31, 611976, (some ⟨(-126319), (-170540), 7019, 26179⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨35, 619703, (some ⟨(-115287), (-176664), 3828, 28875⟩)⟩ .empty) ⟨37, 623937, (some ⟨(-107634), (-177343), 1254, 28774⟩)⟩ .empty) ⟨39, 628741, (some ⟨(-102666), (-180062), 0, 29811⟩)⟩ (.node (.node .empty ⟨41, 634710, (some ⟨(-100556), (-186616), 0, 32936⟩)⟩ .empty) ⟨43, 640364, (some ⟨(-98235), (-190466), 0, 34058⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨33, 615678, (some ⟨(-121961), (-175898), 5964, 29100⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨33, 615678, (some ⟨(-121961), (-175898), 5964, 29100⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨47, 651941, (some ⟨(-93762), (-197695), 0, 35590⟩)⟩ .empty) ⟨49, 658004, (some ⟨(-91461), (-198641), 0, 34624⟩)⟩ .empty) ⟨51, 662732, (some ⟨(-75501), (-172396), (-4680), 20168⟩)⟩ (.node (.node .empty ⟨53, 667145, (some ⟨(-61351), (-151753), (-8252), 9828⟩)⟩ .empty) ⟨55, 672210, (some ⟨(-47664), (-130751), (-11331), 0⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨59, 681664, (some ⟨(-33920), (-128137), (-14427), 0⟩)⟩ .empty) ⟨61, 686325, (some ⟨(-26417), (-126065), (-16291), 0⟩)⟩ .empty) ⟨63, 691193, (some ⟨(-19848), (-116560), (-17164), (-3965)⟩)⟩ (.node (.node .empty ⟨65, 696559, (some ⟨(-14327), (-101948), (-15499), (-8181)⟩)⟩ .empty) ⟨67, 700683, (some ⟨(-10076), (-87916), (-13603), (-12504)⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨57, 677056, (some ⟨(-39993), (-129195), (-13185), 0⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨57, 677056, (some ⟨(-39993), (-129195), (-13185), 0⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨45, 646112, (some ⟨(-95961), (-194033), 0, 34845⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨45, 646112, (some ⟨(-95961), (-194033), 0, 34845⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨19, 583600, (some ⟨(-135938), (-138340), 0, 0⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨19, 583600, (some ⟨(-135938), (-138340), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-8), 490394, (some ⟨(-240201), (-133494), 13984, (-4085)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-8), 490394, (some ⟨(-240201), (-133494), 13984, (-4085)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-59), 254140, (some ⟨(-301162), (-82974), 33608, 17553⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-59), 254140, (some ⟨(-301162), (-82974), 33608, 17553⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 9 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-384), (-111671), none⟩ .empty) ⟨(-383), (-111492), none⟩ .empty) ⟨(-382), (-111312), none⟩ (.node .empty ⟨(-381), (-111130), none⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-379), (-110763), none⟩ .empty) ⟨(-378), (-110577), none⟩ .empty) ⟨(-377), (-110390), none⟩ (.node .empty ⟨(-376), (-110202), none⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-380), (-110947), none⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-380), (-110947), none⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-374), (-109821), none⟩ .empty) ⟨(-373), (-109628), none⟩ .empty) ⟨(-372), (-109434), none⟩ (.node .empty ⟨(-371), (-109238), none⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-369), (-108843), none⟩ .empty) ⟨(-368), (-108643), none⟩ .empty) ⟨(-367), (-108441), none⟩ (.node .empty ⟨(-366), (-108238), none⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-370), (-109041), none⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-370), (-109041), none⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-375), (-110012), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-375), (-110012), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-364), (-107827), none⟩ .empty) ⟨(-363), (-107619), none⟩ .empty) ⟨(-362), (-107409), none⟩ (.node .empty ⟨(-361), (-107198), none⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-180), (-83359), (some ⟨(-43418), 24981, (-3508), (-37462)⟩)⟩ .empty) ⟨(-169), (-69415), (some ⟨(-58437), 31081, (-2920), (-38050)⟩)⟩ .empty) ⟨(-161), (-57566), (some ⟨(-70594), 34201, (-2681), (-38289)⟩)⟩ (.node .empty ⟨(-154), (-45688), (some ⟨(-84040), 41246, (-537), (-40433)⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-202), (-107159), (some ⟨(-11056), 6193, (-9839), (-31131)⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-202), (-107159), (some ⟨(-11056), 6193, (-9839), (-31131)⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-144), (-26488), (some ⟨(-102234), 42606, 0, (-40970)⟩)⟩ .empty) ⟨(-140), (-17672), (some ⟨(-109335), 42606, 0, (-40970)⟩)⟩ .empty) ⟨(-137), (-10672), (some ⟨(-114661), 42606, 0, (-40970)⟩)⟩ (.node .empty ⟨(-134), (-3372), (some ⟨(-120665), 41949, 577, (-40393)⟩)⟩ .empty)) ⟨(-132), 1474, (some ⟨(-125103), 40967, 1346, (-39624)⟩)⟩ (.node (.node .empty ⟨(-130), 6137, (some ⟨(-130524), 34845, 3660, (-37310)⟩)⟩ .empty) ⟨(-128), 10168, (some ⟨(-137594), 20895, 8622, (-32348)⟩)⟩ (.node .empty ⟨(-126), 14782, (some ⟨(-140463), 20524, 8553, (-32417)⟩)⟩ .empty)))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-149), (-36675), (some ⟨(-93358), 42606, 0, (-40970)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-149), (-36675), (some ⟨(-93358), 42606, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-365), (-108033), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-365), (-108033), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-122), 24326, (some ⟨(-147164), 19384, 9155, (-31815)⟩)⟩ .empty) ⟨(-120), 29277, (some ⟨(-150507), 18765, 9448, (-31522)⟩)⟩ .empty) ⟨(-118), 34337, (some ⟨(-152536), 9594, 9673, (-27150)⟩)⟩ (.node .empty ⟨(-116), 39256, (some ⟨(-154656), 991, 9947, (-22620)⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-112), 49185, (some ⟨(-159122), (-5884), 9711, (-18942)⟩)⟩ .empty) ⟨(-110), 54671, (some ⟨(-160429), (-12213), 9173, (-15355)⟩)⟩ .empty) ⟨(-108), 60255, (some ⟨(-161484), (-17539), 8355, (-12242)⟩)⟩ (.node .empty ⟨(-106), 66006, (some ⟨(-163317), (-18116), 7725, (-11941)⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-114), 44068, (some ⟨(-157061), (-2034), 9913, (-21019)⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-114), 44068, (some ⟨(-157061), (-2034), 9913, (-21019)⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-102), 77977, (some ⟨(-166046), (-18497), 5778, (-12049)⟩)⟩ .empty) ⟨(-100), 84291, (some ⟨(-167032), (-18328), 4542, (-12371)⟩)⟩ .empty) ⟨(-98), 90590, (some ⟨(-167245), (-17250), 2802, (-13435)⟩)⟩ (.node .empty ⟨(-96), 97112, (some ⟨(-168014), (-14765), 1498, (-15342)⟩)⟩ .empty))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-92), 110642, (some ⟨(-171742), (-7003), 726, (-21120)⟩)⟩ .empty) ⟨(-90), 117666, (some ⟨(-173314), (-5170), 242, (-22483)⟩)⟩ .empty) ⟨(-88), 124813, (some ⟨(-175317), (-2998), 100, (-24132)⟩)⟩ (.node .empty ⟨(-86), 132245, (some ⟨(-177336), (-1272), 0, (-25475)⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-94), 103812, (some ⟨(-169453), (-11359), 761, (-17863)⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-94), 103812, (some ⟨(-169453), (-11359), 761, (-17863)⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-104), 71838, (some ⟨(-164484), (-18083), 6599, (-12253)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-104), 71838, (some ⟨(-164484), (-18083), 6599, (-12253)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-83), 143624, (some ⟨(-180647), 1061, 131, (-27427)⟩)⟩ .empty) ⟨(-82), 147484, (some ⟨(-182034), 2066, 406, (-28331)⟩)⟩ .empty) ⟨(-81), 151336, (some ⟨(-183263), 2778, 579, (-29007)⟩)⟩ (.node .empty ⟨(-80), 155214, (some ⟨(-184674), 3660, 898, (-29862)⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-78), 162878, (some ⟨(-186427), 3956, 792, (-30310)⟩)⟩ .empty) ⟨(-77), 166702, (some ⟨(-188593), 5566, 1732, (-31952)⟩)⟩ .empty) ⟨(-76), 170394, (some ⟨(-191414), 7800, 3204, (-34279)⟩)⟩ (.node .empty ⟨(-75), 174171, (some ⟨(-192731), 8271, 3593, (-34980)⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-79), 159039, (some ⟨(-185844), 4177, 1055, (-30418)⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-79), 159039, (some ⟨(-185844), 4177, 1055, (-30418)⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-73), 181751, (some ⟨(-195324), 9097, 4411, (-36362)⟩)⟩ .empty) ⟨(-72), 185567, (some ⟨(-196086), 8938, 4453, (-36517)⟩)⟩ .empty) ⟨(-71), 189380, (some ⟨(-196721), 8656, 4416, (-36554)⟩)⟩ (.node .empty ⟨(-70), 193209, (some ⟨(-197342), 8368, 4381, (-36589)⟩)⟩ .empty)) ⟨(-69), 197061, (some ⟨(-197947), 8076, 4347, (-36623)⟩)⟩ (.node (.node .empty ⟨(-68), 200389, (some ⟨(-200359), 5329, 5603, (-35367)⟩)⟩ .empty) ⟨(-67), 204184, (some ⟨(-201778), 3759, 6165, (-34805)⟩)⟩ (.node .empty ⟨(-66), 207991, (some ⟨(-203186), 2084, 6732, (-34238)⟩)⟩ .empty)))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-74), 177973, (some ⟨(-194067), 8730, 4017, (-35704)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-74), 177973, (some ⟨(-194067), 8730, 4017, (-35704)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-84), 139797, (some ⟨(-179440), 218, 0, (-26695)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-84), 139797, (some ⟨(-179440), 218, 0, (-26695)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-124), 19498, (some ⟨(-143745), 19993, 8804, (-32166)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-124), 19498, (some ⟨(-143745), 19993, 8804, (-32166)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-64), 215624, (some ⟨(-206058), (-2005), 7949, (-32853)⟩)⟩ .empty) ⟨(-63), 219440, (some ⟨(-206882), (-3368), 8170, (-32519)⟩)⟩ .empty) ⟨(-62), 223254, (some ⟨(-207131), (-3836), 8036, (-32614)⟩)⟩ (.node .empty ⟨(-61), 227078, (some ⟨(-208167), (-5844), 8451, (-32032)⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-59), 234689, (some ⟨(-209171), (-8267), 8660, (-31621)⟩)⟩ .empty) ⟨(-58), 238495, (some ⟨(-209579), (-9462), 8742, (-31439)⟩)⟩ .empty) ⟨(-57), 242285, (some ⟨(-210231), (-11306), 9020, (-31007)⟩)⟩ (.node .empty ⟨(-56), 246112, (some ⟨(-210247), (-11907), 8893, (-31084)⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-60), 230903, (some ⟨(-208403), (-6470), 8358, (-32072)⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-60), 230903, (some ⟨(-208403), (-6470), 8358, (-32072)⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-54), 253771, (some ⟨(-210303), (-13411), 8734, (-31118)⟩)⟩ .empty) ⟨(-53), 257571, (some ⟨(-210482), (-14736), 8815, (-30927)⟩)⟩ .empty) ⟨(-52), 261366, (some ⟨(-210582), (-15996), 8871, (-30766)⟩)⟩ (.node .empty ⟨(-51), 265222, (some ⟨(-210293), (-16249), 8653, (-30962)⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-49), 272927, (some ⟨(-209705), (-16838), 8267, (-31299)⟩)⟩ .empty) ⟨(-48), 276777, (some ⟨(-209372), (-17047), 8067, (-31482)⟩)⟩ .empty) ⟨(-47), 280636, (some ⟨(-209107), (-17543), 7941, (-31567)⟩)⟩ (.node .empty ⟨(-46), 284465, (some ⟨(-208943), (-18603), 7946, (-31473)⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-50), 269059, (some ⟨(-210066), (-16742), 8507, (-31067)⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-50), 269059, (some ⟨(-210066), (-16742), 8507, (-31067)⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-55), 249943, (some ⟨(-210328), (-12737), 8836, (-31072)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-55), 249943, (some ⟨(-210328), (-12737), 8836, (-31072)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-44), 292112, (some ⟨(-208401), (-20384), 7874, (-31397)⟩)⟩ .empty) ⟨(-43), 295927, (some ⟨(-208101), (-21468), 7876, (-31305)⟩)⟩ .empty) ⟨(-42), 299750, (some ⟨(-207597), (-21578), 7677, (-31494)⟩)⟩ (.node .empty ⟨(-40), 307303, (some ⟨(-206837), (-24160), 7758, (-31198)⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-36), 323090, (some ⟨(-204884), (-27078), 7729, (-30984)⟩)⟩ .empty) ⟨(-34), 330805, (some ⟨(-206014), (-29677), 9526, (-28970)⟩)⟩ .empty) ⟨(-32), 338461, (some ⟨(-213296), (-37510), 16466, (-21378)⟩)⟩ (.node .empty ⟨(-30), 345484, (some ⟨(-215813), (-41455), 19004, (-18511)⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-38), 315083, (some ⟨(-205735), (-25391), 7569, (-31285)⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-38), 315083, (some ⟨(-205735), (-25391), 7569, (-31285)⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-26), 358225, (some ⟨(-215628), (-43482), 19204, (-18142)⟩)⟩ .empty) ⟨(-24), 364632, (some ⟨(-214254), (-44690), 18478, (-18482)⟩)⟩ .empty) ⟨(-22), 371041, (some ⟨(-212947), (-46965), 17980, (-18066)⟩)⟩ (.node .empty ⟨(-20), 377424, (some ⟨(-211487), (-49333), 17469, (-17547)⟩)⟩ .empty)) ⟨(-17), 386826, (some ⟨(-208348), (-55827), 16464, (-15080)⟩)⟩ (.node (.node .empty ⟨(-14), 396635, (some ⟨(-204678), (-61785), 15195, (-12701)⟩)⟩ .empty) ⟨(-11), 406287, (some ⟨(-201045), (-64132), 13827, (-12322)⟩)⟩ (.node .empty ⟨(-8), 416141, (some ⟨(-196174), (-67772), 11801, (-11124)⟩)⟩ .empty)))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-28), 351845, (some ⟨(-216545), (-42807), 19720, (-17682)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-28), 351845, (some ⟨(-216545), (-42807), 19720, (-17682)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-45), 288312, (some ⟨(-208551), (-18822), 7763, (-31638)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-45), 288312, (some ⟨(-208551), (-18822), 7763, (-31638)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨(-3), 433459, (some ⟨(-184196), (-72537), 5866, (-9675)⟩)⟩ .empty) ⟨(-1), 439097, (some ⟨(-181418), (-73069), 4988, (-10268)⟩)⟩ .empty) ⟨1, 445959, (some ⟨(-177885), (-73881), 3661, (-10361)⟩)⟩ (.node .empty ⟨3, 453424, (some ⟨(-174965), (-74457), 2857, (-10792)⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨7, 468487, (some ⟨(-169906), (-72848), 2258, (-13708)⟩)⟩ .empty) ⟨9, 475750, (some ⟨(-168106), (-70520), 2779, (-16421)⟩)⟩ .empty) ⟨11, 482662, (some ⟨(-167593), (-67246), 4514, (-20398)⟩)⟩ (.node .empty ⟨13, 489017, (some ⟨(-164895), (-65876), 4747, (-22221)⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨5, 460987, (some ⟨(-172012), (-74833), 2123, (-11312)⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨5, 460987, (some ⟨(-172012), (-74833), 2123, (-11312)⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlr : Staircase := (.node (.node (.node (.node .empty ⟨17, 500222, (some ⟨(-160987), (-64052), 6791, (-26476)⟩)⟩ .empty) ⟨19, 505901, (some ⟨(-157239), (-66703), 6471, (-25912)⟩)⟩ .empty) ⟨21, 511500, (some ⟨(-153054), (-68303), 6007, (-25698)⟩)⟩ (.node .empty ⟨23, 516961, (some ⟨(-148684), (-69769), 5509, (-25497)⟩)⟩ .empty)) ⟨25, 522318, (some ⟨(-144155), (-71272), 4987, (-25245)⟩)⟩ (.node (.node .empty ⟨27, 527588, (some ⟨(-139435), (-73264), 4439, (-24771)⟩)⟩ .empty) ⟨29, 532704, (some ⟨(-134446), (-75693), 3827, (-24080)⟩)⟩ (.node .empty ⟨31, 537639, (some ⟨(-129427), (-76774), 3173, (-23832)⟩)⟩ .empty)))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨15, 494322, (some ⟨(-164850), (-62765), 7232, (-26522)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨15, 494322, (some ⟨(-164850), (-62765), 7232, (-26522)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨35, 547007, (some ⟨(-119322), (-80549), 2079, (-22167)⟩)⟩ .empty) ⟨37, 551153, (some ⟨(-114531), (-84281), 1899, (-19918)⟩)⟩ .empty) ⟨39, 555260, (some ⟨(-109908), (-86936), 1689, (-18016)⟩)⟩ (.node .empty ⟨41, 559307, (some ⟨(-105084), (-88591), 1196, (-16694)⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨47, 570633, (some ⟨(-91986), (-90361), 26, (-13876)⟩)⟩ .empty) ⟨50, 576085, (some ⟨(-86657), (-90218), 0, (-12707)⟩)⟩ .empty) ⟨53, 581775, (some ⟨(-81632), (-87874), 0, (-13069)⟩)⟩ (.node .empty ⟨57, 589004, (some ⟨(-74979), (-87142), 0, (-11939)⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨44, 565112, (some ⟨(-98395), (-89718), 608, (-15214)⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨44, 565112, (some ⟨(-98395), (-89718), 608, (-15214)⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrr : Staircase := (.node (.node (.node (.node .empty ⟨65, 603649, (some ⟨(-62717), (-87832), 0, (-8493)⟩)⟩ .empty) ⟨70, 611129, (some ⟨(-56270), (-89235), 0, (-6369)⟩)⟩ .empty) ⟨75, 618284, (some ⟨(-50434), (-94023), 0, (-2518)⟩)⟩ (.node .empty ⟨80, 625329, (some ⟨(-45626), (-98794), 0, 0⟩)⟩ .empty)) ⟨85, 633098, (some ⟨(-36921), (-94669), (-2815), (-3890)⟩)⟩ (.node (.node .empty ⟨89, 639159, (some ⟨(-29730), (-91935), (-4915), (-6029)⟩)⟩ .empty) ⟨93, 644821, (some ⟨(-21682), (-83669), (-7212), (-10933)⟩)⟩ (.node .empty ⟨97, 649661, (some ⟨(-12209), (-65860), (-9596), (-20142)⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨61, 596501, (some ⟨(-68667), (-86486), 0, (-10874)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨61, 596501, (some ⟨(-68667), (-86486), 0, (-10874)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨33, 542422, (some ⟨(-124428), (-77319), 2514, (-23739)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨33, 542422, (some ⟨(-124428), (-77319), 2514, (-23739)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-5), 426403, (some ⟨(-189162), (-71387), 8346, (-9936)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-5), 426403, (some ⟨(-189162), (-71387), 8346, (-9936)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-65), 211809, (some ⟨(-204937), (-267), 7550, (-33397)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-65), 211809, (some ⟨(-204937), (-267), 7550, (-33397)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 9 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-151), (-37215), (some ⟨(-92296), 21406, 0, (-37064)⟩)⟩ .empty) ⟨(-127), 15455, (some ⟨(-121240), 26246, 372, (-40125)⟩)⟩ .empty) ⟨(-111), 54731, (some ⟨(-140621), 23580, 1462, (-39508)⟩)⟩ (.node (.node .empty ⟨(-99), 82170, (some ⟨(-154818), 15652, 4016, (-36954)⟩)⟩ .empty) ⟨(-90), 109185, (some ⟨(-162446), 11042, 4387, (-36583)⟩)⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-75), 149569, (some ⟨(-177839), (-8062), 11135, (-29163)⟩)⟩ .empty) ⟨(-70), 164272, (some ⟨(-179948), (-9627), 10920, (-29247)⟩)⟩ .empty) ⟨(-65), 179393, (some ⟨(-181694), (-11264), 10677, (-29354)⟩)⟩ (.node .empty ⟨(-61), 191562, (some ⟨(-184001), (-13295), 11251, (-28611)⟩)⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-82), 133921, (some ⟨(-167668), 7042, 4555, (-36415)⟩)⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-82), 133921, (some ⟨(-167668), 7042, 4555, (-36415)⟩)⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-53), 216883, (some ⟨(-183468), (-20833), 9485, (-26309)⟩)⟩ .empty) ⟨(-49), 229981, (some ⟨(-181148), (-22699), 7432, (-26463)⟩)⟩ .empty) ⟨(-46), 239897, (some ⟨(-179901), (-21403), 6449, (-28274)⟩)⟩ (.node .empty ⟨(-43), 249622, (some ⟨(-179750), (-17539), 6566, (-31945)⟩)⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-37), 269544, (some ⟨(-177861), (-18261), 6039, (-33409)⟩)⟩ .empty) ⟨(-34), 279434, (some ⟨(-176593), (-19228), 5718, (-33649)⟩)⟩ .empty) ⟨(-31), 289137, (some ⟨(-175352), (-20737), 5550, (-33691)⟩)⟩ (.node .empty ⟨(-29), 295606, (some ⟨(-174310), (-21408), 5370, (-33816)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-40), 259614, (some ⟨(-178806), (-16966), 6295, (-33261)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-40), 259614, (some ⟨(-178806), (-16966), 6295, (-33261)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-57), 203923, (some ⟨(-185188), (-14984), 11153, (-28568)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-57), 203923, (some ⟨(-185188), (-14984), 11153, (-28568)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-25), 308295, (some ⟨(-172096), (-23123), 5109, (-33934)⟩)⟩ .empty) ⟨(-23), 314666, (some ⟨(-170808), (-23603), 4917, (-34086)⟩)⟩ .empty) ⟨(-21), 320691, (some ⟨(-169564), (-24964), 4890, (-33999)⟩)⟩ (.node .empty ⟨(-19), 326862, (some ⟨(-168141), (-25713), 4756, (-34071)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-13), 345423, (some ⟨(-164130), (-29455), 5110, (-33405)⟩)⟩ .empty) ⟨(-10), 354519, (some ⟨(-161738), (-31105), 5151, (-33226)⟩)⟩ .empty) ⟨(-7), 365806, (some ⟨(-159308), (-33745), 5452, (-32705)⟩)⟩ (.node .empty ⟨(-4), 374488, (some ⟨(-156238), (-33554), 4979, (-33194)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-16), 336254, (some ⟨(-165883), (-26849), 4575, (-34157)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-16), 336254, (some ⟨(-165883), (-26849), 4575, (-34157)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨3, 395367, (some ⟨(-148254), (-36788), 3894, (-32505)⟩)⟩ .empty) ⟨7, 407268, (some ⟨(-143122), (-38981), 3106, (-31803)⟩)⟩ .empty) ⟨12, 421455, (some ⟨(-136811), (-41078), 2246, (-30873)⟩)⟩ (.node .empty ⟨17, 435075, (some ⟨(-130370), (-42589), 1287, (-30009)⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨32, 471862, (some ⟨(-115547), (-50375), 0, (-23598)⟩)⟩ .empty) ⟨42, 493426, (some ⟨(-106182), (-42374), 0, (-30801)⟩)⟩ .empty) ⟨56, 522881, (some ⟨(-91577), (-45020), 1297, (-32855)⟩)⟩ (.node .empty ⟨78, 553943, (some ⟨(-59707), (-53648), 0, (-26145)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨24, 452739, (some ⟨(-127760), (-51531), 4250, (-21641)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨24, 452739, (some ⟨(-127760), (-51531), 4250, (-21641)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-1), 383099, (some ⟨(-153010), (-33313), 4438, (-33755)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-1), 383099, (some ⟨(-153010), (-33313), 4438, (-33755)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-27), 301999, (some ⟨(-173228), (-22194), 5222, (-33898)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-27), 301999, (some ⟨(-173228), (-22194), 5222, (-33898)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box019
