module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box027
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-10000),(-5000),14000,17000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-192), (-54245), none⟩ .empty) ⟨(-191), (-54212), none⟩ (.node .empty ⟨(-190), (-54179), none⟩ .empty)) ⟨(-189), (-54145), none⟩ (.node (.node .empty ⟨(-188), (-54111), none⟩ .empty) ⟨(-187), (-54077), none⟩ (.node .empty ⟨(-186), (-54041), none⟩ .empty)))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-184), (-53969), none⟩ .empty) ⟨(-183), (-53932), none⟩ (.node .empty ⟨(-182), (-53895), none⟩ .empty)) ⟨(-181), (-53857), none⟩ (.node (.node .empty ⟨(-180), (-53818), none⟩ .empty) ⟨(-179), (-53778), none⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-185), (-54006), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-185), (-54006), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrl : Staircase := (.node (.node (.node .empty ⟨(-177), (-53697), none⟩ .empty) ⟨(-176), (-53656), none⟩ (.node .empty ⟨(-175), (-53613), none⟩ .empty)) ⟨(-174), (-53571), none⟩ (.node (.node .empty ⟨(-173), (-53527), none⟩ .empty) ⟨(-172), (-53482), none⟩ (.node .empty ⟨(-171), (-53437), none⟩ .empty)))
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := (.node (.node (.node .empty ⟨(-169), (-53344), none⟩ .empty) ⟨(-168), (-53297), none⟩ (.node .empty ⟨(-167), (-53248), none⟩ .empty)) ⟨(-166), (-53199), none⟩ (.node (.node .empty ⟨(-165), (-53148), none⟩ .empty) ⟨(-164), (-53097), none⟩ .empty))
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by decide +kernel
def g1llr : Staircase := .node g1llrl ⟨(-170), (-53391), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-170), (-53391), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-178), (-53738), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-178), (-53738), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-162), (-52992), none⟩ .empty) ⟨(-161), (-52938), none⟩ (.node .empty ⟨(-160), (-52883), none⟩ .empty)) ⟨(-159), (-52827), none⟩ (.node (.node .empty ⟨(-158), (-52769), none⟩ .empty) ⟨(-157), (-52711), none⟩ (.node .empty ⟨(-156), (-52652), none⟩ .empty)))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-154), (-52529), none⟩ .empty) ⟨(-153), (-52466), none⟩ (.node .empty ⟨(-152), (-52402), none⟩ .empty)) ⟨(-151), (-52337), none⟩ (.node (.node .empty ⟨(-150), (-52270), none⟩ .empty) ⟨(-149), (-52202), none⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-155), (-52591), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-155), (-52591), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrl : Staircase := (.node (.node (.node .empty ⟨(-147), (-52062), none⟩ .empty) ⟨(-146), (-51989), none⟩ (.node .empty ⟨(-145), (-51916), none⟩ .empty)) ⟨(-144), (-51840), none⟩ (.node (.node .empty ⟨(-143), (-51763), none⟩ .empty) ⟨(-142), (-51685), none⟩ (.node .empty ⟨(-141), (-51605), none⟩ .empty)))
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := (.node (.node (.node .empty ⟨(-139), (-51439), none⟩ .empty) ⟨(-138), (-51354), none⟩ (.node .empty ⟨(-137), (-51266), none⟩ .empty)) ⟨(-136), (-51177), none⟩ (.node (.node .empty ⟨(-135), (-51086), none⟩ .empty) ⟨(-134), (-50993), none⟩ .empty))
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by decide +kernel
def g1lrr : Staircase := .node g1lrrl ⟨(-140), (-51523), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-140), (-51523), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-148), (-52133), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-148), (-52133), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-163), (-53045), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-163), (-53045), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-132), (-50800), none⟩ .empty) ⟨(-131), (-50700), none⟩ (.node .empty ⟨(-130), (-50599), none⟩ .empty)) ⟨(-129), (-50494), none⟩ (.node (.node .empty ⟨(-128), (-50388), none⟩ .empty) ⟨(-127), (-50278), none⟩ (.node .empty ⟨(-126), (-50166), none⟩ .empty)))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-124), (-49935), none⟩ .empty) ⟨(-123), (-49815), none⟩ (.node .empty ⟨(-122), (-49692), none⟩ .empty)) ⟨(-53), (-49616), (some ⟨0, (-25952), 0, (-22095)⟩)⟩ (.node (.node .empty ⟨(-45), (-47641), (some ⟨0, (-32560), 0, (-17290)⟩)⟩ .empty) ⟨(-40), (-42541), (some ⟨0, (-49674), 0, (-4843)⟩)⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-125), (-50052), none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-125), (-50052), none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrl : Staircase := (.node (.node (.node .empty ⟨(-38), (-39332), (some ⟨12, (-51196), (-19), 0⟩)⟩ .empty) ⟨(-37), (-36579), (some ⟨1345, (-49378), (-2113), 0⟩)⟩ (.node .empty ⟨(-36), (-33416), (some ⟨2592, (-47311), (-4365), 0⟩)⟩ .empty)) ⟨(-35), (-29844), (some ⟨4350, (-46507), (-7354), 0⟩)⟩ (.node (.node .empty ⟨(-34), (-25743), (some ⟨5337, (-43691), (-9935), 0⟩)⟩ .empty) ⟨(-33), (-21078), (some ⟨6749, (-41574), (-13155), 0⟩)⟩ (.node .empty ⟨(-32), (-15728), (some ⟨7484, (-39788), (-15923), 921⟩)⟩ .empty)))
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := (.node (.node (.node .empty ⟨(-30), (-2717), (some ⟨8365, (-36402), (-21809), 3995⟩)⟩ .empty) ⟨(-29), 5184, (some ⟨8681, (-34722), (-25207), 6046⟩)⟩ (.node .empty ⟨(-28), 14211, (some ⟨7650, (-26230), (-29684), 4756⟩)⟩ .empty)) ⟨(-27), 24533, (some ⟨6138, (-17365), (-34585), 3487⟩)⟩ (.node (.node .empty ⟨(-26), 36308, (some ⟨3789, (-9591), (-39265), 3602⟩)⟩ .empty) ⟨(-25), 49774, (some ⟨1378, (-3008), (-44340), 4916⟩)⟩ .empty))
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by decide +kernel
def g1rlr : Staircase := .node g1rlrl ⟨(-31), (-9662), (some ⟨8045, (-38616), (-18661), 2584⟩)⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-31), (-9662), (some ⟨8045, (-38616), (-18661), 2584⟩)⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-39), (-41107), (some ⟨0, (-54483), 0, (-1346)⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-39), (-41107), (some ⟨0, (-54483), 0, (-1346)⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrll : Staircase := (.node (.node (.node .empty ⟨(-23), 83741, (some ⟨0, 0, (-56809), 15839⟩)⟩ .empty) ⟨(-22), 105619, (some ⟨0, 0, (-64914), 23944⟩)⟩ (.node .empty ⟨(-21), 129803, (some ⟨(-77326), 66279, (-40970), 0⟩)⟩ .empty)) ⟨(-20), 154407, none⟩ (.node (.node .empty ⟨(-19), 170761, none⟩ .empty) ⟨(-18), 188796, none⟩ (.node .empty ⟨(-17), 208693, none⟩ .empty)))
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := (.node (.node (.node .empty ⟨(-15), 254838, none⟩ .empty) ⟨(-14), 281466, none⟩ (.node .empty ⟨(-13), 310694, none⟩ .empty)) ⟨(-12), 342642, none⟩ (.node (.node .empty ⟨(-11), 365668, (some ⟨(-465722), 81796, 40970, 0⟩)⟩ .empty) ⟨(-10), 388995, (some ⟨(-523868), (-130967), 102483, 72427⟩)⟩ .empty))
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by decide +kernel
def g1rrl : Staircase := .node g1rrll ⟨(-16), 230642, none⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-16), 230642, none⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrl : Staircase := (.node (.node (.node .empty ⟨(-8), 419313, (some ⟨(-547160), (-222284), 117685, 102364⟩)⟩ .empty) ⟨(-7), 433944, (some ⟨(-560727), (-262967), 126259, 120359⟩)⟩ (.node .empty ⟨(-6), 448702, (some ⟨(-553387), (-303299), 123372, 129683⟩)⟩ .empty)) ⟨(-4), 479132, (some ⟨(-549552), (-381050), 123356, 156138⟩)⟩ (.node (.node .empty ⟨(-2), 515040, (some ⟨(-518603), (-446356), 108705, 170741⟩)⟩ .empty) ⟨(-1), 536054, (some ⟨(-524860), (-494579), 112290, 192441⟩)⟩ .empty))
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := (.node (.node (.node .empty ⟨1, 587249, (some ⟨(-447410), (-524458), 76517, 181888⟩)⟩ .empty) ⟨2, 617123, (some ⟨(-394028), (-513705), 55175, 164516⟩)⟩ (.node .empty ⟨3, 647928, (some ⟨(-328886), (-482692), 32894, 140009⟩)⟩ .empty)) ⟨4, 677654, (some ⟨(-240491), (-404797), 8713, 98322⟩)⟩ (.node (.node .empty ⟨5, 704028, (some ⟨(-192984), (-348618), 0, 70450⟩)⟩ .empty) ⟨6, 726567, (some ⟨(-83144), (-159918), (-8936), 0⟩)⟩ .empty))
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := .node g1rrrl ⟨0, 559997, (some ⟨(-487059), (-508235), 93741, 185354⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨0, 559997, (some ⟨(-487059), (-508235), 93741, 185354⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-9), 405664, (some ⟨(-530023), (-132506), 97239, 67312⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-9), 405664, (some ⟨(-530023), (-132506), 97239, 67312⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-24), 65351, (some ⟨0, 0, (-50000), 9030⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-24), 65351, (some ⟨0, 0, (-50000), 9030⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-133), (-50898), none⟩ g1r
private theorem g1_point : checker1 ⟨(-133), (-50898), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-144), (-103757), none⟩ .empty) ⟨(-143), (-103605), none⟩ .empty) ⟨(-142), (-103450), none⟩ (.node (.node .empty ⟨(-141), (-103292), none⟩ .empty) ⟨(-140), (-103131), none⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-138), (-102797), none⟩ .empty) ⟨(-137), (-102625), none⟩ .empty) ⟨(-136), (-102450), none⟩ (.node .empty ⟨(-135), (-102270), none⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-139), (-102966), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-139), (-102966), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-133), (-101899), none⟩ .empty) ⟨(-132), (-101707), none⟩ .empty) ⟨(-131), (-101511), none⟩ (.node (.node .empty ⟨(-130), (-101311), none⟩ .empty) ⟨(-129), (-101106), none⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-127), (-100681), none⟩ .empty) ⟨(-126), (-100462), none⟩ .empty) ⟨(-125), (-100237), none⟩ (.node .empty ⟨(-124), (-100007), none⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-128), (-100896), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-128), (-100896), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-134), (-102087), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-134), (-102087), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-122), (-99530), none⟩ .empty) ⟨(-72), (-99307), (some ⟨0, (-25701), 0, (-22278)⟩)⟩ .empty) ⟨(-54), (-94167), (some ⟨(-2680), (-21230), 0, (-23560)⟩)⟩ (.node (.node .empty ⟨(-50), (-88722), (some ⟨(-5231), (-17530), 0, (-20679)⟩)⟩ .empty) ⟨(-47), (-80931), (some ⟨(-8951), (-16476), (-895), (-16886)⟩)⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-44), (-67161), (some ⟨(-11026), 714, (-8557), (-24858)⟩)⟩ .empty) ⟨(-43), (-61160), (some ⟨(-13211), 7393, (-10766), (-27688)⟩)⟩ .empty) ⟨(-42), (-55666), (some ⟨(-16694), 11042, (-12378), (-28592)⟩)⟩ (.node .empty ⟨(-41), (-49689), (some ⟨(-21648), 13414, (-12946), (-28024)⟩)⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-45), (-72849), (some ⟨(-10387), (-8301), (-5032), (-19847)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-45), (-72849), (some ⟨(-10387), (-8301), (-5032), (-19847)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-39), (-38158), (some ⟨(-48568), 32125, (-5547), (-35423)⟩)⟩ .empty) ⟨(-38), (-31617), (some ⟨(-54502), 35912, (-5332), (-35638)⟩)⟩ .empty) ⟨(-37), (-24943), (some ⟨(-60959), 40147, (-5005), (-35965)⟩)⟩ (.node .empty ⟨(-36), (-18027), (some ⟨(-68070), 44693, (-4567), (-36403)⟩)⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-34), (-2546), (some ⟨(-84507), 55481, (-3067), (-37903)⟩)⟩ .empty) ⟨(-33), 5765, (some ⟨(-94087), 61503, (-1949), (-39021)⟩)⟩ .empty) ⟨(-32), 14347, (some ⟨(-106445), 67952, 0, (-40970)⟩)⟩ (.node .empty ⟨(-31), 23689, (some ⟨(-117770), 67952, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-35), (-10490), (some ⟨(-75858), 49925, (-3912), (-37058)⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-35), (-10490), (some ⟨(-75858), 49925, (-3912), (-37058)⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-40), (-44061), (some ⟨(-43257), 28375, (-5728), (-35242)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-40), (-44061), (some ⟨(-43257), 28375, (-5728), (-35242)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-123), (-99771), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-123), (-99771), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-29), 45205, (some ⟨(-139190), 70062, 0, (-40970)⟩)⟩ .empty) ⟨(-28), 57291, (some ⟨(-150867), 70062, 0, (-40970)⟩)⟩ .empty) ⟨(-27), 70350, (some ⟨(-162544), 70062, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-26), 84330, (some ⟨(-174850), 69642, 619, (-40351)⟩)⟩ .empty) ⟨(-25), 98893, (some ⟨(-190093), 64984, 4113, (-36857)⟩)⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-23), 121094, (some ⟨(-239116), 4219, 31747, (-9223)⟩)⟩ .empty) ⟨(-22), 133784, (some ⟨(-248384), 1514, 32877, (-8093)⟩)⟩ .empty) ⟨(-21), 147149, (some ⟨(-257689), (-1879), 34108, (-6705)⟩)⟩ (.node .empty ⟨(-20), 161187, (some ⟨(-266508), (-5809), 34996, (-5489)⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-24), 108525, (some ⟨(-218054), 29698, 20298, (-20672)⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-24), 108525, (some ⟨(-218054), 29698, 20298, (-20672)⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-18), 191270, (some ⟨(-282471), (-14135), 35908, (-3884)⟩)⟩ .empty) ⟨(-17), 207343, (some ⟨(-284654), (-16091), 31546, (-8083)⟩)⟩ .empty) ⟨(-16), 226304, (some ⟨(-289230), (-19633), 30176, (-9157)⟩)⟩ (.node (.node .empty ⟨(-15), 244552, (some ⟨(-288381), (-20550), 25447, (-13810)⟩)⟩ .empty) ⟨(-14), 263794, (some ⟨(-287661), (-21738), 22079, (-17079)⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-12), 303871, (some ⟨(-286493), (-25404), 17700, (-21153)⟩)⟩ .empty) ⟨(-11), 324367, (some ⟨(-285739), (-27889), 16262, (-22383)⟩)⟩ .empty) ⟨(-10), 344975, (some ⟨(-284614), (-30724), 15107, (-23302)⟩)⟩ (.node .empty ⟨(-9), 365583, (some ⟨(-282976), (-33865), 14156, (-23991)⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-13), 283620, (some ⟨(-287057), (-23328), 19561, (-19465)⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-13), 283620, (some ⟨(-287057), (-23328), 19561, (-19465)⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-19), 175891, (some ⟨(-274908), (-9944), 35704, (-4437)⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-19), 175891, (some ⟨(-274908), (-9944), 35704, (-4437)⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨(-7), 404966, (some ⟨(-298248), (-76694), 30311, (-4090)⟩)⟩ .empty) ⟨(-6), 423034, (some ⟨(-295717), (-93975), 31468, 0⟩)⟩ .empty) ⟨(-5), 440372, (some ⟨(-287258), (-104643), 29514, 0⟩)⟩ (.node (.node .empty ⟨(-4), 457385, (some ⟨(-276024), (-114535), 26991, 0⟩)⟩ .empty) ⟨(-3), 474164, (some ⟨(-262385), (-123158), 23910, 0⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨(-1), 506304, (some ⟨(-230232), (-136575), 17067, 0⟩)⟩ .empty) ⟨0, 521607, (some ⟨(-214196), (-139750), 14256, 0⟩)⟩ .empty) ⟨1, 536219, (some ⟨(-195916), (-143464), 10412, 0⟩)⟩ (.node .empty ⟨2, 548992, (some ⟨(-186976), (-140257), 11091, 0⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨(-2), 490479, (some ⟨(-246970), (-130552), 20581, 0⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-2), 490479, (some ⟨(-246970), (-130552), 20581, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨4, 574586, (some ⟨(-163161), (-140511), 8207, 0⟩)⟩ .empty) ⟨5, 586909, (some ⟨(-149246), (-141355), 5805, 0⟩)⟩ .empty) ⟨6, 598916, (some ⟨(-147613), (-151783), 8938, 7368⟩)⟩ (.node .empty ⟨7, 610860, (some ⟨(-125808), (-145020), 2486, 1774⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨9, 634145, (some ⟨(-107089), (-143605), 0, 0⟩)⟩ .empty) ⟨10, 646675, (some ⟨(-94856), (-144250), (-2077), 0⟩)⟩ .empty) ⟨11, 659258, (some ⟨(-78898), (-143948), (-5280), 0⟩)⟩ (.node .empty ⟨12, 673009, (some ⟨(-54831), (-123813), (-10584), (-8608)⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨8, 622472, (some ⟨(-112926), (-142768), 0, 0⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨8, 622472, (some ⟨(-112926), (-142768), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨3, 562049, (some ⟨(-177555), (-139022), 10801, 0⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨3, 562049, (some ⟨(-177555), (-139022), 10801, 0⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-8), 386671, (some ⟨(-300836), (-65677), 30510, (-4986)⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨(-8), 386671, (some ⟨(-300836), (-65677), 30510, (-4986)⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-30), 33975, (some ⟨(-129096), 67952, 0, (-40970)⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-30), 33975, (some ⟨(-129096), 67952, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 7 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-96), (-136253), none⟩ .empty) ⟨(-95), (-135529), none⟩ (.node .empty ⟨(-94), (-134784), none⟩ .empty)) ⟨(-93), (-134016), none⟩ (.node (.node .empty ⟨(-92), (-133225), none⟩ .empty) ⟨(-91), (-132409), none⟩ .empty))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-89), (-130699), none⟩ .empty) ⟨(-88), (-129803), none⟩ .empty) ⟨(-87), (-128879), none⟩ (.node (.node .empty ⟨(-86), (-127924), none⟩ .empty) ⟨(-85), (-126938), none⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-90), (-131567), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-90), (-131567), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-83), (-124867), none⟩ .empty) ⟨(-82), (-123778), none⟩ .empty) ⟨(-81), (-122653), none⟩ (.node (.node .empty ⟨(-80), (-121488), none⟩ .empty) ⟨(-79), (-120283), none⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-77), (-117742), none⟩ .empty) ⟨(-76), (-116403), none⟩ .empty) ⟨(-75), (-115016), none⟩ (.node (.node .empty ⟨(-74), (-113577), none⟩ .empty) ⟨(-73), (-112084), none⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-78), (-119035), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-78), (-119035), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-84), (-125920), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-84), (-125920), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-71), (-108927), none⟩ .empty) ⟨(-70), (-107257), none⟩ (.node .empty ⟨(-69), (-105522), none⟩ .empty)) ⟨(-68), (-103719), none⟩ (.node (.node .empty ⟨(-67), (-101844), none⟩ .empty) ⟨(-66), (-99893), none⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-64), (-95748), none⟩ .empty) ⟨(-63), (-93546), none⟩ .empty) ⟨(-62), (-91250), none⟩ (.node (.node .empty ⟨(-61), (-88857), none⟩ .empty) ⟨(-60), (-86359), none⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-65), (-97863), none⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-65), (-97863), none⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-58), (-81030), none⟩ .empty) ⟨(-57), (-78186), none⟩ .empty) ⟨(-56), (-75213), none⟩ (.node (.node .empty ⟨(-42), (-73350), (some ⟨(-71524), 28680, (-40), (-39819)⟩)⟩ .empty) ⟨(-39), (-53219), (some ⟨(-86795), 28405, 0, (-39429)⟩)⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-35), (-20524), (some ⟨(-107235), 25733, 0, (-37707)⟩)⟩ .empty) ⟨(-34), (-11197), (some ⟨(-112037), 24787, (-203), (-37161)⟩)⟩ .empty) ⟨(-33), (-4368), (some ⟨(-117339), 33542, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-32), 5643, (some ⟨(-122929), 33542, 0, (-40970)⟩)⟩ .empty) ⟨(-31), 16120, (some ⟨(-128519), 33542, 0, (-40970)⟩)⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-37), (-37691), (some ⟨(-97050), 27675, 0, (-38908)⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-37), (-37691), (some ⟨(-97050), 27675, 0, (-38908)⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-59), (-83753), none⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-59), (-83753), none⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-72), (-110535), none⟩ g3lr
private theorem g3l_point : checker3 ⟨(-72), (-110535), none⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-29), 38446, (some ⟨(-139965), 33404, 205, (-40765)⟩)⟩ .empty) ⟨(-28), 50221, (some ⟨(-147231), 32433, 1477, (-39493)⟩)⟩ (.node .empty ⟨(-27), 62526, (some ⟨(-153599), 31826, 1908, (-39062)⟩)⟩ .empty)) ⟨(-26), 75096, (some ⟨(-159935), 31097, 2309, (-38661)⟩)⟩ (.node (.node .empty ⟨(-25), 88091, (some ⟨(-166357), 30106, 2801, (-38169)⟩)⟩ .empty) ⟨(-24), 101277, (some ⟨(-173029), 28533, 3551, (-37419)⟩)⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-22), 128566, (some ⟨(-191525), 16481, 10337, (-30633)⟩)⟩ .empty) ⟨(-21), 141995, (some ⟨(-199357), 7989, 13047, (-27923)⟩)⟩ .empty) ⟨(-20), 155771, (some ⟨(-202634), 6807, 11996, (-28974)⟩)⟩ (.node (.node .empty ⟨(-19), 169830, (some ⟨(-207700), 171, 13171, (-27799)⟩)⟩ .empty) ⟨(-18), 184265, (some ⟨(-210396), (-3444), 12813, (-27870)⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-23), 114871, (some ⟨(-182416), 23140, 6950, (-34020)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-23), 114871, (some ⟨(-182416), 23140, 6950, (-34020)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-16), 214122, (some ⟨(-213187), (-9567), 11314, (-28858)⟩)⟩ .empty) ⟨(-15), 229368, (some ⟨(-214409), (-13533), 11332, (-28510)⟩)⟩ .empty) ⟨(-14), 244300, (some ⟨(-219801), (-19966), 16093, (-23213)⟩)⟩ (.node (.node .empty ⟨(-13), 258457, (some ⟨(-226552), (-27209), 22058, (-16644)⟩)⟩ .empty) ⟨(-12), 271952, (some ⟨(-229777), (-33100), 24182, (-14029)⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-10), 299657, (some ⟨(-228699), (-35974), 21931, (-16041)⟩)⟩ .empty) ⟨(-9), 314097, (some ⟨(-224666), (-36051), 18152, (-19813)⟩)⟩ .empty) ⟨(-8), 329278, (some ⟨(-221715), (-42966), 16445, (-17944)⟩)⟩ (.node (.node .empty ⟨(-7), 345044, (some ⟨(-219707), (-40711), 14747, (-22473)⟩)⟩ .empty) ⟨(-6), 360819, (some ⟨(-216866), (-42426), 13492, (-23942)⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-11), 285612, (some ⟨(-229487), (-34549), 23103, (-14987)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-11), 285612, (some ⟨(-229487), (-34549), 23103, (-14987)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-17), 199036, (some ⟨(-211719), (-5724), 11705, (-28788)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-17), 199036, (some ⟨(-211719), (-5724), 11705, (-28788)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨(-4), 392025, (some ⟨(-212435), (-51146), 13002, (-23705)⟩)⟩ .empty) ⟨(-3), 407255, (some ⟨(-206040), (-51698), 11322, (-25324)⟩)⟩ (.node .empty ⟨(-2), 422220, (some ⟨(-200802), (-55342), 10584, (-25345)⟩)⟩ .empty)) ⟨(-1), 436756, (some ⟨(-196052), (-62541), 10607, (-24023)⟩)⟩ (.node (.node .empty ⟨0, 450678, (some ⟨(-189865), (-70282), 10570, (-22641)⟩)⟩ .empty) ⟨1, 464139, (some ⟨(-180608), (-68125), 8744, (-24634)⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨3, 488748, (some ⟨(-170758), (-88357), 15609, (-11561)⟩)⟩ .empty) ⟨4, 499571, (some ⟨(-160952), (-95076), 14397, (-9532)⟩)⟩ .empty) ⟨5, 510044, (some ⟨(-152706), (-99418), 14729, (-6659)⟩)⟩ (.node (.node .empty ⟨6, 519915, (some ⟨(-140222), (-100042), 10851, (-8656)⟩)⟩ .empty) ⟨7, 529438, (some ⟨(-130305), (-101233), 9346, (-8236)⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨2, 476968, (some ⟨(-174969), (-75988), 11104, (-20035)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨2, 476968, (some ⟨(-174969), (-75988), 11104, (-20035)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨9, 547637, (some ⟨(-110464), (-100924), 5958, (-8588)⟩)⟩ .empty) ⟨10, 556304, (some ⟨(-100954), (-101416), 4557, (-7961)⟩)⟩ .empty) ⟨11, 564719, (some ⟨(-92905), (-99394), 3558, (-8803)⟩)⟩ (.node (.node .empty ⟨12, 572867, (some ⟨(-81465), (-97964), 358, (-10196)⟩)⟩ .empty) ⟨13, 580857, (some ⟨(-74636), (-97571), 0, (-9811)⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨15, 596467, (some ⟨(-63047), (-100439), 0, (-7063)⟩)⟩ .empty) ⟨16, 604162, (some ⟨(-57857), (-103380), 0, (-5134)⟩)⟩ .empty) ⟨17, 611790, (some ⟨(-54217), (-101883), 0, (-6723)⟩)⟩ (.node (.node .empty ⟨18, 620251, (some ⟨(-42870), (-91630), (-3728), (-13191)⟩)⟩ .empty) ⟨19, 627542, (some ⟨(-31058), (-78178), (-6934), (-20359)⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨14, 588697, (some ⟨(-68676), (-98605), 0, (-8584)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨14, 588697, (some ⟨(-68676), (-98605), 0, (-8584)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨8, 538687, (some ⟨(-120082), (-100763), 7385, (-8853)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨8, 538687, (some ⟨(-120082), (-100763), 7385, (-8853)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-5), 376515, (some ⟨(-213887), (-45337), 12663, (-24528)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-5), 376515, (some ⟨(-213887), (-45337), 12663, (-24528)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-30), 27063, (some ⟨(-134110), 33542, 0, (-40970)⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-30), 27063, (some ⟨(-134110), 33542, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 7 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-48), (-69432), none⟩ .empty) ⟨(-47), (-63974), none⟩ .empty) ⟨(-46), (-58258), none⟩ (.node (.node .empty ⟨(-45), (-52269), none⟩ .empty) ⟨(-44), (-45992), none⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-42), (-32508), none⟩ .empty) ⟨(-41), (-25267), none⟩ .empty) ⟨(-40), (-17667), none⟩ (.node .empty ⟨(-39), (-9689), none⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-43), (-39411), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-43), (-39411), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-34), 4552, (some ⟨(-121027), 21465, 3419, (-37551)⟩)⟩ .empty) ⟨(-33), 47325, none⟩ .empty) ⟨(-27), 54549, (some ⟨(-154400), 8060, 7764, (-33206)⟩)⟩ (.node (.node .empty ⟨(-23), 97235, (some ⟨(-165000), 5661, 6740, (-34230)⟩)⟩ .empty) ⟨(-20), 132560, (some ⟨(-171700), 3450, 6127, (-34843)⟩)⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-17), 172640, (some ⟨(-175744), 1610, 4728, (-36242)⟩)⟩ .empty) ⟨(-16), 185789, (some ⟨(-177213), 0, 4731, (-36239)⟩)⟩ .empty) ⟨(-15), 198660, (some ⟨(-178396), (-2188), 4798, (-35989)⟩)⟩ (.node .empty ⟨(-14), 207450, (some ⟨(-180179), (-7238), 5762, (-34604)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-18), 157575, (some ⟨(-174893), 2008, 5460, (-35510)⟩)⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-18), 157575, (some ⟨(-174893), 2008, 5460, (-35510)⟩)⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-38), (-1313), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-38), (-1313), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-12), 231870, (some ⟨(-182859), (-15949), 8240, (-31400)⟩)⟩ .empty) ⟨(-11), 245035, (some ⟨(-186359), (-24841), 12172, (-26727)⟩)⟩ .empty) ⟨(-10), 257724, (some ⟨(-186883), (-31409), 13521, (-24831)⟩)⟩ (.node (.node .empty ⟨(-9), 270148, (some ⟨(-184640), (-32180), 12735, (-25553)⟩)⟩ .empty) ⟨(-8), 282651, (some ⟨(-181614), (-32293), 11402, (-26876)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-6), 307841, (some ⟨(-174647), (-32286), 8720, (-29559)⟩)⟩ .empty) ⟨(-5), 320458, (some ⟨(-171101), (-32333), 7743, (-30532)⟩)⟩ .empty) ⟨(-4), 333005, (some ⟨(-167055), (-32187), 6513, (-31774)⟩)⟩ (.node .empty ⟨(-3), 345279, (some ⟨(-164934), (-33132), 7028, (-31181)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-7), 295227, (some ⟨(-178304), (-32341), 10085, (-28189)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-7), 295227, (some ⟨(-178304), (-32341), 10085, (-28189)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-1), 368967, (some ⟨(-164365), (-38328), 10527, (-27249)⟩)⟩ .empty) ⟨0, 380696, (some ⟨(-158555), (-37807), 8119, (-29700)⟩)⟩ .empty) ⟨1, 392354, (some ⟨(-155909), (-40473), 8149, (-29323)⟩)⟩ (.node (.node .empty ⟨2, 403849, (some ⟨(-150940), (-41417), 7057, (-30154)⟩)⟩ .empty) ⟨3, 415090, (some ⟨(-147299), (-44746), 6986, (-29595)⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨6, 446677, (some ⟨(-130272), (-49766), 4970, (-30271)⟩)⟩ .empty) ⟨8, 465814, (some ⟨(-116714), (-50569), 3274, (-31126)⟩)⟩ .empty) ⟨12, 498582, (some ⟨(-90878), (-60322), 3526, (-25441)⟩)⟩ (.node .empty ⟨19, 539629, (some ⟨(-50341), (-63725), 390, (-20442)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨4, 425999, (some ⟨(-141968), (-46288), 6248, (-29965)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨4, 425999, (some ⟨(-141968), (-46288), 6248, (-29965)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-2), 357259, (some ⟨(-165034), (-35707), 9180, (-28814)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-2), 357259, (some ⟨(-165034), (-35707), 9180, (-28814)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-13), 218336, (some ⟨(-181330), (-10933), 6644, (-33414)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-13), 218336, (some ⟨(-181330), (-10933), 6644, (-33414)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box027
