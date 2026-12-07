module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box033
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-30000),(-10000),17000,20000⟩
def d : ℤ := 12
def c : ℤ := 40970
def checker1 := pointPass box start 0 7 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-192), (-66536), none⟩ .empty) ⟨(-191), (-66503), none⟩ (.node .empty ⟨(-190), (-66470), none⟩ .empty)) ⟨(-189), (-66436), none⟩ (.node (.node .empty ⟨(-188), (-66402), none⟩ .empty) ⟨(-187), (-66368), none⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-185), (-66297), none⟩ .empty) ⟨(-184), (-66260), none⟩ .empty) ⟨(-183), (-66223), none⟩ (.node (.node .empty ⟨(-182), (-66186), none⟩ .empty) ⟨(-181), (-66148), none⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-186), (-66332), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-186), (-66332), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-179), (-66069), none⟩ .empty) ⟨(-178), (-66029), none⟩ .empty) ⟨(-177), (-65988), none⟩ (.node (.node .empty ⟨(-176), (-65947), none⟩ .empty) ⟨(-175), (-65904), none⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-173), (-65818), none⟩ .empty) ⟨(-172), (-65773), none⟩ .empty) ⟨(-171), (-65728), none⟩ (.node (.node .empty ⟨(-170), (-65682), none⟩ .empty) ⟨(-169), (-65635), none⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-174), (-65862), none⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-174), (-65862), none⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-180), (-66109), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-180), (-66109), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-167), (-65539), none⟩ .empty) ⟨(-166), (-65490), none⟩ .empty) ⟨(-165), (-65439), none⟩ (.node (.node .empty ⟨(-164), (-65388), none⟩ .empty) ⟨(-163), (-65336), none⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-161), (-65229), none⟩ .empty) ⟨(-160), (-65174), none⟩ .empty) ⟨(-159), (-65118), none⟩ (.node (.node .empty ⟨(-158), (-65060), none⟩ .empty) ⟨(-157), (-65002), none⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-162), (-65283), none⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-162), (-65283), none⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-155), (-64882), none⟩ .empty) ⟨(-154), (-64820), none⟩ .empty) ⟨(-153), (-64757), none⟩ (.node (.node .empty ⟨(-152), (-64693), none⟩ .empty) ⟨(-151), (-64628), none⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-149), (-64493), none⟩ .empty) ⟨(-148), (-64424), none⟩ .empty) ⟨(-147), (-64353), none⟩ (.node (.node .empty ⟨(-146), (-64280), none⟩ .empty) ⟨(-145), (-64207), none⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-150), (-64561), none⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-150), (-64561), none⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-156), (-64943), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-156), (-64943), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-168), (-65588), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-168), (-65588), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-143), (-64054), none⟩ .empty) ⟨(-142), (-63976), none⟩ (.node .empty ⟨(-141), (-63896), none⟩ .empty)) ⟨(-140), (-63814), none⟩ (.node (.node .empty ⟨(-139), (-63730), none⟩ .empty) ⟨(-138), (-63645), none⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-136), (-63468), none⟩ .empty) ⟨(-135), (-63377), none⟩ .empty) ⟨(-134), (-63284), none⟩ (.node (.node .empty ⟨(-133), (-63189), none⟩ .empty) ⟨(-132), (-63091), none⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-137), (-63557), none⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-137), (-63557), none⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-130), (-62890), none⟩ .empty) ⟨(-129), (-62785), none⟩ .empty) ⟨(-128), (-62679), none⟩ (.node (.node .empty ⟨(-127), (-62569), none⟩ .empty) ⟨(-126), (-62457), none⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-124), (-62226), none⟩ .empty) ⟨(-123), (-62106), none⟩ .empty) ⟨(-122), (-61983), none⟩ (.node (.node .empty ⟨(-121), (-61857), none⟩ .empty) ⟨(-120), (-61728), none⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-125), (-62343), none⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-125), (-62343), none⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-131), (-62991), none⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-131), (-62991), none⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-118), (-61460), none⟩ .empty) ⟨(-117), (-61321), none⟩ .empty) ⟨(-116), (-61178), none⟩ (.node (.node .empty ⟨(-115), (-61032), none⟩ .empty) ⟨(-114), (-60881), none⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-112), (-60569), none⟩ .empty) ⟨(-111), (-60407), none⟩ .empty) ⟨(-110), (-60240), none⟩ (.node (.node .empty ⟨(-109), (-60068), none⟩ .empty) ⟨(-108), (-59892), none⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-113), (-60727), none⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-113), (-60727), none⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-106), (-59525), none⟩ .empty) ⟨(-105), (-59334), none⟩ .empty) ⟨(-104), (-59138), none⟩ (.node (.node .empty ⟨(-103), (-58935), none⟩ .empty) ⟨(-102), (-58727), none⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-100), (-58292), none⟩ .empty) ⟨(-99), (-58065), none⟩ .empty) ⟨(-98), (-57831), none⟩ (.node (.node .empty ⟨(-97), (-57589), none⟩ .empty) ⟨(-96), (-57341), none⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-101), (-58513), none⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-101), (-58513), none⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-107), (-59711), none⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-107), (-59711), none⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-119), (-61595), none⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-119), (-61595), none⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-144), (-64131), none⟩ g1lr
private theorem g1l_point : checker1 ⟨(-144), (-64131), none⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-94), (-56820), none⟩ .empty) ⟨(-93), (-56547), none⟩ (.node .empty ⟨(-92), (-56266), none⟩ .empty)) ⟨(-91), (-55975), none⟩ (.node (.node .empty ⟨(-90), (-55675), none⟩ .empty) ⟨(-89), (-55365), none⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-87), (-54713), none⟩ .empty) ⟨(-86), (-54370), none⟩ .empty) ⟨(-85), (-54015), none⟩ (.node (.node .empty ⟨(-84), (-53649), none⟩ .empty) ⟨(-83), (-53269), none⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-88), (-55044), none⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-88), (-55044), none⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-81), (-52467), none⟩ .empty) ⟨(-80), (-52045), none⟩ .empty) ⟨(-79), (-51606), none⟩ (.node (.node .empty ⟨(-78), (-51151), none⟩ .empty) ⟨(-77), (-50679), none⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-75), (-49680), none⟩ .empty) ⟨(-74), (-49150), none⟩ .empty) ⟨(-73), (-48600), none⟩ (.node (.node .empty ⟨(-72), (-48027), none⟩ .empty) ⟨(-71), (-47431), none⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-76), (-50189), none⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-76), (-50189), none⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-82), (-52875), none⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-82), (-52875), none⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨(-69), (-46162), none⟩ .empty) ⟨(-68), (-45487), none⟩ .empty) ⟨(-67), (-44783), none⟩ (.node (.node .empty ⟨(-66), (-44049), none⟩ .empty) ⟨(-65), (-43281), none⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨(-63), (-41640), none⟩ .empty) ⟨(-62), (-40762), none⟩ .empty) ⟨(-61), (-39843), none⟩ (.node (.node .empty ⟨(-60), (-38879), none⟩ .empty) ⟨(-59), (-37869), none⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-64), (-42479), none⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-64), (-42479), none⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨(-57), (-35696), none⟩ .empty) ⟨(-56), (-34527), none⟩ .empty) ⟨(-55), (-33296), none⟩ (.node (.node .empty ⟨(-54), (-32001), none⟩ .empty) ⟨(-53), (-30637), none⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨(-51), (-27681), none⟩ .empty) ⟨(-50), (-26078), none⟩ .empty) ⟨(-49), (-24383), none⟩ (.node (.node .empty ⟨(-48), (-22590), none⟩ .empty) ⟨(-47), (-20690), none⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨(-52), (-29199), none⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨(-52), (-29199), none⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-58), (-36809), none⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-58), (-36809), none⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-70), (-46809), none⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-70), (-46809), none⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨(-45), (-16536), none⟩ .empty) ⟨(-44), (-14264), none⟩ (.node .empty ⟨(-43), (-11846), none⟩ .empty)) ⟨(-42), (-9271), none⟩ (.node (.node .empty ⟨(-41), (-6525), none⟩ .empty) ⟨(-40), (-3593), none⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨(-38), 2896, none⟩ .empty) ⟨(-37), 6492, none⟩ .empty) ⟨(-36), 10351, none⟩ (.node (.node .empty ⟨(-35), 14501, none⟩ .empty) ⟨(-34), 18967, none⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨(-39), (-459), none⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨(-39), (-459), none⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨(-32), 28982, none⟩ .empty) ⟨(-31), 34605, none⟩ .empty) ⟨(-30), 40696, none⟩ (.node (.node .empty ⟨(-29), 47306, none⟩ .empty) ⟨(-28), 54489, none⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨(-26), 70839, none⟩ .empty) ⟨(-25), 80156, none⟩ .empty) ⟨(-24), 90351, none⟩ (.node (.node .empty ⟨(-23), 101525, none⟩ .empty) ⟨(-22), 113791, none⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨(-27), 62310, none⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨(-27), 62310, none⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨(-33), 23782, none⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨(-33), 23782, none⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨(-20), 142116, none⟩ .empty) ⟨(-19), 158470, none⟩ .empty) ⟨(-18), 176505, none⟩ (.node (.node .empty ⟨(-17), 196402, none⟩ .empty) ⟨(-16), 218351, none⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨(-14), 269175, none⟩ .empty) ⟨(-13), 298403, none⟩ .empty) ⟨(-12), 330351, none⟩ (.node (.node .empty ⟨(-11), 365068, none⟩ .empty) ⟨(-9), 374234, (some ⟨(-570253), (-142563), 127484, 98395⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨(-15), 242547, none⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨(-15), 242547, none⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨(-7), 404032, (some ⟨(-598663), (-248638), 147038, 135036⟩)⟩ .empty) ⟨(-6), 421251, (some ⟨(-617404), (-288209), 157562, 154185⟩)⟩ .empty) ⟨(-5), 439375, (some ⟨(-614813), (-320436), 152985, 158343⟩)⟩ (.node (.node .empty ⟨(-4), 458752, (some ⟨(-608702), (-354828), 147520, 163339⟩)⟩ .empty) ⟨(-3), 480287, (some ⟨(-624410), (-401718), 156303, 185197⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨(-1), 531011, (some ⟨(-584056), (-452668), 130060, 179659⟩)⟩ .empty) ⟨0, 561265, (some ⟨(-552851), (-465702), 112741, 169854⟩)⟩ .empty) ⟨1, 594790, (some ⟨(-498859), (-461004), 88157, 149668⟩)⟩ (.node (.node .empty ⟨2, 630045, (some ⟨(-428473), (-438992), 61869, 124175⟩)⟩ .empty) ⟨3, 664107, (some ⟨(-341861), (-383870), 35350, 88220⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨(-2), 504115, (some ⟨(-592761), (-419577), 135780, 173480⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨(-2), 504115, (some ⟨(-592761), (-419577), 135780, 173480⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨(-8), 388524, (some ⟨(-579228), (-235311), 141085, 127267⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨(-8), 388524, (some ⟨(-579228), (-235311), 141085, 127267⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨(-21), 127275, none⟩ g1rrr
private theorem g1rr_point : checker1 ⟨(-21), 127275, none⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-46), (-18675), none⟩ g1rr
private theorem g1r_point : checker1 ⟨(-46), (-18675), none⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-95), (-57084), none⟩ g1r
private theorem g1_point : checker1 ⟨(-95), (-57084), none⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 7 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-144), (-128339), none⟩ .empty) ⟨(-143), (-128187), none⟩ .empty) ⟨(-142), (-128032), none⟩ (.node .empty ⟨(-141), (-127874), none⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-139), (-127548), none⟩ .empty) ⟨(-138), (-127379), none⟩ .empty) ⟨(-137), (-127207), none⟩ (.node .empty ⟨(-136), (-127032), none⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-140), (-127713), none⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-140), (-127713), none⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-134), (-126669), none⟩ .empty) ⟨(-133), (-126481), none⟩ .empty) ⟨(-132), (-126289), none⟩ (.node .empty ⟨(-131), (-126093), none⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-129), (-125688), none⟩ .empty) ⟨(-128), (-125478), none⟩ .empty) ⟨(-127), (-125263), none⟩ (.node .empty ⟨(-126), (-125044), none⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-130), (-125893), none⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-130), (-125893), none⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-135), (-126852), none⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-135), (-126852), none⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-124), (-124589), none⟩ .empty) ⟨(-123), (-124353), none⟩ .empty) ⟨(-122), (-124112), none⟩ (.node .empty ⟨(-121), (-123864), none⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-119), (-123352), none⟩ .empty) ⟨(-118), (-123086), none⟩ .empty) ⟨(-117), (-122813), none⟩ (.node .empty ⟨(-116), (-122534), none⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-120), (-123611), none⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-120), (-123611), none⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrr : Staircase := (.node (.node (.node (.node .empty ⟨(-114), (-121953), none⟩ .empty) ⟨(-113), (-121652), none⟩ .empty) ⟨(-112), (-121342), none⟩ (.node .empty ⟨(-111), (-121025), none⟩ .empty)) ⟨(-110), (-120699), none⟩ (.node (.node .empty ⟨(-109), (-120364), none⟩ .empty) ⟨(-108), (-120020), none⟩ (.node .empty ⟨(-107), (-119667), none⟩ .empty)))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-115), (-122247), none⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-115), (-122247), none⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-125), (-124819), none⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-125), (-124819), none⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-105), (-118932), none⟩ .empty) ⟨(-104), (-118548), none⟩ .empty) ⟨(-103), (-118154), none⟩ (.node .empty ⟨(-102), (-117749), none⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-100), (-116902), none⟩ .empty) ⟨(-99), (-116461), none⟩ .empty) ⟨(-98), (-116006), none⟩ (.node .empty ⟨(-97), (-115538), none⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-101), (-117332), none⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-101), (-117332), none⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-95), (-114558), none⟩ .empty) ⟨(-94), (-114045), none⟩ .empty) ⟨(-93), (-113517), none⟩ (.node .empty ⟨(-92), (-112972), none⟩ .empty)) ⟨(-91), (-112410), none⟩ (.node (.node .empty ⟨(-90), (-111830), none⟩ .empty) ⟨(-89), (-111231), none⟩ (.node .empty ⟨(-88), (-110612), none⟩ .empty)))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-96), (-115055), none⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-96), (-115055), none⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-86), (-109313), none⟩ .empty) ⟨(-85), (-108631), none⟩ .empty) ⟨(-84), (-107925), none⟩ (.node .empty ⟨(-83), (-107195), none⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-81), (-105658), none⟩ .empty) ⟨(-80), (-104848), none⟩ .empty) ⟨(-79), (-104009), none⟩ (.node .empty ⟨(-78), (-103139), none⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-82), (-106440), none⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-82), (-106440), none⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrr : Staircase := (.node (.node (.node (.node .empty ⟨(-76), (-101303), none⟩ .empty) ⟨(-75), (-100333), none⟩ .empty) ⟨(-74), (-99325), none⟩ (.node .empty ⟨(-73), (-98279), none⟩ .empty)) ⟨(-72), (-97192), none⟩ (.node (.node .empty ⟨(-71), (-96062), none⟩ .empty) ⟨(-70), (-94887), none⟩ (.node .empty ⟨(-69), (-93665), none⟩ .empty)))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-77), (-102238), none⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-77), (-102238), none⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-87), (-109973), none⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-87), (-109973), none⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-106), (-119304), none⟩ g2lr
private theorem g2l_point : checker2 ⟨(-106), (-119304), none⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-67), (-91066), none⟩ .empty) ⟨(-66), (-89685), none⟩ .empty) ⟨(-65), (-88245), none⟩ (.node .empty ⟨(-64), (-86743), none⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-62), (-83538), none⟩ .empty) ⟨(-61), (-81827), none⟩ .empty) ⟨(-60), (-80038), none⟩ (.node .empty ⟨(-59), (-78167), none⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-63), (-85175), none⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-63), (-85175), none⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllr : Staircase := (.node (.node (.node (.node .empty ⟨(-57), (-74158), none⟩ .empty) ⟨(-56), (-72008), none⟩ .empty) ⟨(-55), (-69753), none⟩ (.node .empty ⟨(-54), (-67387), none⟩ .empty)) ⟨(-53), (-64903), none⟩ (.node (.node .empty ⟨(-52), (-62292), none⟩ .empty) ⟨(-51), (-59547), none⟩ (.node .empty ⟨(-50), (-56658), none⟩ .empty)))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-58), (-76209), none⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-58), (-76209), none⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨(-48), (-50409), none⟩ .empty) ⟨(-47), (-47027), none⟩ .empty) ⟨(-46), (-43457), none⟩ (.node .empty ⟨(-45), (-39687), none⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨(-43), (-31483), none⟩ .empty) ⟨(-42), (-27017), none⟩ .empty) ⟨(-41), (-22284), none⟩ (.node .empty ⟨(-40), (-17264), none⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨(-44), (-35700), none⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-44), (-35700), none⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrr : Staircase := (.node (.node (.node (.node .empty ⟨(-38), (-6272), none⟩ .empty) ⟨(-37), (-251), none⟩ .empty) ⟨(-36), 6157, none⟩ (.node .empty ⟨(-35), 12983, none⟩ .empty)) ⟨(-34), 20259, none⟩ (.node (.node .empty ⟨(-33), 28023, none⟩ .empty) ⟨(-32), 36312, none⟩ (.node .empty ⟨(-31), 45170, none⟩ .empty)))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-39), (-11934), none⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-39), (-11934), none⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-49), (-53615), none⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-49), (-53615), none⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨(-29), 64777, none⟩ .empty) ⟨(-28), 75628, none⟩ .empty) ⟨(-27), 87251, none⟩ (.node .empty ⟨(-26), 99707, none⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨(-24), 127369, none⟩ .empty) ⟨(-23), 142710, none⟩ .empty) ⟨(-22), 151368, (some ⟨(-208676), 25468, 11205, (-29765)⟩)⟩ (.node .empty ⟨(-21), 167459, (some ⟨(-213823), 25140, 9599, (-31371)⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨(-25), 113057, none⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨(-25), 113057, none⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlr : Staircase := (.node (.node (.node (.node .empty ⟨(-19), 201338, (some ⟨(-224074), 24366, 7441, (-33529)⟩)⟩ .empty) ⟨(-18), 219026, (some ⟨(-229084), 23944, 6674, (-34296)⟩)⟩ .empty) ⟨(-17), 232789, (some ⟨(-241127), 19968, 13519, (-27451)⟩)⟩ (.node .empty ⟨(-16), 250532, (some ⟨(-247971), 18050, 13787, (-27183)⟩)⟩ .empty)) ⟨(-15), 268797, (some ⟨(-254402), 15997, 13848, (-27122)⟩)⟩ (.node (.node .empty ⟨(-14), 286965, (some ⟨(-276116), 3298, 29639, (-11331)⟩)⟩ .empty) ⟨(-13), 304582, (some ⟨(-285780), (-3980), 31495, (-9143)⟩)⟩ (.node .empty ⟨(-12), 322724, (some ⟨(-294648), (-12976), 33295, (-6593)⟩)⟩ .empty)))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨(-20), 184206, (some ⟨(-218952), 24776, 8369, (-32601)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨(-20), 184206, (some ⟨(-218952), 24776, 8369, (-32601)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨(-10), 359377, (some ⟨(-305252), (-31221), 32613, (-5755)⟩)⟩ .empty) ⟨(-9), 376151, (some ⟨(-313231), (-49851), 36816, 1⟩)⟩ .empty) ⟨(-8), 393394, (some ⟨(-313434), (-61698), 35828, 0⟩)⟩ (.node .empty ⟨(-7), 409715, (some ⟨(-311658), (-73777), 34822, 1⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨(-5), 443273, (some ⟨(-298829), (-96991), 31030, 0⟩)⟩ .empty) ⟨(-4), 458116, (some ⟨(-289045), (-114961), 30486, 2655⟩)⟩ .empty) ⟨(-3), 476649, (some ⟨(-278566), (-113167), 27912, 0⟩)⟩ (.node .empty ⟨(-2), 494142, (some ⟨(-268750), (-116824), 26653, 0⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨(-6), 426506, (some ⟨(-306652), (-85577), 33096, 1⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨(-6), 426506, (some ⟨(-306652), (-85577), 33096, 1⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrr : Staircase := (.node (.node (.node (.node .empty ⟨0, 526364, (some ⟨(-238483), (-131545), 20727, 0⟩)⟩ .empty) ⟨1, 544985, (some ⟨(-242280), (-141232), 29161, 10794⟩)⟩ .empty) ⟨2, 560250, (some ⟨(-225652), (-145175), 24328, 8606⟩)⟩ (.node .empty ⟨3, 578169, (some ⟨(-226342), (-160213), 29891, 18961⟩)⟩ .empty)) ⟨4, 594096, (some ⟨(-209893), (-162676), 24691, 16269⟩)⟩ (.node (.node .empty ⟨5, 609326, (some ⟨(-187139), (-160405), 17247, 10650⟩)⟩ .empty) ⟨6, 623991, (some ⟨(-164091), (-154579), 10351, 4378⟩)⟩ (.node .empty ⟨7, 638384, (some ⟨(-143888), (-149419), 5396, 0⟩)⟩ .empty)))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨(-1), 509981, (some ⟨(-253362), (-125868), 23382, 0⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨(-1), 509981, (some ⟨(-253362), (-125868), 23382, 0⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨(-11), 341074, (some ⟨(-302741), (-24007), 35252, (-3717)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨(-11), 341074, (some ⟨(-302741), (-24007), 35252, (-3717)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨(-30), 54642, none⟩ g2rr
private theorem g2r_point : checker2 ⟨(-30), 54642, none⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-68), (-92392), none⟩ g2r
private theorem g2_point : checker2 ⟨(-68), (-92392), none⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 7 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-96), (-173126), none⟩ .empty) ⟨(-95), (-172402), none⟩ (.node .empty ⟨(-94), (-171657), none⟩ .empty)) ⟨(-93), (-170889), none⟩ (.node (.node .empty ⟨(-92), (-170098), none⟩ .empty) ⟨(-91), (-169282), none⟩ .empty))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-89), (-167572), none⟩ .empty) ⟨(-88), (-166676), none⟩ (.node .empty ⟨(-87), (-165752), none⟩ .empty)) ⟨(-86), (-164797), none⟩ (.node (.node .empty ⟨(-85), (-163811), none⟩ .empty) ⟨(-84), (-162793), none⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-90), (-168440), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-90), (-168440), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-82), (-160651), none⟩ .empty) ⟨(-81), (-159526), none⟩ (.node .empty ⟨(-80), (-158361), none⟩ .empty)) ⟨(-79), (-157156), none⟩ (.node (.node .empty ⟨(-78), (-155908), none⟩ .empty) ⟨(-77), (-154615), none⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-75), (-151889), none⟩ .empty) ⟨(-74), (-150450), none⟩ .empty) ⟨(-73), (-148957), none⟩ (.node (.node .empty ⟨(-72), (-147408), none⟩ .empty) ⟨(-71), (-145800), none⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-76), (-153276), none⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-76), (-153276), none⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-83), (-161740), none⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-83), (-161740), none⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-69), (-142395), none⟩ .empty) ⟨(-68), (-140592), none⟩ (.node .empty ⟨(-67), (-138717), none⟩ .empty)) ⟨(-66), (-136766), none⟩ (.node (.node .empty ⟨(-65), (-134736), none⟩ .empty) ⟨(-64), (-132621), none⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-62), (-128123), none⟩ .empty) ⟨(-61), (-125730), none⟩ (.node .empty ⟨(-60), (-123232), none⟩ .empty)) ⟨(-59), (-120626), none⟩ (.node (.node .empty ⟨(-58), (-117903), none⟩ .empty) ⟨(-57), (-115059), none⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-63), (-130419), none⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-63), (-130419), none⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-55), (-108975), none⟩ .empty) ⟨(-54), (-105721), none⟩ (.node .empty ⟨(-53), (-102313), none⟩ .empty)) ⟨(-52), (-98742), none⟩ (.node (.node .empty ⟨(-51), (-95000), none⟩ .empty) ⟨(-50), (-91075), none⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-48), (-82631), none⟩ .empty) ⟨(-47), (-78087), none⟩ .empty) ⟨(-46), (-73311), none⟩ (.node (.node .empty ⟨(-45), (-68287), none⟩ .empty) ⟨(-44), (-63001), none⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-49), (-86956), none⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-49), (-86956), none⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-56), (-112086), none⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-56), (-112086), none⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-70), (-144130), none⟩ g3lr
private theorem g3l_point : checker3 ⟨(-70), (-144130), none⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-42), (-51569), none⟩ .empty) ⟨(-41), (-45388), none⟩ (.node .empty ⟨(-40), (-38868), none⟩ .empty)) ⟨(-39), (-31988), none⟩ (.node (.node .empty ⟨(-38), (-24725), none⟩ .empty) ⟨(-37), (-17053), none⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-35), (-377), none⟩ .empty) ⟨(-34), 8686, none⟩ (.node .empty ⟨(-33), 18272, none⟩ .empty)) ⟨(-32), 28416, none⟩ (.node (.node .empty ⟨(-31), 39151, none⟩ .empty) ⟨(-30), 50513, none⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-36), (-8947), none⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-36), (-8947), none⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨(-27), 72349, (some ⟨(-158249), 25781, 8550, (-32420)⟩)⟩ .empty) ⟨(-26), 84006, (some ⟨(-164383), 24994, 8639, (-32331)⟩)⟩ (.node .empty ⟨(-25), 96061, (some ⟨(-172149), 21144, 10058, (-30912)⟩)⟩ .empty)) ⟨(-24), 108346, (some ⟨(-179522), 16936, 11340, (-29630)⟩)⟩ (.node (.node .empty ⟨(-23), 120805, (some ⟨(-184735), 15261, 11185, (-29785)⟩)⟩ .empty) ⟨(-22), 133713, (some ⟨(-189068), 14494, 10561, (-30409)⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨(-20), 159391, (some ⟨(-203768), 3294, 15367, (-25603)⟩)⟩ .empty) ⟨(-19), 172703, (some ⟨(-208430), 332, 16108, (-24862)⟩)⟩ .empty) ⟨(-18), 186537, (some ⟨(-211556), (-1202), 15789, (-25080)⟩)⟩ (.node (.node .empty ⟨(-17), 202196, (some ⟨(-217831), (-6986), 19141, (-21246)⟩)⟩ .empty) ⟨(-16), 218319, (some ⟨(-222024), (-11271), 20333, (-19697)⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨(-21), 146595, (some ⟨(-195117), 11039, 11681, (-29289)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨(-21), 146595, (some ⟨(-195117), 11039, 11681, (-29289)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-29), 62538, none⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-29), 62538, none⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨(-14), 248927, (some ⟨(-227801), (-21076), 20766, (-18447)⟩)⟩ .empty) ⟨(-13), 263951, (some ⟨(-226638), (-21537), 17955, (-21220)⟩)⟩ (.node .empty ⟨(-12), 279256, (some ⟨(-225314), (-22004), 15695, (-23441)⟩)⟩ .empty)) ⟨(-11), 294849, (some ⟨(-223695), (-22417), 13697, (-25404)⟩)⟩ (.node (.node .empty ⟨(-10), 311074, (some ⟨(-221591), (-22671), 11676, (-27404)⟩)⟩ .empty) ⟨(-9), 327183, (some ⟨(-219390), (-22948), 10149, (-28908)⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨(-7), 358188, (some ⟨(-215184), (-23900), 8324, (-30654)⟩)⟩ .empty) ⟨(-6), 375113, (some ⟨(-212468), (-24168), 7188, (-31768)⟩)⟩ .empty) ⟨(-5), 390079, (some ⟨(-210051), (-24724), 6651, (-32258)⟩)⟩ (.node (.node .empty ⟨(-4), 402247, (some ⟨(-210150), (-28571), 8829, (-29760)⟩)⟩ .empty) ⟨(-3), 415629, (some ⟨(-219441), (-54860), 18973, (-17425)⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨(-8), 343216, (some ⟨(-217214), (-23324), 8984, (-30042)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨(-8), 343216, (some ⟨(-217214), (-23324), 8984, (-30042)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrl : Staircase := (.node (.node (.node .empty ⟨(-1), 443713, (some ⟨(-215505), (-82354), 24619, (-7115)⟩)⟩ .empty) ⟨0, 456528, (some ⟨(-208416), (-84026), 23817, (-7268)⟩)⟩ (.node .empty ⟨1, 468023, (some ⟨(-202293), (-93124), 25221, (-3193)⟩)⟩ .empty)) ⟨2, 478974, (some ⟨(-193682), (-99324), 24338, (-1733)⟩)⟩ (.node (.node .empty ⟨3, 490324, (some ⟨(-183141), (-103437), 21896, (-2071)⟩)⟩ .empty) ⟨4, 500091, (some ⟨(-173088), (-105956), 20390, (-1882)⟩)⟩ .empty))
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by decide +kernel
def g3rrrr : Staircase := (.node (.node (.node .empty ⟨6, 519899, (some ⟨(-151668), (-108334), 15932, (-3371)⟩)⟩ .empty) ⟨7, 531127, (some ⟨(-141528), (-108648), 14051, (-4045)⟩)⟩ .empty) ⟨8, 543526, (some ⟨(-131990), (-109653), 12814, (-3789)⟩)⟩ (.node (.node .empty ⟨9, 555724, (some ⟨(-122184), (-110781), 11320, (-3584)⟩)⟩ .empty) ⟨10, 566931, (some ⟨(-110431), (-108222), 7567, (-6884)⟩)⟩ .empty))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨5, 512087, (some ⟨(-159732), (-106771), 15690, (-4943)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨5, 512087, (some ⟨(-159732), (-106771), 15690, (-4943)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨(-2), 430158, (some ⟨(-213107), (-53277), 16520, (-20010)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨(-2), 430158, (some ⟨(-213107), (-53277), 16520, (-20010)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨(-15), 233838, (some ⟨(-224605), (-14443), 20156, (-19610)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨(-15), 233838, (some ⟨(-224605), (-14443), 20156, (-19610)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-43), (-57434), none⟩ g3r
private theorem g3_point : checker3 ⟨(-43), (-57434), none⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 7 c d
def g4lll : Staircase := (.node (.node (.node .empty ⟨(-48), (-118596), none⟩ .empty) ⟨(-47), (-113138), none⟩ (.node .empty ⟨(-46), (-107422), none⟩ .empty)) ⟨(-45), (-101433), none⟩ (.node (.node .empty ⟨(-44), (-95156), none⟩ .empty) ⟨(-43), (-88575), none⟩ .empty))
private theorem g4lll_ok : g4lll.pass checker4 = true := by decide +kernel
def g4llr : Staircase := (.node (.node (.node .empty ⟨(-41), (-74431), none⟩ .empty) ⟨(-40), (-66831), none⟩ (.node .empty ⟨(-39), (-58853), none⟩ .empty)) ⟨(-38), (-50477), none⟩ (.node (.node .empty ⟨(-37), (-41680), none⟩ .empty) ⟨(-36), (-32442), none⟩ .empty))
private theorem g4llr_ok : g4llr.pass checker4 = true := by decide +kernel
def g4ll : Staircase := .node g4lll ⟨(-42), (-81672), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-42), (-81672), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrl : Staircase := (.node (.node (.node .empty ⟨(-34), (-12545), none⟩ .empty) ⟨(-33), (-1839), none⟩ (.node .empty ⟨(-32), 9404, none⟩ .empty)) ⟨(-31), 21209, none⟩ (.node (.node .empty ⟨(-30), 33600, none⟩ .empty) ⟨(-29), 46599, none⟩ .empty))
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := (.node (.node (.node .empty ⟨(-27), 74508, none⟩ .empty) ⟨(-24), 84062, (some ⟨(-155662), 15622, 3611, (-37359)⟩)⟩ (.node .empty ⟨(-23), 96490, (some ⟨(-158991), 14896, 3395, (-37575)⟩)⟩ .empty)) ⟨(-22), 109197, (some ⟨(-162153), 14148, 3219, (-37751)⟩)⟩ (.node (.node .empty ⟨(-21), 122112, (some ⟨(-165856), 12209, 3554, (-37416)⟩)⟩ .empty) ⟨(-20), 135388, (some ⟨(-170088), 9613, 4764, (-36206)⟩)⟩ .empty))
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by decide +kernel
def g4lr : Staircase := .node g4lrl ⟨(-28), 60228, none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-28), 60228, none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-35), (-22738), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-35), (-22738), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rll : Staircase := (.node (.node (.node .empty ⟨(-18), 160663, (some ⟨(-181249), 0, 10366, (-30604)⟩)⟩ .empty) ⟨(-17), 172736, (some ⟨(-185355), (-5699), 12040, (-28455)⟩)⟩ (.node .empty ⟨(-16), 184544, (some ⟨(-190125), (-14205), 14705, (-25081)⟩)⟩ .empty)) ⟨(-15), 195398, (some ⟨(-191153), (-16264), 14677, (-24937)⟩)⟩ (.node (.node .empty ⟨(-14), 205198, (some ⟨(-192700), (-20149), 15372, (-23918)⟩)⟩ .empty) ⟨(-13), 215436, (some ⟨(-192836), (-22726), 15043, (-24033)⟩)⟩ .empty))
private theorem g4rll_ok : g4rll.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := (.node (.node (.node .empty ⟨(-11), 240598, (some ⟨(-191370), (-25120), 14205, (-24671)⟩)⟩ .empty) ⟨(-10), 254486, (some ⟨(-191055), (-26888), 14673, (-24056)⟩)⟩ (.node .empty ⟨(-9), 267775, (some ⟨(-189385), (-27788), 13730, (-24924)⟩)⟩ .empty)) ⟨(-8), 280436, (some ⟨(-188358), (-28810), 13683, (-24886)⟩)⟩ (.node (.node .empty ⟨(-7), 292953, (some ⟨(-187784), (-30385), 14040, (-24397)⟩)⟩ .empty) ⟨(-6), 306180, (some ⟨(-184842), (-30857), 12025, (-26373)⟩)⟩ .empty))
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by decide +kernel
def g4rl : Staircase := .node g4rll ⟨(-12), 226946, (some ⟨(-191937), (-23869), 14212, (-24768)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-12), 226946, (some ⟨(-191937), (-23869), 14212, (-24768)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrl : Staircase := (.node (.node (.node .empty ⟨(-4), 333331, (some ⟨(-181466), (-34170), 11281, (-26841)⟩)⟩ .empty) ⟨(-3), 346582, (some ⟨(-178315), (-35382), 10058, (-27963)⟩)⟩ (.node .empty ⟨(-2), 359743, (some ⟨(-176102), (-37911), 9903, (-27907)⟩)⟩ .empty)) ⟨(-1), 372750, (some ⟨(-172224), (-39376), 8903, (-28785)⟩)⟩ (.node (.node .empty ⟨0, 385531, (some ⟨(-168035), (-40966), 8100, (-29456)⟩)⟩ .empty) ⟨1, 398124, (some ⟨(-163394), (-42779), 7372, (-29872)⟩)⟩ .empty))
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := (.node (.node (.node .empty ⟨3, 422377, (some ⟨(-152887), (-46937), 6138, (-30194)⟩)⟩ .empty) ⟨4, 432367, (some ⟨(-149436), (-57106), 8546, (-26019)⟩)⟩ (.node .empty ⟨5, 442806, (some ⟨(-142117), (-57296), 7303, (-26927)⟩)⟩ .empty)) ⟨6, 451349, (some ⟨(-136789), (-62970), 9157, (-23323)⟩)⟩ (.node (.node .empty ⟨8, 464875, (some ⟨(-126861), (-71651), 13599, (-15593)⟩)⟩ .empty) ⟨10, 481662, (some ⟨(-110311), (-73735), 9650, (-17275)⟩)⟩ .empty))
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by decide +kernel
def g4rr : Staircase := .node g4rrl ⟨2, 410448, (some ⟨(-158346), (-44804), 6719, (-30082)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨2, 410448, (some ⟨(-158346), (-44804), 6719, (-30082)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-5), 319846, (some ⟨(-183419), (-32473), 11795, (-26468)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-5), 319846, (some ⟨(-183419), (-32473), 11795, (-26468)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-19), 148436, (some ⟨(-176762), 3564, 8393, (-32577)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-19), 148436, (some ⟨(-176762), 3564, 8393, (-32577)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box033
