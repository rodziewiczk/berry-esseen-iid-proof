module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box030
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨5000,10000,14000,17000⟩
def d : ℤ := 48
def c : ℤ := 40970
def checker1 := pointPass box start 0 9 c d
def g1lllll : Staircase := (.node (.node (.node .empty ⟨(-768), (-54245), none⟩ .empty) ⟨(-767), (-54237), none⟩ .empty) ⟨(-766), (-54228), none⟩ (.node (.node .empty ⟨(-765), (-54220), none⟩ .empty) ⟨(-764), (-54212), none⟩ .empty))
private theorem g1lllll_ok : g1lllll.pass checker1 = true := by decide +kernel
def g1llllr : Staircase := (.node (.node (.node .empty ⟨(-762), (-54196), none⟩ .empty) ⟨(-761), (-54187), none⟩ .empty) ⟨(-760), (-54179), none⟩ (.node (.node .empty ⟨(-759), (-54171), none⟩ .empty) ⟨(-758), (-54162), none⟩ .empty))
private theorem g1llllr_ok : g1llllr.pass checker1 = true := by decide +kernel
def g1llll : Staircase := .node g1lllll ⟨(-763), (-54204), none⟩ g1llllr
private theorem g1llll_point : checker1 ⟨(-763), (-54204), none⟩ = true := by decide +kernel
private theorem g1llll_ok : g1llll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llll_point,g1lllll_ok⟩,g1llllr_ok⟩
def g1lllrl : Staircase := (.node (.node (.node .empty ⟨(-756), (-54145), none⟩ .empty) ⟨(-755), (-54137), none⟩ .empty) ⟨(-754), (-54128), none⟩ (.node (.node .empty ⟨(-753), (-54120), none⟩ .empty) ⟨(-752), (-54111), none⟩ .empty))
private theorem g1lllrl_ok : g1lllrl.pass checker1 = true := by decide +kernel
def g1lllrr : Staircase := (.node (.node (.node .empty ⟨(-750), (-54094), none⟩ .empty) ⟨(-749), (-54085), none⟩ .empty) ⟨(-748), (-54077), none⟩ (.node .empty ⟨(-747), (-54068), none⟩ .empty))
private theorem g1lllrr_ok : g1lllrr.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := .node g1lllrl ⟨(-751), (-54103), none⟩ g1lllrr
private theorem g1lllr_point : checker1 ⟨(-751), (-54103), none⟩ = true := by decide +kernel
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lllr_point,g1lllrl_ok⟩,g1lllrr_ok⟩
def g1lll : Staircase := .node g1llll ⟨(-757), (-54154), none⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-757), (-54154), none⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llrll : Staircase := (.node (.node (.node .empty ⟨(-745), (-54050), none⟩ .empty) ⟨(-744), (-54041), none⟩ .empty) ⟨(-743), (-54033), none⟩ (.node (.node .empty ⟨(-742), (-54024), none⟩ .empty) ⟨(-741), (-54015), none⟩ .empty))
private theorem g1llrll_ok : g1llrll.pass checker1 = true := by decide +kernel
def g1llrlr : Staircase := (.node (.node (.node .empty ⟨(-739), (-53997), none⟩ .empty) ⟨(-738), (-53988), none⟩ .empty) ⟨(-737), (-53978), none⟩ (.node .empty ⟨(-736), (-53969), none⟩ .empty))
private theorem g1llrlr_ok : g1llrlr.pass checker1 = true := by decide +kernel
def g1llrl : Staircase := .node g1llrll ⟨(-740), (-54006), none⟩ g1llrlr
private theorem g1llrl_point : checker1 ⟨(-740), (-54006), none⟩ = true := by decide +kernel
private theorem g1llrl_ok : g1llrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrl_point,g1llrll_ok⟩,g1llrlr_ok⟩
def g1llrrl : Staircase := (.node (.node (.node .empty ⟨(-734), (-53951), none⟩ .empty) ⟨(-733), (-53942), none⟩ .empty) ⟨(-732), (-53932), none⟩ (.node (.node .empty ⟨(-731), (-53923), none⟩ .empty) ⟨(-730), (-53914), none⟩ .empty))
private theorem g1llrrl_ok : g1llrrl.pass checker1 = true := by decide +kernel
def g1llrrr : Staircase := (.node (.node (.node .empty ⟨(-184), (-53400), (some ⟨5152, (-12521), (-6403), (-29621)⟩)⟩ .empty) ⟨(-171), (-52343), (some ⟨6610, (-15863), (-8173), (-26582)⟩)⟩ .empty) ⟨(-161), (-51238), (some ⟨7917, (-18765), (-10006), (-23626)⟩)⟩ (.node .empty ⟨(-154), (-50266), (some ⟨9176, (-21748), (-11597), (-20869)⟩)⟩ .empty))
private theorem g1llrrr_ok : g1llrrr.pass checker1 = true := by decide +kernel
def g1llrr : Staircase := .node g1llrrl ⟨(-201), (-53905), (some ⟨4557, (-11217), (-5547), (-30982)⟩)⟩ g1llrrr
private theorem g1llrr_point : checker1 ⟨(-201), (-53905), (some ⟨4557, (-11217), (-5547), (-30982)⟩)⟩ = true := by decide +kernel
private theorem g1llrr_ok : g1llrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llrr_point,g1llrrl_ok⟩,g1llrrr_ok⟩
def g1llr : Staircase := .node g1llrl ⟨(-735), (-53960), none⟩ g1llrr
private theorem g1llr_point : checker1 ⟨(-735), (-53960), none⟩ = true := by decide +kernel
private theorem g1llr_ok : g1llr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1llr_point,g1llrl_ok⟩,g1llrr_ok⟩
def g1ll : Staircase := .node g1lll ⟨(-746), (-54059), none⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-746), (-54059), none⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrlll : Staircase := (.node (.node (.node .empty ⟨(-147), (-49066), (some ⟨10512, (-24613), (-13577), (-17789)⟩)⟩ .empty) ⟨(-144), (-48470), (some ⟨11263, (-26371), (-14547), (-16133)⟩)⟩ .empty) ⟨(-141), (-47835), (some ⟨12088, (-28303), (-15613), (-14313)⟩)⟩ (.node (.node .empty ⟨(-138), (-47119), (some ⟨12996, (-30429), (-16786), (-12311)⟩)⟩ .empty) ⟨(-136), (-46603), (some ⟨13362, (-30908), (-17659), (-11276)⟩)⟩ .empty))
private theorem g1lrlll_ok : g1lrlll.pass checker1 = true := by decide +kernel
def g1lrllr : Staircase := (.node (.node (.node .empty ⟨(-130), (-44830), (some ⟨15230, (-34811), (-20588), (-6855)⟩)⟩ .empty) ⟨(-128), (-44154), (some ⟨16052, (-36689), (-21699), (-5014)⟩)⟩ .empty) ⟨(-126), (-43416), (some ⟨16934, (-38707), (-22892), (-3038)⟩)⟩ (.node (.node .empty ⟨(-124), (-42640), (some ⟨18025, (-40718), (-24247), (-1026)⟩)⟩ .empty) ⟨(-122), (-41790), (some ⟨18353, (-40101), (-25692), 0⟩)⟩ .empty))
private theorem g1lrllr_ok : g1lrllr.pass checker1 = true := by decide +kernel
def g1lrll : Staircase := .node g1lrlll ⟨(-133), (-45762), (some ⟨14408, (-33327), (-19041), (-8952)⟩)⟩ g1lrllr
private theorem g1lrll_point : checker1 ⟨(-133), (-45762), (some ⟨14408, (-33327), (-19041), (-8952)⟩)⟩ = true := by decide +kernel
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrll_point,g1lrlll_ok⟩,g1lrllr_ok⟩
def g1lrlrl : Staircase := (.node (.node (.node .empty ⟨(-118), (-39576), (some ⟨18027, (-33784), (-29017), 0⟩)⟩ .empty) ⟨(-116), (-38151), (some ⟨17324, (-30216), (-30657), 0⟩)⟩ .empty) ⟨(-114), (-36479), (some ⟨16209, (-26382), (-32278), 0⟩)⟩ (.node (.node .empty ⟨(-112), (-34548), (some ⟨15402, (-23657), (-33997), 570⟩)⟩ .empty) ⟨(-110), (-32444), (some ⟨15638, (-23829), (-35923), 2536⟩)⟩ .empty))
private theorem g1lrlrl_ok : g1lrlrl.pass checker1 = true := by decide +kernel
def g1lrlrr : Staircase := (.node (.node (.node .empty ⟨(-106), (-27720), (some ⟨16885, (-25328), (-40369), 7392⟩)⟩ .empty) ⟨(-104), (-25062), (some ⟨17203, (-25407), (-42795), 9775⟩)⟩ .empty) ⟨(-102), (-22179), (some ⟨18315, (-27050), (-45562), 13056⟩)⟩ (.node .empty ⟨(-100), (-19049), (some ⟨17656, (-25681), (-48162), 15197⟩)⟩ .empty))
private theorem g1lrlrr_ok : g1lrlrr.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := .node g1lrlrl ⟨(-108), (-30176), (some ⟨16655, (-25181), (-38142), 5133⟩)⟩ g1lrlrr
private theorem g1lrlr_point : checker1 ⟨(-108), (-30176), (some ⟨16655, (-25181), (-38142), 5133⟩)⟩ = true := by decide +kernel
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrlr_point,g1lrlrl_ok⟩,g1lrlrr_ok⟩
def g1lrl : Staircase := .node g1lrll ⟨(-120), (-40782), (some ⟨18358, (-37081), (-27361), 0⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-120), (-40782), (some ⟨18358, (-37081), (-27361), 0⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrrll : Staircase := (.node (.node (.node .empty ⟨(-96), (-11955), (some ⟨18122, (-25774), (-54444), 21427⟩)⟩ .empty) ⟨(-95), (-9986), (some ⟨18799, (-26539), (-56323), 23490⟩)⟩ .empty) ⟨(-94), (-7927), (some ⟨19447, (-27455), (-58267), 25715⟩)⟩ (.node (.node .empty ⟨(-93), (-5778), (some ⟨18973, (-26588), (-59999), 27165⟩)⟩ .empty) ⟨(-92), (-3532), (some ⟨18524, (-25773), (-61811), 28712⟩)⟩ .empty))
private theorem g1lrrll_ok : g1lrrll.pass checker1 = true := by decide +kernel
def g1lrrlr : Staircase := (.node (.node (.node .empty ⟨(-90), 1271, (some ⟨18691, (-25634), (-65976), 32771⟩)⟩ .empty) ⟨(-89), 3835, (some ⟨18176, (-24751), (-68021), 34535⟩)⟩ .empty) ⟨(-88), 6524, (some ⟨18891, (-25543), (-70526), 37230⟩)⟩ (.node .empty ⟨(-87), 9336, (some ⟨18268, (-24527), (-72734), 39119⟩)⟩ .empty))
private theorem g1lrrlr_ok : g1lrrlr.pass checker1 = true := by decide +kernel
def g1lrrl : Staircase := .node g1lrrll ⟨(-91), (-1184), (some ⟨19182, (-26688), (-64005), 31186⟩)⟩ g1lrrlr
private theorem g1lrrl_point : checker1 ⟨(-91), (-1184), (some ⟨19182, (-26688), (-64005), 31186⟩)⟩ = true := by decide +kernel
private theorem g1lrrl_ok : g1lrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrl_point,g1lrrll_ok⟩,g1lrrlr_ok⟩
def g1lrrrl : Staircase := (.node (.node (.node .empty ⟨(-85), 15365, (some ⟨18392, (-24355), (-77897), 44172⟩)⟩ .empty) ⟨(-84), 18594, (some ⟨16391, (-21410), (-79988), 45363⟩)⟩ .empty) ⟨(-83), 21981, (some ⟨17059, (-22131), (-83069), 48617⟩)⟩ (.node (.node .empty ⟨(-82), 25534, (some ⟨16284, (-20982), (-85806), 51004⟩)⟩ .empty) ⟨(-81), 29255, (some ⟨15560, (-19917), (-88696), 53570⟩)⟩ .empty))
private theorem g1lrrrl_ok : g1lrrrl.pass checker1 = true := by decide +kernel
def g1lrrrr : Staircase := (.node (.node (.node .empty ⟨(-79), 37266, (some ⟨13998, (-17453), (-94869), 58940⟩)⟩ .empty) ⟨(-78), 41578, (some ⟨11788, (-14509), (-97659), 60863⟩)⟩ .empty) ⟨(-77), 46102, (some ⟨12288, (-15028), (-101638), 64966⟩)⟩ (.node .empty ⟨(-76), 50855, (some ⟨10063, (-12075), (-104749), 67199⟩)⟩ .empty))
private theorem g1lrrrr_ok : g1lrrrr.pass checker1 = true := by decide +kernel
def g1lrrr : Staircase := .node g1lrrrl ⟨(-80), 33166, (some ⟨14751, (-18633), (-91697), 56151⟩)⟩ g1lrrrr
private theorem g1lrrr_point : checker1 ⟨(-80), 33166, (some ⟨14751, (-18633), (-91697), 56151⟩)⟩ = true := by decide +kernel
private theorem g1lrrr_ok : g1lrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrrr_point,g1lrrrl_ok⟩,g1lrrrr_ok⟩
def g1lrr : Staircase := .node g1lrrl ⟨(-86), 12279, (some ⟨17681, (-23575), (-75055), 41141⟩)⟩ g1lrrr
private theorem g1lrr_point : checker1 ⟨(-86), 12279, (some ⟨17681, (-23575), (-75055), 41141⟩)⟩ = true := by decide +kernel
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrr_point,g1lrrl_ok⟩,g1lrrr_ok⟩
def g1lr : Staircase := .node g1lrl ⟨(-98), (-15654), (some ⟨18903, (-27290), (-51419), 18902⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-98), (-15654), (some ⟨18903, (-27290), (-51419), 18902⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-150), (-49616), (some ⟨9826, (-23008), (-12692), (-19300)⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-150), (-49616), (some ⟨9826, (-23008), (-12692), (-19300)⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rllll : Staircase := (.node (.node (.node .empty ⟨(-74), 61115, (some ⟨8253, (-9721), (-112591), 74348⟩)⟩ .empty) ⟨(-73), 66649, (some ⟨6155, (-7119), (-116332), 77340⟩)⟩ .empty) ⟨(-71), 78621, (some ⟨2574, (-2873), (-124748), 84561⟩)⟩ (.node (.node .empty ⟨(-69), 91943, (some ⟨659, (-707), (-134969), 94186⟩)⟩ .empty) ⟨(-67), 106850, (some ⟨0, 0, (-147082), 106112⟩)⟩ .empty))
private theorem g1rllll_ok : g1rllll.pass checker1 = true := by decide +kernel
def g1rlllr : Staircase := (.node (.node (.node .empty ⟨(-64), 132851, (some ⟨0, 0, (-168750), 127780⟩)⟩ .empty) ⟨(-63), 142648, (some ⟨0, 0, (-176914), 135944⟩)⟩ .empty) ⟨(-62), 153088, (some ⟨0, 0, (-185613), 144643⟩)⟩ (.node (.node .empty ⟨(-61), 164222, (some ⟨0, 0, (-194892), 153922⟩)⟩ .empty) ⟨(-60), 176111, (some ⟨0, 0, (-204800), 163830⟩)⟩ .empty))
private theorem g1rlllr_ok : g1rlllr.pass checker1 = true := by decide +kernel
def g1rlll : Staircase := .node g1rllll ⟨(-65), 123649, (some ⟨0, 0, (-161081), 120111⟩)⟩ g1rlllr
private theorem g1rlll_point : checker1 ⟨(-65), 123649, (some ⟨0, 0, (-161081), 120111⟩)⟩ = true := by decide +kernel
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlll_point,g1rllll_ok⟩,g1rlllr_ok⟩
def g1rllrl : Staircase := (.node (.node (.node .empty ⟨(-58), 202422, (some ⟨0, 0, (-226725), 185755⟩)⟩ .empty) ⟨(-57), 216994, (some ⟨0, 0, (-238869), 197899⟩)⟩ .empty) ⟨(-56), 232626, (some ⟨0, 0, (-251895), 210925⟩)⟩ (.node (.node .empty ⟨(-55), 249415, (some ⟨0, 0, (-265886), 224916⟩)⟩ .empty) ⟨(-54), 267471, (some ⟨0, 0, (-280933), 239963⟩)⟩ .empty))
private theorem g1rllrl_ok : g1rllrl.pass checker1 = true := by decide +kernel
def g1rllrr : Staircase := (.node (.node (.node .empty ⟨(-52), 299641, (some ⟨(-318918), 173955, (-40970), 0⟩)⟩ .empty) ⟨(-51), 309131, (some ⟨(-328929), 175429, (-40970), 0⟩)⟩ .empty) ⟨(-50), 318778, (some ⟨(-338955), 176846, (-40970), 0⟩)⟩ (.node .empty ⟨(-49), 328584, (some ⟨(-348990), 178208, (-40970), 0⟩)⟩ .empty))
private theorem g1rllrr_ok : g1rllrr.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := .node g1rllrl ⟨(-53), 286916, (some ⟨0, 0, (-297137), 256167⟩)⟩ g1rllrr
private theorem g1rllr_point : checker1 ⟨(-53), 286916, (some ⟨0, 0, (-297137), 256167⟩)⟩ = true := by decide +kernel
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rllr_point,g1rllrl_ok⟩,g1rllrr_ok⟩
def g1rll : Staircase := .node g1rlll ⟨(-59), 188821, (some ⟨0, 0, (-215391), 174421⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-59), 188821, (some ⟨0, 0, (-215391), 174421⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlrll : Staircase := (.node (.node (.node .empty ⟨(-47), 348664, (some ⟨(-369070), 180769, (-40970), 0⟩)⟩ .empty) ⟨(-46), 359656, none⟩ .empty) ⟨(-45), 368422, none⟩ (.node (.node .empty ⟨(-44), 377359, none⟩ .empty) ⟨(-43), 386466, none⟩ .empty))
private theorem g1rlrll_ok : g1rlrll.pass checker1 = true := by decide +kernel
def g1rlrlr : Staircase := (.node (.node (.node .empty ⟨(-41), 405177, none⟩ .empty) ⟨(-40), 414774, none⟩ .empty) ⟨(-39), 424525, none⟩ (.node .empty ⟨(-38), 434425, none⟩ .empty))
private theorem g1rlrlr_ok : g1rlrlr.pass checker1 = true := by decide +kernel
def g1rlrl : Staircase := .node g1rlrll ⟨(-42), 395740, none⟩ g1rlrlr
private theorem g1rlrl_point : checker1 ⟨(-42), 395740, none⟩ = true := by decide +kernel
private theorem g1rlrl_ok : g1rlrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrl_point,g1rlrll_ok⟩,g1rlrlr_ok⟩
def g1rlrrl : Staircase := (.node (.node (.node .empty ⟨(-36), 454642, none⟩ .empty) ⟨(-35), 464943, none⟩ .empty) ⟨(-34), 475359, none⟩ (.node (.node .empty ⟨(-33), 485879, none⟩ .empty) ⟨(-32), 496489, none⟩ .empty))
private theorem g1rlrrl_ok : g1rlrrl.pass checker1 = true := by decide +kernel
def g1rlrrr : Staircase := (.node (.node (.node .empty ⟨(-30), 517923, none⟩ .empty) ⟨(-29), 528716, none⟩ .empty) ⟨(-28), 533788, (some ⟨(-442366), (-64687), 35579, 0⟩)⟩ (.node .empty ⟨(-27), 539442, (some ⟨(-431297), (-75376), 34689, 1⟩)⟩ .empty))
private theorem g1rlrrr_ok : g1rlrrr.pass checker1 = true := by decide +kernel
def g1rlrr : Staircase := .node g1rlrrl ⟨(-31), 507175, none⟩ g1rlrrr
private theorem g1rlrr_point : checker1 ⟨(-31), 507175, none⟩ = true := by decide +kernel
private theorem g1rlrr_ok : g1rlrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlrr_point,g1rlrrl_ok⟩,g1rlrrr_ok⟩
def g1rlr : Staircase := .node g1rlrl ⟨(-37), 444467, none⟩ g1rlrr
private theorem g1rlr_point : checker1 ⟨(-37), 444467, none⟩ = true := by decide +kernel
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rlr_point,g1rlrl_ok⟩,g1rlrr_ok⟩
def g1rl : Staircase := .node g1rll ⟨(-48), 338545, (some ⟨(-359030), 179515, (-40970), 0⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-48), 338545, (some ⟨(-359030), 179515, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrlll : Staircase := (.node (.node (.node .empty ⟨(-25), 549336, (some ⟨(-383833), (-162177), 39782, 17845⟩)⟩ .empty) ⟨(-24), 553075, (some ⟨(-379770), (-170162), 39557, 19802⟩)⟩ .empty) ⟨(-23), 556432, (some ⟨(-364428), (-198267), 38868, 28401⟩)⟩ (.node (.node .empty ⟨(-22), 559382, (some ⟨(-348825), (-219189), 36612, 35048⟩)⟩ .empty) ⟨(-21), 562025, (some ⟨(-339581), (-238462), 35184, 42510⟩)⟩ .empty))
private theorem g1rrlll_ok : g1rrlll.pass checker1 = true := by decide +kernel
def g1rrllr : Staircase := (.node (.node (.node .empty ⟨(-18), 568787, (some ⟨(-310314), (-277483), 27415, 58832⟩)⟩ .empty) ⟨(-16), 572709, (some ⟨(-296414), (-297472), 22515, 68610⟩)⟩ .empty) ⟨(-13), 578175, (some ⟨(-276603), (-320981), 14501, 81273⟩)⟩ (.node (.node .empty ⟨(-9), 585235, (some ⟨(-250886), (-341497), 3463, 93628⟩)⟩ .empty) ⟨(-4), 595118, (some ⟨(-242785), (-363938), 0, 104026⟩)⟩ .empty))
private theorem g1rrllr_ok : g1rrllr.pass checker1 = true := by decide +kernel
def g1rrll : Staircase := .node g1rrlll ⟨(-20), 564439, (some ⟨(-329136), (-253373), 32791, 48391⟩)⟩ g1rrllr
private theorem g1rrll_point : checker1 ⟨(-20), 564439, (some ⟨(-329136), (-253373), 32791, 48391⟩)⟩ = true := by decide +kernel
private theorem g1rrll_ok : g1rrll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrll_point,g1rrlll_ok⟩,g1rrllr_ok⟩
def g1rrlrl : Staircase := (.node (.node (.node .empty ⟨5, 623050, (some ⟨(-225525), (-384697), (-2372), 106720⟩)⟩ .empty) ⟨8, 634960, (some ⟨(-202194), (-384270), (-9164), 105927⟩)⟩ .empty) ⟨11, 647263, (some ⟨(-174336), (-378712), (-17052), 103643⟩)⟩ (.node (.node .empty ⟨13, 655576, (some ⟨(-153511), (-368771), (-22334), 99550⟩)⟩ .empty) ⟨15, 663889, (some ⟨(-135201), (-358183), (-26312), 94906⟩)⟩ .empty))
private theorem g1rrlrl_ok : g1rrlrl.pass checker1 = true := by decide +kernel
def g1rrlrr : Staircase := (.node (.node (.node .empty ⟨18, 676180, (some ⟨(-106083), (-335319), (-31902), 85592⟩)⟩ .empty) ⟨19, 680186, (some ⟨(-96637), (-328504), (-33825), 83225⟩)⟩ .empty) ⟨20, 684118, (some ⟨(-87575), (-315920), (-34524), 77675⟩)⟩ (.node .empty ⟨21, 687976, (some ⟨(-77718), (-304886), (-35945), 73555⟩)⟩ .empty))
private theorem g1rrlrr_ok : g1rrlrr.pass checker1 = true := by decide +kernel
def g1rrlr : Staircase := .node g1rrlrl ⟨17, 672125, (some ⟨(-114405), (-343353), (-30781), 89234⟩)⟩ g1rrlrr
private theorem g1rrlr_point : checker1 ⟨17, 672125, (some ⟨(-114405), (-343353), (-30781), 89234⟩)⟩ = true := by decide +kernel
private theorem g1rrlr_ok : g1rrlr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrlr_point,g1rrlrl_ok⟩,g1rrlrr_ok⟩
def g1rrl : Staircase := .node g1rrll ⟨1, 608752, (some ⟨(-237304), (-376806), 0, 106148⟩)⟩ g1rrlr
private theorem g1rrl_point : checker1 ⟨1, 608752, (some ⟨(-237304), (-376806), 0, 106148⟩)⟩ = true := by decide +kernel
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrl_point,g1rrll_ok⟩,g1rrlr_ok⟩
def g1rrrll : Staircase := (.node (.node (.node .empty ⟨23, 695371, (some ⟨(-60202), (-279561), (-37177), 63461⟩)⟩ .empty) ⟨24, 698901, (some ⟨(-51775), (-268430), (-37998), 59491⟩)⟩ .empty) ⟨25, 702283, (some ⟨(-44535), (-253673), (-37541), 53375⟩)⟩ (.node (.node .empty ⟨26, 705516, (some ⟨(-37431), (-236855), (-36678), 46475⟩)⟩ .empty) ⟨27, 708591, (some ⟨(-30012), (-222224), (-36507), 41173⟩)⟩ .empty))
private theorem g1rrrll_ok : g1rrrll.pass checker1 = true := by decide +kernel
def g1rrrlr : Staircase := (.node (.node (.node .empty ⟨29, 714219, (some ⟨(-17774), (-189283), (-34274), 28565⟩)⟩ .empty) ⟨30, 716707, (some ⟨(-12956), (-171330), (-32278), 21482⟩)⟩ .empty) ⟨31, 719018, (some ⟨(-9055), (-157555), (-30683), 16161⟩)⟩ (.node .empty ⟨32, 721283, (some ⟨(-5639), (-159709), (-31975), 17741⟩)⟩ .empty))
private theorem g1rrrlr_ok : g1rrrlr.pass checker1 = true := by decide +kernel
def g1rrrl : Staircase := .node g1rrrll ⟨28, 711489, (some ⟨(-24135), (-205798), (-35208), 34583⟩)⟩ g1rrrlr
private theorem g1rrrl_point : checker1 ⟨28, 711489, (some ⟨(-24135), (-205798), (-35208), 34583⟩)⟩ = true := by decide +kernel
private theorem g1rrrl_ok : g1rrrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrl_point,g1rrrll_ok⟩,g1rrrlr_ok⟩
def g1rrrrl : Staircase := (.node (.node (.node .empty ⟨34, 725935, (some ⟨543, (-163790), (-34073), 20391⟩)⟩ .empty) ⟨35, 728326, (some ⟨3284, (-165710), (-34848), 21428⟩)⟩ .empty) ⟨36, 730614, (some ⟨4476, (-107281), (-23183), 0⟩)⟩ (.node (.node .empty ⟨37, 732144, (some ⟨7230, (-104793), (-23655), 0⟩)⟩ .empty) ⟨38, 733609, (some ⟨9841, (-102291), (-24127), 1⟩)⟩ .empty))
private theorem g1rrrrl_ok : g1rrrrl.pass checker1 = true := by decide +kernel
def g1rrrrr : Staircase := (.node (.node (.node .empty ⟨40, 736357, (some ⟨14630, (-97250), (-25066), 0⟩)⟩ .empty) ⟨41, 737645, (some ⟨16461, (-95735), (-25357), 0⟩)⟩ .empty) ⟨42, 738880, (some ⟨18536, (-93198), (-25823), 0⟩)⟩ (.node .empty ⟨43, 740066, (some ⟨20466, (-90653), (-26287), 0⟩)⟩ .empty))
private theorem g1rrrrr_ok : g1rrrrr.pass checker1 = true := by decide +kernel
def g1rrrr : Staircase := .node g1rrrrl ⟨39, 735012, (some ⟨12308, (-99776), (-24597), 0⟩)⟩ g1rrrrr
private theorem g1rrrr_point : checker1 ⟨39, 735012, (some ⟨12308, (-99776), (-24597), 0⟩)⟩ = true := by decide +kernel
private theorem g1rrrr_ok : g1rrrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrrr_point,g1rrrrl_ok⟩,g1rrrrr_ok⟩
def g1rrr : Staircase := .node g1rrrl ⟨33, 723589, (some ⟨(-2146), (-161905), (-33313), 19372⟩)⟩ g1rrrr
private theorem g1rrr_point : checker1 ⟨33, 723589, (some ⟨(-2146), (-161905), (-33313), 19372⟩)⟩ = true := by decide +kernel
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rrr_point,g1rrrl_ok⟩,g1rrrr_ok⟩
def g1rr : Staircase := .node g1rrl ⟨22, 691722, (some ⟨(-69857), (-293633), (-36330), 68756⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨22, 691722, (some ⟨(-69857), (-293633), (-36330), 68756⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨(-26), 544763, (some ⟨(-411601), (-102900), 35871, 3476⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨(-26), 544763, (some ⟨(-411601), (-102900), 35871, 3476⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-75), 55855, (some ⟨9101, (-10852), (-108544), 70642⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-75), 55855, (some ⟨9101, (-10852), (-108544), 70642⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 9 c d
def g2lllll : Staircase := (.node (.node (.node .empty ⟨(-276), (-107844), (some ⟨4537, (-11169), (-5524), (-31025)⟩)⟩ .empty) ⟨(-234), (-107394), (some ⟨4537, (-11169), (-5524), (-31025)⟩)⟩ (.node .empty ⟨(-211), (-106386), (some ⟨3438, (-8605), (-5677), (-31877)⟩)⟩ .empty)) ⟨(-197), (-105004), (some ⟨2984, (-8821), (-6499), (-30906)⟩)⟩ (.node (.node .empty ⟨(-188), (-103447), (some ⟨2934, (-9676), (-7900), (-29107)⟩)⟩ .empty) ⟨(-183), (-102450), (some ⟨3059, (-10851), (-8836), (-27652)⟩)⟩ .empty))
private theorem g2lllll_ok : g2lllll.pass checker2 = true := by decide +kernel
def g2llllr : Staircase := (.node (.node (.node .empty ⟨(-176), (-100596), (some ⟨3383, (-13217), (-10415), (-25043)⟩)⟩ .empty) ⟨(-173), (-99963), (some ⟨2918, (-11968), (-11266), (-24723)⟩)⟩ (.node .empty ⟨(-170), (-98853), (some ⟨3361, (-14030), (-12208), (-22913)⟩)⟩ .empty)) ⟨(-167), (-97698), (some ⟨3388, (-14772), (-13242), (-21546)⟩)⟩ (.node (.node .empty ⟨(-164), (-96309), (some ⟨3375, (-15466), (-14389), (-20083)⟩)⟩ .empty) ⟨(-162), (-95356), (some ⟨3166, (-15333), (-15205), (-19294)⟩)⟩ .empty))
private theorem g2llllr_ok : g2llllr.pass checker2 = true := by decide +kernel
def g2llll : Staircase := .node g2lllll ⟨(-179), (-101441), (some ⟨3181, (-11942), (-9698), (-26312)⟩)⟩ g2llllr
private theorem g2llll_point : checker2 ⟨(-179), (-101441), (some ⟨3181, (-11942), (-9698), (-26312)⟩)⟩ = true := by decide +kernel
private theorem g2llll_ok : g2llll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llll_point,g2lllll_ok⟩,g2llllr_ok⟩
def g2lllrl : Staircase := (.node (.node (.node .empty ⟨(-158), (-93232), (some ⟨3514, (-17257), (-17142), (-16585)⟩)⟩ .empty) ⟨(-156), (-92125), (some ⟨3058, (-16537), (-18125), (-15858)⟩)⟩ (.node .empty ⟨(-154), (-91021), (some ⟨3145, (-17470), (-19267), (-14309)⟩)⟩ .empty)) ⟨(-152), (-89631), (some ⟨3501, (-19231), (-20552), (-12284)⟩)⟩ (.node (.node .empty ⟨(-150), (-88096), (some ⟨3485, (-19951), (-21879), (-10629)⟩)⟩ .empty) ⟨(-148), (-86436), (some ⟨2509, (-18051), (-23116), (-10101)⟩)⟩ .empty))
private theorem g2lllrl_ok : g2lllrl.pass checker2 = true := by decide +kernel
def g2lllrr : Staircase := (.node (.node (.node .empty ⟨(-144), (-82383), (some ⟨404, (-14655), (-25837), (-8590)⟩)⟩ .empty) ⟨(-142), (-80128), (some ⟨(-1292), (-11707), (-27194), (-8303)⟩)⟩ (.node .empty ⟨(-140), (-77617), (some ⟨(-2912), (-9129), (-28692), (-7755)⟩)⟩ .empty)) ⟨(-138), (-74920), (some ⟨(-5142), (-5620), (-30122), (-7560)⟩)⟩ (.node (.node .empty ⟨(-136), (-71933), (some ⟨(-7324), (-2645), (-31696), (-6990)⟩)⟩ .empty) ⟨(-134), (-68656), (some ⟨(-8854), (-1613), (-33644), (-5273)⟩)⟩ .empty))
private theorem g2lllrr_ok : g2lllrr.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := .node g2lllrl ⟨(-146), (-84520), (some ⟨1586, (-16554), (-24456), (-9295)⟩)⟩ g2lllrr
private theorem g2lllr_point : checker2 ⟨(-146), (-84520), (some ⟨1586, (-16554), (-24456), (-9295)⟩)⟩ = true := by decide +kernel
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lllr_point,g2lllrl_ok⟩,g2lllrr_ok⟩
def g2lll : Staircase := .node g2llll ⟨(-160), (-94289), (some ⟨3361, (-16208), (-16152), (-18026)⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-160), (-94289), (some ⟨3361, (-16208), (-16152), (-18026)⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrll : Staircase := (.node (.node (.node .empty ⟨(-130), (-61268), (some ⟨(-12335), 878, (-38019), (-1514)⟩)⟩ .empty) ⟨(-128), (-57125), (some ⟨(-14767), 3356, (-40294), 0⟩)⟩ (.node .empty ⟨(-126), (-52029), (some ⟨(-17253), 5662, (-42822), 1852⟩)⟩ .empty)) ⟨(-124), (-46093), (some ⟨(-19186), 6414, (-45889), 4919⟩)⟩ (.node (.node .empty ⟨(-122), (-39627), (some ⟨(-21423), 7370, (-49185), 8215⟩)⟩ .empty) ⟨(-121), (-36173), (some ⟨(-22521), 7780, (-51004), 10034⟩)⟩ .empty))
private theorem g2llrll_ok : g2llrll.pass checker2 = true := by decide +kernel
def g2llrlr : Staircase := (.node (.node (.node .empty ⟨(-119), (-28774), (some ⟨(-25438), 9362, (-54558), 13588⟩)⟩ .empty) ⟨(-118), (-24804), (some ⟨(-26679), 9820, (-56666), 15696⟩)⟩ (.node .empty ⟨(-117), (-20646), (some ⟨(-28209), 10599, (-58725), 17755⟩)⟩ .empty)) ⟨(-116), (-16324), (some ⟨(-29454), 10959, (-61128), 20158⟩)⟩ (.node (.node .empty ⟨(-115), (-11837), (some ⟨(-31540), 12372, (-63103), 22133⟩)⟩ .empty) ⟨(-114), (-7172), (some ⟨(-33084), 13009, (-65631), 24661⟩)⟩ .empty))
private theorem g2llrlr_ok : g2llrlr.pass checker2 = true := by decide +kernel
def g2llrl : Staircase := .node g2llrll ⟨(-120), (-32540), (some ⟨(-23730), 8290, (-52874), 11904⟩)⟩ g2llrlr
private theorem g2llrl_point : checker2 ⟨(-120), (-32540), (some ⟨(-23730), 8290, (-52874), 11904⟩)⟩ = true := by decide +kernel
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrl_point,g2llrll_ok⟩,g2llrlr_ok⟩
def g2llrrl : Staircase := (.node (.node (.node .empty ⟨(-112), 2759, (some ⟨(-36732), 14854, (-70834), 29864⟩)⟩ .empty) ⟨(-111), 8062, (some ⟨(-38773), 15980, (-73568), 32598⟩)⟩ (.node .empty ⟨(-110), 13637, (some ⟨(-41075), 17420, (-76302), 35332⟩)⟩ .empty)) ⟨(-109), 19475, (some ⟨(-43430), 18866, (-79219), 38249⟩)⟩ (.node (.node .empty ⟨(-108), 25480, (some ⟨(-45256), 19402, (-82876), 41906⟩)⟩ .empty) ⟨(-107), 31994, (some ⟨(-48334), 21772, (-85652), 44682⟩)⟩ .empty))
private theorem g2llrrl_ok : g2llrrl.pass checker2 = true := by decide +kernel
def g2llrrr : Staircase := (.node (.node (.node .empty ⟨(-105), 43188, (some ⟨(-113007), 56106, (-40970), 0⟩)⟩ .empty) ⟨(-104), 48335, (some ⟨(-118110), 57565, (-40970), 0⟩)⟩ .empty) ⟨(-103), 53540, (some ⟨(-123226), 58968, (-40970), 0⟩)⟩ (.node (.node .empty ⟨(-102), 58799, (some ⟨(-128350), 60315, (-40970), 0⟩)⟩ .empty) ⟨(-101), 64092, (some ⟨(-133477), 62882, (-40970), 0⟩)⟩ .empty))
private theorem g2llrrr_ok : g2llrrr.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := .node g2llrrl ⟨(-106), 37836, (some ⟨(-84010), 41398, (-60774), 19804⟩)⟩ g2llrrr
private theorem g2llrr_point : checker2 ⟨(-106), 37836, (some ⟨(-84010), 41398, (-60774), 19804⟩)⟩ = true := by decide +kernel
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llrr_point,g2llrrl_ok⟩,g2llrrr_ok⟩
def g2llr : Staircase := .node g2llrl ⟨(-113), (-2314), (some ⟨(-34783), 13793, (-68231), 27261⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-113), (-2314), (some ⟨(-34783), 13793, (-68231), 27261⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-132), (-65096), (some ⟨(-10098), (-1353), (-35903), (-2969)⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-132), (-65096), (some ⟨(-10098), (-1353), (-35903), (-2969)⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrlll : Staircase := (.node (.node (.node .empty ⟨(-99), 74902, (some ⟨(-143725), 64039, (-40970), 0⟩)⟩ .empty) ⟨(-98), 80101, (some ⟨(-158525), 71050, (-30102), (-10868)⟩)⟩ (.node .empty ⟨(-97), 85294, (some ⟨(-163981), 73757, (-29536), (-11434)⟩)⟩ .empty)) ⟨(-96), 90505, (some ⟨(-169291), 76007, (-29176), (-11794)⟩)⟩ (.node (.node .empty ⟨(-95), 95944, (some ⟨(-174600), 78005, (-28868), (-12102)⟩)⟩ .empty) ⟨(-94), 101441, (some ⟨(-180645), 81403, (-27959), (-13011)⟩)⟩ .empty))
private theorem g2lrlll_ok : g2lrlll.pass checker2 = true := by decide +kernel
def g2lrllr : Staircase := (.node (.node (.node .empty ⟨(-92), 112241, (some ⟨(-202844), 91474, (-14665), (-26305)⟩)⟩ .empty) ⟨(-91), 116988, (some ⟨(-214026), 96446, (-7473), (-33497)⟩)⟩ (.node .empty ⟨(-90), 121936, (some ⟨(-219278), 98782, (-6848), (-34122)⟩)⟩ .empty)) ⟨(-89), 126959, (some ⟨(-223616), 98886, (-7058), (-33912)⟩)⟩ (.node (.node .empty ⟨(-88), 131976, (some ⟨(-229041), 101213, (-6375), (-34595)⟩)⟩ .empty) ⟨(-87), 137026, (some ⟨(-234397), 103194, (-5789), (-35181)⟩)⟩ .empty))
private theorem g2lrllr_ok : g2lrllr.pass checker2 = true := by decide +kernel
def g2lrll : Staircase := .node g2lrlll ⟨(-93), 106964, (some ⟨(-186130), 83348, (-27620), (-13350)⟩)⟩ g2lrllr
private theorem g2lrll_point : checker2 ⟨(-93), 106964, (some ⟨(-186130), 83348, (-27620), (-13350)⟩)⟩ = true := by decide +kernel
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrll_point,g2lrlll_ok⟩,g2lrllr_ok⟩
def g2lrlrl : Staircase := (.node (.node (.node .empty ⟨(-85), 147883, (some ⟨(-246174), 108660, (-3833), (-37137)⟩)⟩ .empty) ⟨(-84), 153275, (some ⟨(-252094), 111128, (-2873), (-38097)⟩)⟩ (.node .empty ⟨(-83), 158715, (some ⟨(-258328), 113988, (-1675), (-39295)⟩)⟩ .empty)) ⟨(-82), 164321, (some ⟨(-264502), 116508, (-549), (-40421)⟩)⟩ (.node (.node .empty ⟨(-81), 169909, (some ⟨(-270024), 117673, 0, (-40970)⟩)⟩ .empty) ⟨(-80), 175586, (some ⟨(-274927), 117673, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrl_ok : g2lrlrl.pass checker2 = true := by decide +kernel
def g2lrlrr : Staircase := (.node (.node (.node .empty ⟨(-78), 187246, (some ⟨(-284734), 117673, 0, (-40970)⟩)⟩ .empty) ⟨(-77), 193229, (some ⟨(-289637), 117673, 0, (-40970)⟩)⟩ .empty) ⟨(-76), 199314, (some ⟨(-294540), 117673, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-75), 205502, (some ⟨(-299443), 117673, 0, (-40970)⟩)⟩ .empty) ⟨(-74), 211791, (some ⟨(-304346), 117673, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrlrr_ok : g2lrlrr.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := .node g2lrlrl ⟨(-79), 181365, (some ⟨(-279831), 117673, 0, (-40970)⟩)⟩ g2lrlrr
private theorem g2lrlr_point : checker2 ⟨(-79), 181365, (some ⟨(-279831), 117673, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrlr_point,g2lrlrl_ok⟩,g2lrlrr_ok⟩
def g2lrl : Staircase := .node g2lrll ⟨(-86), 142498, (some ⟨(-240564), 106605, (-4554), (-36416)⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-86), 142498, (some ⟨(-240564), 106605, (-4554), (-36416)⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrll : Staircase := (.node (.node (.node .empty ⟨(-72), 224676, (some ⟨(-314152), 117673, 0, (-40970)⟩)⟩ .empty) ⟨(-71), 231272, (some ⟨(-319055), 117673, 0, (-40970)⟩)⟩ (.node .empty ⟨(-70), 237970, (some ⟨(-323958), 117673, 0, (-40970)⟩)⟩ .empty)) ⟨(-69), 244770, (some ⟨(-328861), 117673, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-68), 251673, (some ⟨(-333764), 117673, 0, (-40970)⟩)⟩ .empty) ⟨(-67), 258677, (some ⟨(-338667), 117673, 0, (-40970)⟩)⟩ .empty))
private theorem g2lrrll_ok : g2lrrll.pass checker2 = true := by decide +kernel
def g2lrrlr : Staircase := (.node (.node (.node .empty ⟨(-65), 272992, (some ⟨(-348473), 117673, 0, (-40970)⟩)⟩ .empty) ⟨(-64), 280294, (some ⟨(-352719), 116796, 0, (-40970)⟩)⟩ (.node .empty ⟨(-63), 287582, (some ⟨(-356048), 114905, 0, (-40970)⟩)⟩ .empty)) ⟨(-62), 295027, (some ⟨(-357306), 110915, 0, (-40970)⟩)⟩ (.node (.node .empty ⟨(-61), 302434, (some ⟨(-360457), 109380, 0, (-40970)⟩)⟩ .empty) ⟨(-60), 310196, (some ⟨(-359659), 97943, 1642, (-39328)⟩)⟩ .empty))
private theorem g2lrrlr_ok : g2lrrlr.pass checker2 = true := by decide +kernel
def g2lrrl : Staircase := .node g2lrrll ⟨(-66), 265784, (some ⟨(-343570), 117673, 0, (-40970)⟩)⟩ g2lrrlr
private theorem g2lrrl_point : checker2 ⟨(-66), 265784, (some ⟨(-343570), 117673, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrl_point,g2lrrll_ok⟩,g2lrrlr_ok⟩
def g2lrrrl : Staircase := (.node (.node (.node .empty ⟨(-58), 321254, (some ⟨(-321372), (-44045), 25837, (-11462)⟩)⟩ .empty) ⟨(-57), 325398, (some ⟨(-319894), (-56830), 27715, (-8519)⟩)⟩ (.node .empty ⟨(-56), 329338, (some ⟨(-315333), (-78833), 30911, (-3489)⟩)⟩ .empty)) ⟨(-55), 332666, (some ⟨(-315654), (-85234), 31683, (-1657)⟩)⟩ (.node (.node .empty ⟨(-54), 336159, (some ⟨(-312980), (-90442), 30657, 0⟩)⟩ .empty) ⟨(-53), 339623, (some ⟨(-311124), (-92194), 29841, 0⟩)⟩ .empty))
private theorem g2lrrrl_ok : g2lrrrl.pass checker2 = true := by decide +kernel
def g2lrrrr : Staircase := (.node (.node (.node .empty ⟨(-51), 346571, (some ⟨(-307037), (-95564), 28149, 0⟩)⟩ .empty) ⟨(-50), 350056, (some ⟨(-304803), (-97176), 27271, 0⟩)⟩ .empty) ⟨(-49), 353549, (some ⟨(-302444), (-98735), 26372, 0⟩)⟩ (.node (.node .empty ⟨(-48), 357054, (some ⟨(-300108), (-100220), 25500, 0⟩)⟩ .empty) ⟨(-47), 360587, (some ⟨(-297959), (-101621), 24705, 0⟩)⟩ .empty))
private theorem g2lrrrr_ok : g2lrrrr.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := .node g2lrrrl ⟨(-52), 343094, (some ⟨(-309143), (-93902), 29005, 0⟩)⟩ g2lrrrr
private theorem g2lrrr_point : checker2 ⟨(-52), 343094, (some ⟨(-309143), (-93902), 29005, 0⟩)⟩ = true := by decide +kernel
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrrr_point,g2lrrrl_ok⟩,g2lrrrr_ok⟩
def g2lrr : Staircase := .node g2lrrl ⟨(-59), 317086, (some ⟨(-320829), (-34684), 24240, (-13839)⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-59), 317086, (some ⟨(-320829), (-34684), 24240, (-13839)⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-73), 218183, (some ⟨(-309249), 117673, 0, (-40970)⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-73), 218183, (some ⟨(-309249), 117673, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-100), 69482, (some ⟨(-138604), 62850, (-40970), 0⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-100), 69482, (some ⟨(-138604), 62850, (-40970), 0⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rllll : Staircase := (.node (.node (.node .empty ⟨(-45), 367688, (some ⟨(-293591), (-104267), 23142, 0⟩)⟩ .empty) ⟨(-44), 371257, (some ⟨(-289920), (-107663), 21844, 1152⟩)⟩ (.node .empty ⟨(-43), 374993, (some ⟨(-288855), (-112751), 21284, 3340⟩)⟩ .empty)) ⟨(-42), 378475, (some ⟨(-284442), (-116797), 19674, 4965⟩)⟩ (.node (.node .empty ⟨(-41), 381950, (some ⟨(-284523), (-120238), 19502, 6317⟩)⟩ .empty) ⟨(-40), 385184, (some ⟨(-277707), (-132920), 16128, 13448⟩)⟩ .empty))
private theorem g2rllll_ok : g2rllll.pass checker2 = true := by decide +kernel
def g2rlllr : Staircase := (.node (.node (.node .empty ⟨(-38), 391816, (some ⟨(-264711), (-150278), 9453, 23890⟩)⟩ .empty) ⟨(-37), 395136, (some ⟨(-264195), (-153921), 8766, 25748⟩)⟩ (.node .empty ⟨(-36), 398445, (some ⟨(-257678), (-158921), 5397, 29213⟩)⟩ .empty)) ⟨(-35), 401815, (some ⟨(-253129), (-167135), 2178, 34780⟩)⟩ (.node (.node .empty ⟨(-34), 405161, (some ⟨(-249919), (-167723), 590, 35250⟩)⟩ .empty) ⟨(-33), 408546, (some ⟨(-249713), (-170448), 0, 36654⟩)⟩ .empty))
private theorem g2rlllr_ok : g2rlllr.pass checker2 = true := by decide +kernel
def g2rlll : Staircase := .node g2rllll ⟨(-39), 388556, (some ⟨(-271958), (-137860), 13575, 16174⟩)⟩ g2rlllr
private theorem g2rlll_point : checker2 ⟨(-39), 388556, (some ⟨(-271958), (-137860), 13575, 16174⟩)⟩ = true := by decide +kernel
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlll_point,g2rllll_ok⟩,g2rlllr_ok⟩
def g2rllrl : Staircase := (.node (.node (.node .empty ⟨(-31), 415505, (some ⟨(-249624), (-170887), 0, 35815⟩)⟩ .empty) ⟨(-30), 419123, (some ⟨(-249970), (-172934), 0, 36384⟩)⟩ (.node .empty ⟨(-29), 422799, (some ⟨(-248835), (-171450), 0, 34798⟩)⟩ .empty)) ⟨(-28), 426546, (some ⟨(-249221), (-174421), 0, 35811⟩)⟩ (.node (.node .empty ⟨(-27), 430313, (some ⟨(-247880), (-173287), 0, 34351⟩)⟩ .empty) ⟨(-26), 434148, (some ⟨(-246423), (-172391), 0, 32994⟩)⟩ .empty))
private theorem g2rllrl_ok : g2rllrl.pass checker2 = true := by decide +kernel
def g2rllrr : Staircase := (.node (.node (.node .empty ⟨(-24), 442321, (some ⟨(-243146), (-171310), 0, 30579⟩)⟩ .empty) ⟨(-23), 446361, (some ⟨(-239903), (-167417), 0, 27487⟩)⟩ .empty) ⟨(-22), 450394, (some ⟨(-237813), (-167048), 0, 26330⟩)⟩ (.node (.node .empty ⟨(-21), 454487, (some ⟨(-237333), (-171145), 0, 27559⟩)⟩ .empty) ⟨(-20), 458717, (some ⟨(-234007), (-167076), 0, 24509⟩)⟩ .empty))
private theorem g2rllrr_ok : g2rllrr.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := .node g2rllrl ⟨(-25), 438290, (some ⟨(-246213), (-175364), 0, 33807⟩)⟩ g2rllrr
private theorem g2rllr_point : checker2 ⟨(-25), 438290, (some ⟨(-246213), (-175364), 0, 33807⟩)⟩ = true := by decide +kernel
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rllr_point,g2rllrl_ok⟩,g2rllrr_ok⟩
def g2rll : Staircase := .node g2rlll ⟨(-32), 412010, (some ⟨(-250558), (-172840), 0, 37578⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-32), 412010, (some ⟨(-250558), (-172840), 0, 37578⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrll : Staircase := (.node (.node (.node .empty ⟨(-18), 467116, (some ⟨(-229955), (-167389), 0, 22844⟩)⟩ .empty) ⟨(-17), 471230, (some ⟨(-226541), (-164490), 0, 20473⟩)⟩ (.node .empty ⟨(-16), 475279, (some ⟨(-224149), (-164983), 0, 19789⟩)⟩ .empty)) ⟨(-15), 479259, (some ⟨(-220253), (-161653), 0, 17269⟩)⟩ (.node (.node .empty ⟨(-14), 483235, (some ⟨(-217688), (-162293), 0, 16677⟩)⟩ .empty) ⟨(-13), 487205, (some ⟨(-212884), (-156401), 0, 13104⟩)⟩ .empty))
private theorem g2rlrll_ok : g2rlrll.pass checker2 = true := by decide +kernel
def g2rlrlr : Staircase := (.node (.node (.node .empty ⟨(-11), 495744, (some ⟨(-204576), (-148281), 0, 7954⟩)⟩ .empty) ⟨(-10), 499717, (some ⟨(-200251), (-143611), 0, 5260⟩)⟩ (.node .empty ⟨(-9), 503517, (some ⟨(-196574), (-140823), 0, 3433⟩)⟩ .empty)) ⟨(-8), 507229, (some ⟨(-193096), (-138855), 0, 1985⟩)⟩ (.node (.node .empty ⟨(-7), 510855, (some ⟨(-189643), (-137193), 0, 691⟩)⟩ .empty) ⟨(-6), 514384, (some ⟨(-186556), (-137019), 0, 0⟩)⟩ .empty))
private theorem g2rlrlr_ok : g2rlrlr.pass checker2 = true := by decide +kernel
def g2rlrl : Staircase := .node g2rlrll ⟨(-12), 491591, (some ⟨(-209213), (-153802), 0, 11131⟩)⟩ g2rlrlr
private theorem g2rlrl_point : checker2 ⟨(-12), 491591, (some ⟨(-209213), (-153802), 0, 11131⟩)⟩ = true := by decide +kernel
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrl_point,g2rlrll_ok⟩,g2rlrlr_ok⟩
def g2rlrrl : Staircase := (.node (.node (.node .empty ⟨(-4), 521155, (some ⟨(-181011), (-140311), 0, 0⟩)⟩ .empty) ⟨(-3), 524476, (some ⟨(-178005), (-142009), 0, 0⟩)⟩ (.node .empty ⟨(-2), 527790, (some ⟨(-174900), (-143726), 0, 0⟩)⟩ .empty)) ⟨(-1), 531011, (some ⟨(-171647), (-145475), 0, 0⟩)⟩ (.node (.node .empty ⟨0, 534407, (some ⟨(-167105), (-145317), (-764), 0⟩)⟩ .empty) ⟨1, 537797, (some ⟨(-162391), (-144758), (-1655), 0⟩)⟩ .empty))
private theorem g2rlrrl_ok : g2rlrrl.pass checker2 = true := by decide +kernel
def g2rlrrr : Staircase := (.node (.node (.node .empty ⟨3, 544421, (some ⟨(-153085), (-143415), (-3422), 0⟩)⟩ .empty) ⟨4, 547659, (some ⟨(-148508), (-142633), (-4296), 0⟩)⟩ .empty) ⟨5, 550845, (some ⟨(-143987), (-141781), (-5162), 0⟩)⟩ (.node (.node .empty ⟨6, 553981, (some ⟨(-139529), (-140863), (-6020), 0⟩)⟩ .empty) ⟨7, 557067, (some ⟨(-135139), (-139881), (-6868), 0⟩)⟩ .empty))
private theorem g2rlrrr_ok : g2rlrrr.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := .node g2rlrrl ⟨2, 541134, (some ⟨(-157715), (-144125), (-2541), 0⟩)⟩ g2rlrrr
private theorem g2rlrr_point : checker2 ⟨2, 541134, (some ⟨(-157715), (-144125), (-2541), 0⟩)⟩ = true := by decide +kernel
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlrr_point,g2rlrrl_ok⟩,g2rlrrr_ok⟩
def g2rlr : Staircase := .node g2rlrl ⟨(-5), 517811, (some ⟨(-183861), (-138647), 0, 0⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-5), 517811, (some ⟨(-183861), (-138647), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-19), 462940, (some ⟨(-232058), (-167163), 0, 23650⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-19), 462940, (some ⟨(-232058), (-167163), 0, 23650⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrlll : Staircase := (.node (.node (.node .empty ⟨9, 563087, (some ⟨(-126579), (-137740), (-8535), 0⟩)⟩ .empty) ⟨10, 566014, (some ⟨(-122788), (-134853), (-8849), (-984)⟩)⟩ (.node .empty ⟨11, 568836, (some ⟨(-118990), (-132461), (-9268), (-1686)⟩)⟩ .empty)) ⟨12, 571544, (some ⟨(-115783), (-128202), (-9070), (-3465)⟩)⟩ (.node (.node .empty ⟨13, 574197, (some ⟨(-112114), (-126349), (-9559), (-3878)⟩)⟩ .empty) ⟨14, 576867, (some ⟨(-109105), (-122510), (-9368), (-5449)⟩)⟩ .empty))
private theorem g2rrlll_ok : g2rrlll.pass checker2 = true := by decide +kernel
def g2rrllr : Staircase := (.node (.node (.node .empty ⟨16, 581972, (some ⟨(-103117), (-116614), (-9372), (-7624)⟩)⟩ .empty) ⟨17, 584735, (some ⟨(-100242), (-113873), (-9375), (-8611)⟩)⟩ (.node .empty ⟨18, 587307, (some ⟨(-97673), (-110701), (-9169), (-9876)⟩)⟩ .empty)) ⟨19, 589416, (some ⟨(-95025), (-108191), (-9144), (-10772)⟩)⟩ (.node (.node .empty ⟨20, 591773, (some ⟨(-92464), (-105816), (-9122), (-11606)⟩)⟩ .empty) ⟨21, 594070, (some ⟨(-90000), (-103529), (-9087), (-12410)⟩)⟩ .empty))
private theorem g2rrllr_ok : g2rrllr.pass checker2 = true := by decide +kernel
def g2rrll : Staircase := .node g2rrlll ⟨15, 579400, (some ⟨(-106403), (-118317), (-8988), (-7247)⟩)⟩ g2rrllr
private theorem g2rrll_point : checker2 ⟨15, 579400, (some ⟨(-106403), (-118317), (-8988), (-7247)⟩)⟩ = true := by decide +kernel
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrll_point,g2rrlll_ok⟩,g2rrllr_ok⟩
def g2rrlrl : Staircase := (.node (.node (.node .empty ⟨23, 598478, (some ⟨(-83871), (-102332), (-10250), (-11917)⟩)⟩ .empty) ⟨24, 600723, (some ⟨(-81762), (-100411), (-10065), (-12466)⟩)⟩ (.node .empty ⟨25, 602885, (some ⟨(-79478), (-99003), (-10098), (-12715)⟩)⟩ .empty)) ⟨26, 604990, (some ⟨(-77487), (-97289), (-9942), (-13198)⟩)⟩ (.node (.node .empty ⟨27, 607036, (some ⟨(-75567), (-95640), (-9785), (-13670)⟩)⟩ .empty) ⟨28, 609021, (some ⟨(-73468), (-94417), (-9827), (-13876)⟩)⟩ .empty))
private theorem g2rrlrl_ok : g2rrlrl.pass checker2 = true := by decide +kernel
def g2rrlrr : Staircase := (.node (.node (.node .empty ⟨30, 612861, (some ⟨(-69400), (-92093), (-9917), (-14258)⟩)⟩ .empty) ⟨31, 614717, (some ⟨(-67433), (-90997), (-9967), (-14431)⟩)⟩ .empty) ⟨32, 616526, (some ⟨(-65512), (-89950), (-10021), (-14592)⟩)⟩ (.node (.node .empty ⟨33, 618292, (some ⟨(-63633), (-88951), (-10079), (-14740)⟩)⟩ .empty) ⟨34, 620018, (some ⟨(-61795), (-87997), (-10141), (-14875)⟩)⟩ .empty))
private theorem g2rrlrr_ok : g2rrlrr.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := .node g2rrlrl ⟨29, 610961, (some ⟨(-71415), (-93237), (-9871), (-14071)⟩)⟩ g2rrlrr
private theorem g2rrlr_point : checker2 ⟨29, 610961, (some ⟨(-71415), (-93237), (-9871), (-14071)⟩)⟩ = true := by decide +kernel
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrlr_point,g2rrlrl_ok⟩,g2rrlrr_ok⟩
def g2rrl : Staircase := .node g2rrll ⟨22, 596349, (some ⟨(-87414), (-101794), (-9225), (-12896)⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨22, 596349, (some ⟨(-87414), (-101794), (-9225), (-12896)⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrll : Staircase := (.node (.node (.node .empty ⟨36, 623357, (some ⟨(-58228), (-86225), (-10278), (-15108)⟩)⟩ .empty) ⟨38, 626562, (some ⟨(-54792), (-84627), (-10434), (-15290)⟩)⟩ (.node .empty ⟨40, 629644, (some ⟨(-51196), (-83461), (-10817), (-15176)⟩)⟩ .empty)) ⟨42, 632620, (some ⟨(-47687), (-82438), (-11227), (-15009)⟩)⟩ (.node (.node .empty ⟨44, 635514, (some ⟨(-44524), (-81319), (-11458), (-15031)⟩)⟩ .empty) ⟨46, 638321, (some ⟨(-41127), (-80602), (-11944), (-14735)⟩)⟩ .empty))
private theorem g2rrrll_ok : g2rrrll.pass checker2 = true := by decide +kernel
def g2rrrlr : Staircase := (.node (.node (.node .empty ⟨50, 643264, (some ⟨(-32937), (-81083), (-14108), (-12661)⟩)⟩ .empty) ⟨52, 645575, (some ⟨(-29590), (-80939), (-14643), (-12220)⟩)⟩ (.node .empty ⟨54, 647917, (some ⟨(-25975), (-81043), (-15474), (-11447)⟩)⟩ .empty)) ⟨56, 650530, (some ⟨(-22390), (-81182), (-16331), (-10642)⟩)⟩ (.node (.node .empty ⟨58, 653092, (some ⟨(-19182), (-81158), (-16893), (-10151)⟩)⟩ .empty) ⟨60, 655607, (some ⟨(-16021), (-81177), (-17457), (-9649)⟩)⟩ .empty))
private theorem g2rrrlr_ok : g2rrrlr.pass checker2 = true := by decide +kernel
def g2rrrl : Staircase := .node g2rrrll ⟨48, 640904, (some ⟨(-36350), (-81275), (-13574), (-13092)⟩)⟩ g2rrrlr
private theorem g2rrrl_point : checker2 ⟨48, 640904, (some ⟨(-36350), (-81275), (-13574), (-13092)⟩)⟩ = true := by decide +kernel
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrl_point,g2rrrll_ok⟩,g2rrrlr_ok⟩
def g2rrrrl : Staircase := (.node (.node (.node .empty ⟨64, 660509, (some ⟨(-9430), (-81553), (-18974), (-8207)⟩)⟩ .empty) ⟨66, 662904, (some ⟨(-6373), (-81695), (-19562), (-7659)⟩)⟩ (.node .empty ⟨68, 665264, (some ⟨(-2931), (-82093), (-20565), (-6661)⟩)⟩ .empty)) ⟨70, 667595, (some ⟨81, (-82314), (-21177), (-6075)⟩)⟩ (.node (.node .empty ⟨72, 669899, (some ⟨3071, (-82575), (-21795), (-5476)⟩)⟩ .empty) ⟨74, 672180, (some ⟨6044, (-82876), (-22420), (-4863)⟩)⟩ .empty))
private theorem g2rrrrl_ok : g2rrrrl.pass checker2 = true := by decide +kernel
def g2rrrrr : Staircase := (.node (.node (.node .empty ⟨78, 676685, (some ⟨12423, (-83789), (-24187), (-3076)⟩)⟩ .empty) ⟨80, 678915, (some ⟨15245, (-83734), (-24704), (-2627)⟩)⟩ .empty) ⟨82, 681333, (some ⟨9182, (-54603), (-15967), (-16093)⟩)⟩ (.node (.node .empty ⟨84, 683077, (some ⟨9991, (-51149), (-15218), (-17435)⟩)⟩ .empty) ⟨86, 684566, (some ⟨10735, (-47985), (-14533), (-18663)⟩)⟩ .empty))
private theorem g2rrrrr_ok : g2rrrrr.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := .node g2rrrrl ⟨76, 674442, (some ⟨9468, (-83424), (-23537), (-3726)⟩)⟩ g2rrrrr
private theorem g2rrrr_point : checker2 ⟨76, 674442, (some ⟨9468, (-83424), (-23537), (-3726)⟩)⟩ = true := by decide +kernel
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrrr_point,g2rrrrl_ok⟩,g2rrrrr_ok⟩
def g2rrr : Staircase := .node g2rrrl ⟨62, 658078, (some ⟨(-12904), (-81237), (-18024), (-9137)⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨62, 658078, (some ⟨(-12904), (-81237), (-18024), (-9137)⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨35, 621705, (some ⟨(-59994), (-87089), (-10207), (-14998)⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨35, 621705, (some ⟨(-59994), (-87089), (-10207), (-14998)⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨8, 560102, (some ⟨(-130821), (-138840), (-7707), 0⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨8, 560102, (some ⟨(-130821), (-138840), (-7707), 0⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-46), 364130, (some ⟨(-295786), (-102969), 23919, 0⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-46), 364130, (some ⟨(-295786), (-102969), 23919, 0⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 9 c d
def g3lllll : Staircase := (.node (.node (.node .empty ⟨(-283), (-161349), (some ⟨4518, (-11121), (-5500), (-31068)⟩)⟩ .empty) ⟨(-237), (-159072), (some ⟨3379, (-8586), (-5646), (-31908)⟩)⟩ .empty) ⟨(-217), (-156741), (some ⟨224, (-3109), (-6237), (-33356)⟩)⟩ (.node .empty ⟨(-208), (-154785), (some ⟨(-490), (-3918), (-7758), (-31358)⟩)⟩ .empty))
private theorem g3lllll_ok : g3lllll.pass checker3 = true := by decide +kernel
def g3llllr : Staircase := (.node (.node (.node .empty ⟨(-199), (-151659), (some ⟨(-1797), (-3730), (-9853), (-29163)⟩)⟩ .empty) ⟨(-195), (-149605), (some ⟨(-2748), (-3068), (-10981), (-28187)⟩)⟩ .empty) ⟨(-191), (-147249), (some ⟨(-3627), (-2803), (-12369), (-26802)⟩)⟩ (.node .empty ⟨(-188), (-145360), (some ⟨(-4210), (-3063), (-13636), (-25331)⟩)⟩ .empty))
private theorem g3llllr_ok : g3llllr.pass checker3 = true := by decide +kernel
def g3llll : Staircase := .node g3lllll ⟨(-203), (-153221), (some ⟨(-1183), (-3723), (-8842), (-30270)⟩)⟩ g3llllr
private theorem g3llll_point : checker3 ⟨(-203), (-153221), (some ⟨(-1183), (-3723), (-8842), (-30270)⟩)⟩ = true := by decide +kernel
private theorem g3llll_ok : g3llll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llll_point,g3lllll_ok⟩,g3llllr_ok⟩
def g3lllrl : Staircase := (.node (.node (.node .empty ⟨(-182), (-140983), (some ⟨(-6624), (-990), (-16331), (-23218)⟩)⟩ .empty) ⟨(-179), (-138224), (some ⟨(-8537), 1179, (-17733), (-22497)⟩)⟩ .empty) ⟨(-176), (-135113), (some ⟨(-10023), 2187, (-19604), (-20867)⟩)⟩ (.node .empty ⟨(-173), (-131465), (some ⟨(-12075), 3997, (-21546), (-19424)⟩)⟩ .empty))
private theorem g3lllrl_ok : g3lllrl.pass checker3 = true := by decide +kernel
def g3lllrr : Staircase := (.node (.node (.node .empty ⟨(-167), (-122456), (some ⟨(-15999), 5647, (-26918), (-14052)⟩)⟩ .empty) ⟨(-164), (-116711), (some ⟨(-18661), 6944, (-30102), (-10868)⟩)⟩ .empty) ⟨(-162), (-112375), (some ⟨(-19958), 7253, (-32965), (-8005)⟩)⟩ (.node .empty ⟨(-160), (-107600), (some ⟨(-21955), 8181, (-35750), (-5220)⟩)⟩ .empty))
private theorem g3lllrr_ok : g3lllrr.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := .node g3lllrl ⟨(-170), (-127259), (some ⟨(-13938), 4779, (-24020), (-16950)⟩)⟩ g3lllrr
private theorem g3lllr_point : checker3 ⟨(-170), (-127259), (some ⟨(-13938), 4779, (-24020), (-16950)⟩)⟩ = true := by decide +kernel
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lllr_point,g3lllrl_ok⟩,g3lllrr_ok⟩
def g3lll : Staircase := .node g3llll ⟨(-185), (-143241), (some ⟨(-5616), (-1370), (-14811), (-24718)⟩)⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-185), (-143241), (some ⟨(-5616), (-1370), (-14811), (-24718)⟩)⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrll : Staircase := (.node (.node (.node .empty ⟨(-156), (-96681), (some ⟨(-28022), 11502, (-40970), 0⟩)⟩ .empty) ⟨(-154), (-90602), (some ⟨(-34138), 13913, (-40970), 0⟩)⟩ .empty) ⟨(-153), (-87415), (some ⟨(-37215), 15044, (-40970), 0⟩)⟩ (.node .empty ⟨(-152), (-84374), (some ⟨(-48763), 20618, (-31354), (-9616)⟩)⟩ .empty))
private theorem g3llrll_ok : g3llrll.pass checker3 = true := by decide +kernel
def g3llrlr : Staircase := (.node (.node (.node .empty ⟨(-150), (-78784), (some ⟨(-57817), 24147, (-27125), (-13845)⟩)⟩ .empty) ⟨(-149), (-75927), (some ⟨(-60956), 25434, (-26580), (-14390)⟩)⟩ .empty) ⟨(-148), (-73042), (some ⟨(-64157), 26772, (-25996), (-14974)⟩)⟩ (.node .empty ⟨(-147), (-70112), (some ⟨(-67830), 29020, (-25006), (-15964)⟩)⟩ .empty))
private theorem g3llrlr_ok : g3llrlr.pass checker3 = true := by decide +kernel
def g3llrl : Staircase := .node g3llrll ⟨(-151), (-81588), (some ⟨(-54832), 23070, (-27541), (-13429)⟩)⟩ g3llrlr
private theorem g3llrl_point : checker3 ⟨(-151), (-81588), (some ⟨(-54832), 23070, (-27541), (-13429)⟩)⟩ = true := by decide +kernel
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrl_point,g3llrll_ok⟩,g3llrlr_ok⟩
def g3llrrl : Staircase := (.node (.node (.node .empty ⟨(-145), (-64356), (some ⟨(-77107), 32858, (-20689), (-20281)⟩)⟩ .empty) ⟨(-144), (-61599), (some ⟨(-82006), 34958, (-18133), (-22837)⟩)⟩ .empty) ⟨(-142), (-56135), (some ⟨(-87564), 37371, (-17812), (-23158)⟩)⟩ (.node .empty ⟨(-140), (-50679), (some ⟨(-93613), 40246, (-17157), (-23813)⟩)⟩ .empty))
private theorem g3llrrl_ok : g3llrrl.pass checker3 = true := by decide +kernel
def g3llrrr : Staircase := (.node (.node (.node .empty ⟨(-136), (-39538), (some ⟨(-112691), 47751, (-7197), (-33773)⟩)⟩ .empty) ⟨(-134), (-34011), (some ⟨(-118094), 50001, (-6914), (-34056)⟩)⟩ .empty) ⟨(-132), (-28225), (some ⟨(-123220), 51216, (-6949), (-34021)⟩)⟩ (.node .empty ⟨(-130), (-22156), (some ⟨(-128366), 52223, (-7057), (-33913)⟩)⟩ .empty))
private theorem g3llrrr_ok : g3llrrr.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := .node g3llrrl ⟨(-138), (-45001), (some ⟨(-106529), 45609, (-8576), (-32394)⟩)⟩ g3llrrr
private theorem g3llrr_point : checker3 ⟨(-138), (-45001), (some ⟨(-106529), 45609, (-8576), (-32394)⟩)⟩ = true := by decide +kernel
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llrr_point,g3llrrl_ok⟩,g3llrrr_ok⟩
def g3llr : Staircase := .node g3llrl ⟨(-146), (-67200), (some ⟨(-70900), 29908, (-24587), (-16383)⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-146), (-67200), (some ⟨(-70900), 29908, (-24587), (-16383)⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-158), (-102218), (some ⟨(-24411), 9518, (-38663), (-2307)⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-158), (-102218), (some ⟨(-24411), 9518, (-38663), (-2307)⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrlll : Staircase := (.node (.node (.node .empty ⟨(-125), (-6245), (some ⟨(-142667), 56235, (-6707), (-34263)⟩)⟩ .empty) ⟨(-122), 3960, (some ⟨(-151683), 58539, (-6444), (-34526)⟩)⟩ .empty) ⟨(-119), 14582, (some ⟨(-161585), 61514, (-5729), (-35241)⟩)⟩ (.node .empty ⟨(-116), 25879, (some ⟨(-172609), 65294, (-4330), (-36640)⟩)⟩ .empty))
private theorem g3lrlll_ok : g3lrlll.pass checker3 = true := by decide +kernel
def g3lrllr : Staircase := (.node (.node (.node .empty ⟨(-110), 49766, (some ⟨(-196510), 72956, 0, (-40970)⟩)⟩ .empty) ⟨(-108), 58081, (some ⟨(-202590), 72956, 0, (-40970)⟩)⟩ .empty) ⟨(-106), 66648, (some ⟨(-208669), 72956, 0, (-40970)⟩)⟩ (.node .empty ⟨(-104), 75469, (some ⟨(-214749), 72956, 0, (-40970)⟩)⟩ .empty))
private theorem g3lrllr_ok : g3lrllr.pass checker3 = true := by decide +kernel
def g3lrll : Staircase := .node g3lrlll ⟨(-113), 37655, (some ⟨(-185940), 71154, (-1155), (-39815)⟩)⟩ g3lrllr
private theorem g3lrll_point : checker3 ⟨(-113), 37655, (some ⟨(-185940), 71154, (-1155), (-39815)⟩)⟩ = true := by decide +kernel
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrll_point,g3lrlll_ok⟩,g3lrllr_ok⟩
def g3lrlrl : Staircase := (.node (.node (.node .empty ⟨(-100), 93871, (some ⟨(-226908), 72956, 0, (-40970)⟩)⟩ .empty) ⟨(-98), 103453, (some ⟨(-232988), 72956, 0, (-40970)⟩)⟩ .empty) ⟨(-96), 113288, (some ⟨(-239068), 72956, 0, (-40970)⟩)⟩ (.node .empty ⟨(-95), 118299, (some ⟨(-242107), 72956, 0, (-40970)⟩)⟩ .empty))
private theorem g3lrlrl_ok : g3lrlrl.pass checker3 = true := by decide +kernel
def g3lrlrr : Staircase := (.node (.node (.node .empty ⟨(-93), 128514, (some ⟨(-248187), 72956, 0, (-40970)⟩)⟩ .empty) ⟨(-92), 133716, (some ⟨(-251227), 72956, 0, (-40970)⟩)⟩ .empty) ⟨(-91), 138982, (some ⟨(-254267), 72956, 0, (-40970)⟩)⟩ (.node .empty ⟨(-90), 144239, (some ⟨(-253894), 62502, 1886, (-39084)⟩)⟩ .empty))
private theorem g3lrlrr_ok : g3lrlrr.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := .node g3lrlrl ⟨(-94), 123375, (some ⟨(-245147), 72956, 0, (-40970)⟩)⟩ g3lrlrr
private theorem g3lrlr_point : checker3 ⟨(-94), 123375, (some ⟨(-245147), 72956, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrlr_point,g3lrlrl_ok⟩,g3lrlrr_ok⟩
def g3lrl : Staircase := .node g3lrll ⟨(-102), 84544, (some ⟨(-220829), 72956, 0, (-40970)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-102), 84544, (some ⟨(-220829), 72956, 0, (-40970)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrll : Staircase := (.node (.node (.node .empty ⟨(-88), 152408, (some ⟨(-230117), (-25470), 16833, (-22014)⟩)⟩ .empty) ⟨(-87), 155594, (some ⟨(-231198), (-27394), 17115, (-21572)⟩)⟩ .empty) ⟨(-86), 158632, (some ⟨(-232627), (-30186), 17342, (-20403)⟩)⟩ (.node .empty ⟨(-85), 161699, (some ⟨(-228301), (-44633), 15469, (-13404)⟩)⟩ .empty))
private theorem g3lrrll_ok : g3lrrll.pass checker3 = true := by decide +kernel
def g3lrrlr : Staircase := (.node (.node (.node .empty ⟨(-81), 172967, (some ⟨(-219114), (-70465), 9412, 0⟩)⟩ .empty) ⟨(-79), 178718, (some ⟨(-219294), (-71075), 8586, 0⟩)⟩ .empty) ⟨(-76), 187617, (some ⟨(-218718), (-71951), 7050, 0⟩)⟩ (.node .empty ⟨(-73), 196805, (some ⟨(-218192), (-72766), 5605, 0⟩)⟩ .empty))
private theorem g3lrrlr_ok : g3lrrlr.pass checker3 = true := by decide +kernel
def g3lrrl : Staircase := .node g3lrrll ⟨(-83), 167351, (some ⟨(-220832), (-69309), 11064, (-218)⟩)⟩ g3lrrlr
private theorem g3lrrl_point : checker3 ⟨(-83), 167351, (some ⟨(-220832), (-69309), 11064, (-218)⟩)⟩ = true := by decide +kernel
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrl_point,g3lrrll_ok⟩,g3lrrlr_ok⟩
def g3lrrrl : Staircase := (.node (.node (.node .empty ⟨(-67), 216216, (some ⟨(-216670), (-74425), 2829, 0⟩)⟩ .empty) ⟨(-64), 226546, (some ⟨(-215421), (-75257), 1408, 0⟩)⟩ .empty) ⟨(-61), 237149, (some ⟨(-213830), (-76158), 0, 0⟩)⟩ (.node .empty ⟨(-58), 247997, (some ⟨(-214550), (-78679), 0, 0⟩)⟩ .empty))
private theorem g3lrrrl_ok : g3lrrrl.pass checker3 = true := by decide +kernel
def g3lrrrr : Staircase := (.node (.node (.node .empty ⟨(-52), 270352, (some ⟨(-213676), (-84948), 0, 0⟩)⟩ .empty) ⟨(-49), 281882, (some ⟨(-212203), (-88546), 0, 0⟩)⟩ .empty) ⟨(-46), 293837, (some ⟨(-210507), (-92207), 0, 0⟩)⟩ (.node .empty ⟨(-43), 305976, (some ⟨(-208282), (-96053), 0, 0⟩)⟩ .empty))
private theorem g3lrrrr_ok : g3lrrrr.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := .node g3lrrrl ⟨(-55), 258997, (some ⟨(-214499), (-81626), 0, 0⟩)⟩ g3lrrrr
private theorem g3lrrr_point : checker3 ⟨(-55), 258997, (some ⟨(-214499), (-81626), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrrr_point,g3lrrrl_ok⟩,g3lrrrr_ok⟩
def g3lrr : Staircase := .node g3lrrl ⟨(-70), 206273, (some ⟨(-217793), (-73632), 4317, 0⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-70), 206273, (some ⟨(-217793), (-73632), 4317, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-89), 149019, (some ⟨(-230190), (-19062), 15861, (-23520)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-89), 149019, (some ⟨(-230190), (-19062), 15861, (-23520)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-128), (-15903), (some ⟨(-133900), 53723, (-6978), (-33992)⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-128), (-15903), (some ⟨(-133900), 53723, (-6978), (-33992)⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rllll : Staircase := (.node (.node (.node .empty ⟨(-38), 326311, (some ⟨(-203204), (-102623), (-105), 0⟩)⟩ .empty) ⟨(-36), 334374, (some ⟨(-199346), (-104077), (-903), 0⟩)⟩ .empty) ⟨(-34), 342318, (some ⟨(-194755), (-104876), (-2018), 0⟩)⟩ (.node .empty ⟨(-32), 350226, (some ⟨(-189720), (-105177), (-3318), 0⟩)⟩ .empty))
private theorem g3rllll_ok : g3rllll.pass checker3 = true := by decide +kernel
def g3rlllr : Staircase := (.node (.node (.node .empty ⟨(-28), 365715, (some ⟨(-180286), (-106432), (-5349), 0⟩)⟩ .empty) ⟨(-26), 373158, (some ⟨(-174875), (-104366), (-6527), (-806)⟩)⟩ .empty) ⟨(-24), 380493, (some ⟨(-171281), (-88221), (-4508), (-9367)⟩)⟩ (.node .empty ⟨(-22), 387786, (some ⟨(-169774), (-68527), (-569), (-20192)⟩)⟩ .empty))
private theorem g3rlllr_ok : g3rlllr.pass checker3 = true := by decide +kernel
def g3rlll : Staircase := .node g3rllll ⟨(-30), 358034, (some ⟨(-185069), (-105904), (-4320), 0⟩)⟩ g3rlllr
private theorem g3rlll_point : checker3 ⟨(-30), 358034, (some ⟨(-185069), (-105904), (-4320), 0⟩)⟩ = true := by decide +kernel
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlll_point,g3rllll_ok⟩,g3rlllr_ok⟩
def g3rllrl : Staircase := (.node (.node (.node .empty ⟨(-19), 397724, (some ⟨(-164940), (-60269), 0, (-24033)⟩)⟩ .empty) ⟨(-18), 401113, (some ⟨(-163404), (-60758), 0, (-24128)⟩)⟩ .empty) ⟨(-17), 404438, (some ⟨(-161816), (-59355), 0, (-24760)⟩)⟩ (.node .empty ⟨(-16), 407724, (some ⟨(-160271), (-58091), 0, (-25335)⟩)⟩ .empty))
private theorem g3rllrl_ok : g3rllrl.pass checker3 = true := by decide +kernel
def g3rllrr : Staircase := (.node (.node (.node .empty ⟨(-14), 414339, (some ⟨(-157208), (-57122), 0, (-26017)⟩)⟩ .empty) ⟨(-13), 417462, (some ⟨(-155732), (-56125), 0, (-26481)⟩)⟩ .empty) ⟨(-12), 420715, (some ⟨(-154196), (-56015), 0, (-26703)⟩)⟩ (.node .empty ⟨(-11), 423753, (some ⟨(-152751), (-55146), 0, (-27113)⟩)⟩ .empty))
private theorem g3rllrr_ok : g3rllrr.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := .node g3rllrl ⟨(-15), 411177, (some ⟨(-158713), (-58222), 0, (-25512)⟩)⟩ g3rllrr
private theorem g3rllr_point : checker3 ⟨(-15), 411177, (some ⟨(-158713), (-58222), 0, (-25512)⟩)⟩ = true := by decide +kernel
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rllr_point,g3rllrl_ok⟩,g3rllrr_ok⟩
def g3rll : Staircase := .node g3rlll ⟨(-20), 394436, (some ⟨(-166580), (-61885), 0, (-23310)⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-20), 394436, (some ⟨(-166580), (-61885), 0, (-23310)⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrll : Staircase := (.node (.node (.node .empty ⟨(-9), 429911, (some ⟨(-149738), (-54648), 0, (-27596)⟩)⟩ .empty) ⟨(-8), 433003, (some ⟨(-148129), (-54967), 0, (-27690)⟩)⟩ .empty) ⟨(-7), 435877, (some ⟨(-146706), (-54291), 0, (-28023)⟩)⟩ (.node .empty ⟨(-6), 438827, (some ⟨(-145115), (-54444), 0, (-28151)⟩)⟩ .empty))
private theorem g3rlrll_ok : g3rlrll.pass checker3 = true := by decide +kernel
def g3rlrlr : Staircase := (.node (.node (.node .empty ⟨(-4), 444458, (some ⟨(-142125), (-53915), 0, (-28593)⟩)⟩ .empty) ⟨(-3), 447183, (some ⟨(-140714), (-53394), 0, (-28865)⟩)⟩ .empty) ⟨(-2), 449924, (some ⟨(-139120), (-53511), 0, (-28988)⟩)⟩ (.node .empty ⟨(-1), 452599, (some ⟨(-137586), (-53427), 0, (-29153)⟩)⟩ .empty))
private theorem g3rlrlr_ok : g3rlrlr.pass checker3 = true := by decide +kernel
def g3rlrl : Staircase := .node g3rlrll ⟨(-5), 441624, (some ⟨(-143700), (-53850), 0, (-28452)⟩)⟩ g3rlrlr
private theorem g3rlrl_point : checker3 ⟨(-5), 441624, (some ⟨(-143700), (-53850), 0, (-28452)⟩)⟩ = true := by decide +kernel
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrl_point,g3rlrll_ok⟩,g3rlrlr_ok⟩
def g3rlrrl : Staircase := (.node (.node (.node .empty ⟨1, 457881, (some ⟨(-134978), (-52568), 0, (-29396)⟩)⟩ .empty) ⟨2, 460479, (some ⟨(-133741), (-52145), 0, (-29492)⟩)⟩ .empty) ⟨3, 463045, (some ⟨(-132533), (-51734), 0, (-29586)⟩)⟩ (.node .empty ⟨4, 465584, (some ⟨(-131349), (-51332), 0, (-29678)⟩)⟩ .empty))
private theorem g3rlrrl_ok : g3rlrrl.pass checker3 = true := by decide +kernel
def g3rlrrr : Staircase := (.node (.node (.node .empty ⟨6, 470580, (some ⟨(-129048), (-50579), 0, (-29851)⟩)⟩ .empty) ⟨7, 473034, (some ⟨(-127921), (-50248), 0, (-29930)⟩)⟩ .empty) ⟨8, 475568, (some ⟨(-126277), (-50632), (-253), (-29647)⟩)⟩ (.node .empty ⟨9, 478047, (some ⟨(-124762), (-50847), (-454), (-29442)⟩)⟩ .empty))
private theorem g3rlrrr_ok : g3rlrrr.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := .node g3rlrrl ⟨5, 468098, (some ⟨(-130189), (-50940), 0, (-29767)⟩)⟩ g3rlrrr
private theorem g3rlrr_point : checker3 ⟨5, 468098, (some ⟨(-130189), (-50940), 0, (-29767)⟩)⟩ = true := by decide +kernel
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlrr_point,g3rlrrl_ok⟩,g3rlrrr_ok⟩
def g3rlr : Staircase := .node g3rlrl ⟨0, 455249, (some ⟨(-136244), (-53007), 0, (-29297)⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨0, 455249, (some ⟨(-136244), (-53007), 0, (-29297)⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-10), 426957, (some ⟨(-151169), (-55414), 0, (-27227)⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-10), 426957, (some ⟨(-151169), (-55414), 0, (-27227)⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrlll : Staircase := (.node (.node (.node .empty ⟨11, 482928, (some ⟨(-121751), (-51250), (-871), (-29020)⟩)⟩ .empty) ⟨12, 485304, (some ⟨(-120395), (-51281), (-1018), (-28896)⟩)⟩ .empty) ⟨13, 487654, (some ⟨(-119044), (-51321), (-1170), (-28766)⟩)⟩ (.node .empty ⟨14, 490000, (some ⟨(-117593), (-51484), (-1385), (-28554)⟩)⟩ .empty))
private theorem g3rrlll_ok : g3rrlll.pass checker3 = true := by decide +kernel
def g3rrllr : Staircase := (.node (.node (.node .empty ⟨16, 494610, (some ⟨(-114730), (-51799), (-1826), (-28120)⟩)⟩ .empty) ⟨17, 496770, (some ⟨(-114618), (-53924), (-1551), (-26559)⟩)⟩ .empty) ⟨18, 499051, (some ⟨(-112836), (-54064), (-1998), (-26329)⟩)⟩ (.node .empty ⟨19, 501359, (some ⟨(-110628), (-53254), (-2578), (-26723)⟩)⟩ .empty))
private theorem g3rrllr_ok : g3rrllr.pass checker3 = true := by decide +kernel
def g3rrll : Staircase := .node g3rrlll ⟨15, 492331, (some ⟨(-116099), (-51700), (-1635), (-28299)⟩)⟩ g3rrllr
private theorem g3rrll_point : checker3 ⟨15, 492331, (some ⟨(-116099), (-51700), (-1635), (-28299)⟩)⟩ = true := by decide +kernel
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrll_point,g3rrlll_ok⟩,g3rrllr_ok⟩
def g3rrlrl : Staircase := (.node (.node (.node .empty ⟨21, 505755, (some ⟨(-107226), (-53117), (-3343), (-26540)⟩)⟩ .empty) ⟨22, 507710, (some ⟨(-106221), (-54280), (-3478), (-25718)⟩)⟩ .empty) ⟨23, 509923, (some ⟨(-104302), (-53789), (-3949), (-25853)⟩)⟩ (.node .empty ⟨24, 511927, (some ⟨(-102887), (-54010), (-4200), (-25624)⟩)⟩ .empty))
private theorem g3rrlrl_ok : g3rrlrl.pass checker3 = true := by decide +kernel
def g3rrlrr : Staircase := (.node (.node (.node .empty ⟨26, 516367, (some ⟨(-99860), (-54749), (-4899), (-24865)⟩)⟩ .empty) ⟨27, 518674, (some ⟨(-98451), (-55054), (-5170), (-24573)⟩)⟩ .empty) ⟨28, 520955, (some ⟨(-97019), (-55380), (-5465), (-24253)⟩)⟩ (.node .empty ⟨29, 523216, (some ⟨(-95576), (-55724), (-5774), (-23917)⟩)⟩ .empty))
private theorem g3rrlrr_ok : g3rrlrr.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := .node g3rrlrl ⟨25, 514069, (some ⟨(-101292), (-54434), (-4614), (-25173)⟩)⟩ g3rrlrr
private theorem g3rrlr_point : checker3 ⟨25, 514069, (some ⟨(-101292), (-54434), (-4614), (-25173)⟩)⟩ = true := by decide +kernel
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrlr_point,g3rrlrl_ok⟩,g3rrlrr_ok⟩
def g3rrl : Staircase := .node g3rrll ⟨20, 503626, (some ⟨(-108684), (-52836), (-3058), (-26841)⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨20, 503626, (some ⟨(-108684), (-52836), (-3058), (-26841)⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrrll : Staircase := (.node (.node (.node .empty ⟨31, 527851, (some ⟨(-95550), (-54745), (-3768), (-26087)⟩)⟩ .empty) ⟨32, 530239, (some ⟨(-95553), (-54311), (-2619), (-27308)⟩)⟩ .empty) ⟨33, 532394, (some ⟨(-94140), (-54717), (-2713), (-27176)⟩)⟩ (.node .empty ⟨34, 534437, (some ⟨(-92341), (-55340), (-3159), (-26663)⟩)⟩ .empty))
private theorem g3rrrll_ok : g3rrrll.pass checker3 = true := by decide +kernel
def g3rrrlr : Staircase := (.node (.node (.node .empty ⟨38, 542510, (some ⟨(-86182), (-57303), (-3871), (-25753)⟩)⟩ .empty) ⟨40, 546306, (some ⟨(-82909), (-58412), (-4359), (-25148)⟩)⟩ .empty) ⟨42, 549190, (some ⟨(-81966), (-58407), (-2308), (-27219)⟩)⟩ (.node .empty ⟨44, 552654, (some ⟨(-79636), (-58630), (-1293), (-28246)⟩)⟩ .empty))
private theorem g3rrrlr_ok : g3rrrlr.pass checker3 = true := by decide +kernel
def g3rrrl : Staircase := .node g3rrrll ⟨36, 538558, (some ⟨(-89322), (-56279), (-3477), (-26252)⟩)⟩ g3rrrlr
private theorem g3rrrl_point : checker3 ⟨36, 538558, (some ⟨(-89322), (-56279), (-3477), (-26252)⟩)⟩ = true := by decide +kernel
private theorem g3rrrl_ok : g3rrrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrrl_point,g3rrrll_ok⟩,g3rrrlr_ok⟩
def g3rrrr : Staircase := (.node (.node (.node (.node .empty ⟨49, 560874, (some ⟨(-69553), (-61392), (-3032), (-26256)⟩)⟩ .empty) ⟨52, 565410, (some ⟨(-63985), (-60795), (-3723), (-25781)⟩)⟩ .empty) ⟨56, 571242, (some ⟨(-57042), (-59189), (-4499), (-25417)⟩)⟩ (.node .empty ⟨61, 577763, (some ⟨(-49768), (-55115), (-4724), (-26023)⟩)⟩ .empty)) ⟨68, 586154, (some ⟨(-40886), (-49969), (-4979), (-26811)⟩)⟩ (.node (.node .empty ⟨77, 595135, (some ⟨(-31060), (-44647), (-5431), (-27450)⟩)⟩ .empty) ⟨90, 606848, (some ⟨(-19302), (-39328), (-6276), (-27737)⟩)⟩ (.node .empty ⟨106, 617522, (some ⟨(-6447), (-37516), (-8347), (-26236)⟩)⟩ .empty)))
private theorem g3rrrr_ok : g3rrrr.pass checker3 = true := by decide +kernel
def g3rrr : Staircase := .node g3rrrl ⟨46, 556019, (some ⟨(-75693), (-59685), (-1903), (-27542)⟩)⟩ g3rrrr
private theorem g3rrr_point : checker3 ⟨46, 556019, (some ⟨(-75693), (-59685), (-1903), (-27542)⟩)⟩ = true := by decide +kernel
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrr_point,g3rrrl_ok⟩,g3rrrr_ok⟩
def g3rr : Staircase := .node g3rrl ⟨30, 525440, (some ⟨(-93919), (-56203), (-6276), (-23370)⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨30, 525440, (some ⟨(-93919), (-56203), (-6276), (-23370)⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨10, 480502, (some ⟨(-123237), (-51074), (-668), (-29222)⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨10, 480502, (some ⟨(-123237), (-51074), (-668), (-29222)⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-40), 318133, (some ⟨(-205538), (-100044), 0, 0⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-40), 318133, (some ⟨(-205538), (-100044), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 9 c d
def g4llll : Staircase := (.node (.node (.node .empty ⟨(-192), (-69432), none⟩ .empty) ⟨(-191), (-68090), none⟩ (.node .empty ⟨(-190), (-66734), none⟩ .empty)) ⟨(-189), (-65362), none⟩ (.node (.node .empty ⟨(-188), (-63974), none⟩ .empty) ⟨(-187), (-62569), none⟩ .empty))
private theorem g4llll_ok : g4llll.pass checker4 = true := by decide +kernel
def g4lllr : Staircase := (.node (.node (.node .empty ⟨(-185), (-59712), none⟩ .empty) ⟨(-184), (-58258), none⟩ .empty) ⟨(-183), (-56787), none⟩ (.node (.node .empty ⟨(-182), (-55298), none⟩ .empty) ⟨(-181), (-53792), none⟩ .empty))
private theorem g4lllr_ok : g4lllr.pass checker4 = true := by decide +kernel
def g4lll : Staircase := .node g4llll ⟨(-186), (-61149), none⟩ g4lllr
private theorem g4lll_point : checker4 ⟨(-186), (-61149), none⟩ = true := by decide +kernel
private theorem g4lll_ok : g4lll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lll_point,g4llll_ok⟩,g4lllr_ok⟩
def g4llrl : Staircase := (.node (.node (.node .empty ⟨(-179), (-50727), none⟩ .empty) ⟨(-178), (-49167), none⟩ .empty) ⟨(-177), (-47589), none⟩ (.node (.node .empty ⟨(-176), (-45992), none⟩ .empty) ⟨(-175), (-44376), none⟩ .empty))
private theorem g4llrl_ok : g4llrl.pass checker4 = true := by decide +kernel
def g4llrr : Staircase := (.node (.node (.node .empty ⟨(-173), (-41086), none⟩ .empty) ⟨(-172), (-39411), none⟩ .empty) ⟨(-171), (-37716), none⟩ (.node (.node .empty ⟨(-170), (-36001), none⟩ .empty) ⟨(-169), (-34265), none⟩ .empty))
private theorem g4llrr_ok : g4llrr.pass checker4 = true := by decide +kernel
def g4llr : Staircase := .node g4llrl ⟨(-174), (-42741), none⟩ g4llrr
private theorem g4llr_point : checker4 ⟨(-174), (-42741), none⟩ = true := by decide +kernel
private theorem g4llr_ok : g4llr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4llr_point,g4llrl_ok⟩,g4llrr_ok⟩
def g4ll : Staircase := .node g4lll ⟨(-180), (-52269), none⟩ g4llr
private theorem g4ll_point : checker4 ⟨(-180), (-52269), none⟩ = true := by decide +kernel
private theorem g4ll_ok : g4ll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4ll_point,g4lll_ok⟩,g4llr_ok⟩
def g4lrll : Staircase := (.node (.node (.node .empty ⟨(-167), (-30731), none⟩ .empty) ⟨(-166), (-28931), none⟩ (.node .empty ⟨(-165), (-27110), none⟩ .empty)) ⟨(-164), (-25267), none⟩ (.node (.node .empty ⟨(-163), (-23401), none⟩ .empty) ⟨(-162), (-21513), none⟩ .empty))
private theorem g4lrll_ok : g4lrll.pass checker4 = true := by decide +kernel
def g4lrlr : Staircase := (.node (.node (.node .empty ⟨(-160), (-17667), none⟩ .empty) ⟨(-159), (-15709), none⟩ .empty) ⟨(-158), (-13726), none⟩ (.node (.node .empty ⟨(-157), (-11720), none⟩ .empty) ⟨(-156), (-9689), none⟩ .empty))
private theorem g4lrlr_ok : g4lrlr.pass checker4 = true := by decide +kernel
def g4lrl : Staircase := .node g4lrll ⟨(-161), (-19601), none⟩ g4lrlr
private theorem g4lrl_point : checker4 ⟨(-161), (-19601), none⟩ = true := by decide +kernel
private theorem g4lrl_ok : g4lrl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lrl_point,g4lrll_ok⟩,g4lrlr_ok⟩
def g4lrrl : Staircase := (.node (.node (.node .empty ⟨(-154), (-5552), none⟩ .empty) ⟨(-153), (-3445), none⟩ .empty) ⟨(-152), (-1313), none⟩ (.node (.node .empty ⟨(-151), 846, none⟩ .empty) ⟨(-150), 3032, none⟩ .empty))
private theorem g4lrrl_ok : g4lrrl.pass checker4 = true := by decide +kernel
def g4lrrr : Staircase := (.node (.node (.node .empty ⟨(-148), 7484, none⟩ .empty) ⟨(-121), 7802, (some ⟨(-177889), 45642, 278, (-40692)⟩)⟩ .empty) ⟨(-106), 51140, (some ⟨(-164261), (-45314), 0, (-6902)⟩)⟩ (.node (.node .empty ⟨(-94), 86773, (some ⟨(-174048), (-39651), 0, (-11989)⟩)⟩ .empty) ⟨(-86), 112289, (some ⟨(-174732), (-35345), (-1727), (-15819)⟩)⟩ .empty))
private theorem g4lrrr_ok : g4lrrr.pass checker4 = true := by decide +kernel
def g4lrr : Staircase := .node g4lrrl ⟨(-149), 5244, none⟩ g4lrrr
private theorem g4lrr_point : checker4 ⟨(-149), 5244, none⟩ = true := by decide +kernel
private theorem g4lrr_ok : g4lrr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lrr_point,g4lrrl_ok⟩,g4lrrr_ok⟩
def g4lr : Staircase := .node g4lrl ⟨(-155), (-7633), none⟩ g4lrr
private theorem g4lr_point : checker4 ⟨(-155), (-7633), none⟩ = true := by decide +kernel
private theorem g4lr_ok : g4lr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4lr_point,g4lrl_ok⟩,g4lrr_ok⟩
def g4l : Staircase := .node g4ll ⟨(-168), (-32508), none⟩ g4lr
private theorem g4l_point : checker4 ⟨(-168), (-32508), none⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rlll : Staircase := (.node (.node (.node .empty ⟨(-74), 151942, (some ⟨(-177992), (-31304), (-488), (-22232)⟩)⟩ .empty) ⟨(-70), 166183, (some ⟨(-178069), (-31399), 0, (-23724)⟩)⟩ (.node .empty ⟨(-66), 180057, (some ⟨(-177016), (-32389), 0, (-24429)⟩)⟩ .empty)) ⟨(-63), 190323, (some ⟨(-175904), (-33312), 0, (-24874)⟩)⟩ (.node (.node .empty ⟨(-60), 200598, (some ⟨(-174531), (-34358), 0, (-25260)⟩)⟩ .empty) ⟨(-58), 207556, (some ⟨(-173472), (-35110), 0, (-25492)⟩)⟩ .empty))
private theorem g4rlll_ok : g4rlll.pass checker4 = true := by decide +kernel
def g4rllr : Staircase := (.node (.node (.node .empty ⟨(-54), 221325, (some ⟨(-171019), (-36719), 0, (-25905)⟩)⟩ .empty) ⟨(-52), 228133, (some ⟨(-169629), (-37566), 0, (-26091)⟩)⟩ .empty) ⟨(-50), 234178, (some ⟨(-168109), (-37585), 0, (-26552)⟩)⟩ (.node (.node .empty ⟨(-48), 240260, (some ⟨(-166547), (-36149), 0, (-27461)⟩)⟩ .empty) ⟨(-47), 243568, (some ⟨(-165726), (-37890), 0, (-27115)⟩)⟩ .empty))
private theorem g4rllr_ok : g4rllr.pass checker4 = true := by decide +kernel
def g4rll : Staircase := .node g4rlll ⟨(-56), 214471, (some ⟨(-172306), (-35897), 0, (-25706)⟩)⟩ g4rllr
private theorem g4rll_point : checker4 ⟨(-56), 214471, (some ⟨(-172306), (-35897), 0, (-25706)⟩)⟩ = true := by decide +kernel
private theorem g4rll_ok : g4rll.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rll_point,g4rlll_ok⟩,g4rllr_ok⟩
def g4rlrl : Staircase := (.node (.node (.node .empty ⟨(-45), 250080, (some ⟨(-164142), (-36326), 0, (-28015)⟩)⟩ .empty) ⟨(-44), 253231, (some ⟨(-163394), (-35382), 0, (-28493)⟩)⟩ .empty) ⟨(-43), 256530, (some ⟨(-162589), (-35308), 0, (-28699)⟩)⟩ (.node (.node .empty ⟨(-42), 259959, (some ⟨(-161865), (-34499), 0, (-29113)⟩)⟩ .empty) ⟨(-41), 263159, (some ⟨(-160997), (-34907), 0, (-29170)⟩)⟩ .empty))
private theorem g4rlrl_ok : g4rlrl.pass checker4 = true := by decide +kernel
def g4rlrr : Staircase := (.node (.node (.node .empty ⟨(-39), 269563, (some ⟨(-159495), (-33987), 0, (-29758)⟩)⟩ .empty) ⟨(-38), 272699, (some ⟨(-158797), (-33366), 0, (-30084)⟩)⟩ .empty) ⟨(-37), 275735, (some ⟨(-158107), (-32805), 0, (-30384)⟩)⟩ (.node (.node .empty ⟨(-36), 278753, (some ⟨(-157373), (-32514), 0, (-30606)⟩)⟩ .empty) ⟨(-35), 281757, (some ⟨(-156588), (-32465), 0, (-30760)⟩)⟩ .empty))
private theorem g4rlrr_ok : g4rlrr.pass checker4 = true := by decide +kernel
def g4rlr : Staircase := .node g4rlrl ⟨(-40), 266386, (some ⟨(-160213), (-34627), 0, (-29418)⟩)⟩ g4rlrr
private theorem g4rlr_point : checker4 ⟨(-40), 266386, (some ⟨(-160213), (-34627), 0, (-29418)⟩)⟩ = true := by decide +kernel
private theorem g4rlr_ok : g4rlr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rlr_point,g4rlrl_ok⟩,g4rlrr_ok⟩
def g4rl : Staircase := .node g4rll ⟨(-46), 246838, (some ⟨(-164938), (-36769), 0, (-27678)⟩)⟩ g4rlr
private theorem g4rl_point : checker4 ⟨(-46), 246838, (some ⟨(-164938), (-36769), 0, (-27678)⟩)⟩ = true := by decide +kernel
private theorem g4rl_ok : g4rl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rl_point,g4rll_ok⟩,g4rlr_ok⟩
def g4rrll : Staircase := (.node (.node (.node .empty ⟨(-33), 287745, (some ⟨(-155111), (-32006), 0, (-31148)⟩)⟩ .empty) ⟨(-32), 290693, (some ⟨(-154438), (-31593), 0, (-31379)⟩)⟩ (.node .empty ⟨(-31), 293663, (some ⟨(-153696), (-31434), 0, (-31544)⟩)⟩ .empty)) ⟨(-30), 296576, (some ⟨(-152910), (-31418), 0, (-31670)⟩)⟩ (.node (.node .empty ⟨(-29), 299552, (some ⟨(-152240), (-31076), 0, (-31871)⟩)⟩ .empty) ⟨(-28), 302466, (some ⟨(-151397), (-31208), 0, (-31957)⟩)⟩ .empty))
private theorem g4rrll_ok : g4rrll.pass checker4 = true := by decide +kernel
def g4rrlr : Staircase := (.node (.node (.node .empty ⟨(-26), 308304, (some ⟨(-149895), (-30986), 0, (-32233)⟩)⟩ .empty) ⟨(-24), 314097, (some ⟨(-148128), (-31352), 0, (-32368)⟩)⟩ .empty) ⟨(-22), 320903, (some ⟨(-147625), (-29663), 984, (-33910)⟩)⟩ (.node (.node .empty ⟨(-20), 326405, (some ⟨(-144946), (-31373), 54, (-32775)⟩)⟩ .empty) ⟨(-18), 332066, (some ⟨(-143639), (-31221), 0, (-32774)⟩)⟩ .empty))
private theorem g4rrlr_ok : g4rrlr.pass checker4 = true := by decide +kernel
def g4rrl : Staircase := .node g4rrll ⟨(-27), 305372, (some ⟨(-150575), (-31271), 0, (-32056)⟩)⟩ g4rrlr
private theorem g4rrl_point : checker4 ⟨(-27), 305372, (some ⟨(-150575), (-31271), 0, (-32056)⟩)⟩ = true := by decide +kernel
private theorem g4rrl_ok : g4rrl.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rrl_point,g4rrll_ok⟩,g4rrlr_ok⟩
def g4rrrl : Staircase := (.node (.node (.node .empty ⟨(-14), 343238, (some ⟨(-141201), (-30922), 0, (-32874)⟩)⟩ .empty) ⟨(-11), 351533, (some ⟨(-139264), (-31036), 0, (-32896)⟩)⟩ .empty) ⟨(-8), 359995, (some ⟨(-138736), (-36707), 0, (-29309)⟩)⟩ (.node (.node .empty ⟨(-5), 368185, (some ⟨(-136577), (-39474), 0, (-28276)⟩)⟩ .empty) ⟨(-1), 378700, (some ⟨(-132729), (-40083), 0, (-28914)⟩)⟩ .empty))
private theorem g4rrrl_ok : g4rrrl.pass checker4 = true := by decide +kernel
def g4rrrr : Staircase := (.node (.node (.node .empty ⟨10, 408172, (some ⟨(-120301), (-40523), 0, (-31138)⟩)⟩ .empty) ⟨17, 427975, (some ⟨(-112111), (-42345), 0, (-31576)⟩)⟩ .empty) ⟨27, 451365, (some ⟨(-99313), (-42877), (-594), (-31160)⟩)⟩ (.node (.node .empty ⟨42, 480453, (some ⟨(-82853), (-36996), (-198), (-32879)⟩)⟩ .empty) ⟨69, 521121, (some ⟨(-52374), (-40275), (-5181), (-27985)⟩)⟩ .empty))
private theorem g4rrrr_ok : g4rrrr.pass checker4 = true := by decide +kernel
def g4rrr : Staircase := .node g4rrrl ⟨4, 391540, (some ⟨(-127749), (-43758), 0, (-28214)⟩)⟩ g4rrrr
private theorem g4rrr_point : checker4 ⟨4, 391540, (some ⟨(-127749), (-43758), 0, (-28214)⟩)⟩ = true := by decide +kernel
private theorem g4rrr_ok : g4rrr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rrr_point,g4rrrl_ok⟩,g4rrrr_ok⟩
def g4rr : Staircase := .node g4rrl ⟨(-16), 337679, (some ⟨(-142422), (-31030), 0, (-32831)⟩)⟩ g4rrr
private theorem g4rr_point : checker4 ⟨(-16), 337679, (some ⟨(-142422), (-31030), 0, (-32831)⟩)⟩ = true := by decide +kernel
private theorem g4rr_ok : g4rr.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4rr_point,g4rrl_ok⟩,g4rrr_ok⟩
def g4r : Staircase := .node g4rl ⟨(-34), 284691, (some ⟨(-155857), (-32192), 0, (-30967)⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨(-34), 284691, (some ⟨(-155857), (-32192), 0, (-30967)⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-79), 134626, (some ⟨(-175222), (-33883), (-2627), (-17954)⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-79), 134626, (some ⟨(-175222), (-33883), (-2627), (-17954)⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box030
