module
public import SmallMoments.Staircase
@[expose] public section
namespace Sharp.SmallMoments.Data.Box010
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def box : Box := ⟨(-10000),(-5000),11000,12000⟩
def d : ℤ := 24
def c : ℤ := 40970
def checker1 := pointPass box start 0 8 c d
def g1llll : Staircase := (.node (.node (.node .empty ⟨(-105), (-44741), (some ⟨(-12194), (-50917), 12581, (-4188)⟩)⟩ .empty) ⟨(-86), (-43937), (some ⟨(-7823), (-57262), 8595, 0⟩)⟩ .empty) ⟨(-76), (-40819), (some ⟨(-10027), (-87425), 10953, 20936⟩)⟩ (.node .empty ⟨(-72), (-38842), (some ⟨(-10778), (-103469), 11984, 32777⟩)⟩ .empty))
private theorem g1llll_ok : g1llll.pass checker1 = true := by decide +kernel
def g1lllr : Staircase := (.node (.node (.node .empty ⟨(-66), (-34508), (some ⟨(-13168), (-140291), 14920, 59690⟩)⟩ .empty) ⟨(-64), (-32551), (some ⟨(-14943), (-159198), 16930, 73257⟩)⟩ .empty) ⟨(-62), (-30209), (some ⟨(-14380), (-172562), 16599, 83768⟩)⟩ (.node .empty ⟨(-60), (-27415), (some ⟨(-16500), (-197995), 19045, 102152⟩)⟩ .empty))
private theorem g1lllr_ok : g1lllr.pass checker1 = true := by decide +kernel
def g1lll : Staircase := .node g1llll ⟨(-69), (-36928), (some ⟨(-11004), (-117229), 12467, 43143⟩)⟩ g1lllr
private theorem g1lll_point : checker1 ⟨(-69), (-36928), (some ⟨(-11004), (-117229), 12467, 43143⟩)⟩ = true := by decide +kernel
private theorem g1lll_ok : g1lll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lll_point,g1llll_ok⟩,g1lllr_ok⟩
def g1llr : Staircase := (.node (.node (.node (.node .empty ⟨(-56), (-19985), (some ⟨(-18428), (-252328), 21702, 142808⟩)⟩ .empty) ⟨(-54), (-14997), (some ⟨(-17434), (-278942), 20935, 163905⟩)⟩ .empty) ⟨(-52), (-8869), (some ⟨(-16222), (-310750), 19905, 189222⟩)⟩ (.node .empty ⟨(-51), (-5238), (some ⟨(-13254), (-318095), 16596, 196910⟩)⟩ .empty)) ⟨(-50), (-1207), (some ⟨(-14470), (-347287), 18119, 218741⟩)⟩ (.node (.node .empty ⟨(-49), 3291, (some ⟨(-11204), (-357127), 14368, 228682⟩)⟩ .empty) ⟨(-48), 8371, (some ⟨(-12289), (-391718), 15760, 254801⟩)⟩ (.node .empty ⟨(-47), 14075, (some ⟨(-8385), (-402467), 10976, 266194⟩)⟩ .empty)))
private theorem g1llr_ok : g1llr.pass checker1 = true := by decide +kernel
def g1ll : Staircase := .node g1lll ⟨(-58), (-24067), (some ⟨(-15848), (-217002), 18664, 117079⟩)⟩ g1llr
private theorem g1ll_point : checker1 ⟨(-58), (-24067), (some ⟨(-15848), (-217002), 18664, 117079⟩)⟩ = true := by decide +kernel
private theorem g1ll_ok : g1ll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1ll_point,g1lll_ok⟩,g1llr_ok⟩
def g1lrll : Staircase := (.node (.node (.node .empty ⟨(-45), 27710, (some ⟨0, (-426596), 0, 292181⟩)⟩ .empty) ⟨(-44), 35926, (some ⟨0, (-472199), 0, 327795⟩)⟩ .empty) ⟨(-43), 45250, (some ⟨0, (-493063), 0, 353480⟩)⟩ (.node .empty ⟨(-42), 56012, (some ⟨0, (-549269), 0, 398445⟩)⟩ .empty))
private theorem g1lrll_ok : g1lrll.pass checker1 = true := by decide +kernel
def g1lrlr : Staircase := (.node (.node (.node .empty ⟨(-40), 82853, (some ⟨0, (-601608), 0, 465647⟩)⟩ .empty) ⟨(-39), 99385, (some ⟨0, (-676948), 0, 529092⟩)⟩ .empty) ⟨(-38), 118813, (some ⟨0, (-710218), 0, 573722⟩)⟩ (.node .empty ⟨(-37), 141264, (some ⟨0, (-749223), 0, 625006⟩)⟩ .empty))
private theorem g1lrlr_ok : g1lrlr.pass checker1 = true := by decide +kernel
def g1lrl : Staircase := .node g1lrll ⟨(-41), 68501, (some ⟨0, (-573498), 0, 429902⟩)⟩ g1lrlr
private theorem g1lrl_point : checker1 ⟨(-41), 68501, (some ⟨0, (-573498), 0, 429902⟩)⟩ = true := by decide +kernel
private theorem g1lrl_ok : g1lrl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lrl_point,g1lrll_ok⟩,g1lrlr_ok⟩
def g1lrr : Staircase := (.node (.node (.node (.node .empty ⟨(-35), 198165, (some ⟨0, (-833716), 0, 743704⟩)⟩ .empty) ⟨(-34), 220984, none⟩ .empty) ⟨(-33), 231690, none⟩ (.node .empty ⟨(-32), 242933, none⟩ .empty)) ⟨(-31), 254738, none⟩ (.node (.node .empty ⟨(-30), 267129, none⟩ .empty) ⟨(-29), 280128, none⟩ (.node .empty ⟨(-28), 286940, (some ⟨(-464516), 0, 111484, 70514⟩)⟩ .empty)))
private theorem g1lrr_ok : g1lrr.pass checker1 = true := by decide +kernel
def g1lr : Staircase := .node g1lrl ⟨(-36), 167614, (some ⟨0, (-787930), 0, 680012⟩)⟩ g1lrr
private theorem g1lr_point : checker1 ⟨(-36), 167614, (some ⟨0, (-787930), 0, 680012⟩)⟩ = true := by decide +kernel
private theorem g1lr_ok : g1lr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1lr_point,g1lrl_ok⟩,g1lrr_ok⟩
def g1l : Staircase := .node g1ll ⟨(-46), 20463, (some ⟨(-4374), (-414943), 5904, 279177⟩)⟩ g1lr
private theorem g1l_point : checker1 ⟨(-46), 20463, (some ⟨(-4374), (-414943), 5904, 279177⟩)⟩ = true := by decide +kernel
private theorem g1l_ok : g1l.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1l_point,g1ll_ok⟩,g1lr_ok⟩
def g1rlll : Staircase := (.node (.node (.node .empty ⟨(-26), 294840, (some ⟨(-601044), (-251732), 219609, 210775⟩)⟩ .empty) ⟨(-25), 297478, (some ⟨(-624152), (-307184), 239132, 245120⟩)⟩ .empty) ⟨(-24), 299648, (some ⟨(-640970), (-352526), 253722, 273629⟩)⟩ (.node .empty ⟨(-23), 301532, (some ⟨(-653277), (-388135), 264484, 296302⟩)⟩ .empty))
private theorem g1rlll_ok : g1rlll.pass checker1 = true := by decide +kernel
def g1rllr : Staircase := (.node (.node (.node .empty ⟨(-20), 306334, (some ⟨(-680037), (-476909), 288669, 353678⟩)⟩ .empty) ⟨(-18), 309293, (some ⟨(-693500), (-527209), 301112, 386672⟩)⟩ .empty) ⟨(-16), 312308, (some ⟨(-691170), (-563120), 293093, 395898⟩)⟩ (.node .empty ⟨(-14), 315474, (some ⟨(-702378), (-604918), 302688, 423029⟩)⟩ .empty))
private theorem g1rllr_ok : g1rllr.pass checker1 = true := by decide +kernel
def g1rll : Staircase := .node g1rlll ⟨(-22), 303235, (some ⟨(-663334), (-419224), 273394, 316268⟩)⟩ g1rllr
private theorem g1rll_point : checker1 ⟨(-22), 303235, (some ⟨(-663334), (-419224), 273394, 316268⟩)⟩ = true := by decide +kernel
private theorem g1rll_ok : g1rll.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rll_point,g1rlll_ok⟩,g1rllr_ok⟩
def g1rlr : Staircase := (.node (.node (.node (.node .empty ⟨(-10), 322968, (some ⟨(-727060), (-709749), 324786, 491548⟩)⟩ .empty) ⟨(-8), 327649, (some ⟨(-740920), (-777032), 337758, 535874⟩)⟩ .empty) ⟨(-6), 333303, (some ⟨(-758137), (-850838), 352989, 584372⟩)⟩ (.node .empty ⟨(-5), 336605, (some ⟨(-769131), (-889939), 362096, 609843⟩)⟩ .empty)) ⟨(-4), 340291, (some ⟨(-778909), (-942545), 371532, 644744⟩)⟩ (.node (.node .empty ⟨(-3), 344480, (some ⟨(-792594), (-993073), 383008, 677724⟩)⟩ .empty) ⟨(-2), 349284, (some ⟨(-808289), (-1051026), 396169, 715551⟩)⟩ (.node .empty ⟨(-1), 354750, (some ⟨(-797193), (-1094227), 379868, 725212⟩)⟩ .empty)))
private theorem g1rlr_ok : g1rlr.pass checker1 = true := by decide +kernel
def g1rl : Staircase := .node g1rll ⟨(-12), 318978, (some ⟨(-713795), (-659568), 313503, 458824⟩)⟩ g1rlr
private theorem g1rl_point : checker1 ⟨(-12), 318978, (some ⟨(-713795), (-659568), 313503, 458824⟩)⟩ = true := by decide +kernel
private theorem g1rl_ok : g1rl.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rl_point,g1rll_ok⟩,g1rlr_ok⟩
def g1rrl : Staircase := (.node (.node (.node (.node .empty ⟨1, 368422, (some ⟨(-838210), (-1258295), 413793, 830497⟩)⟩ .empty) ⟨2, 376890, (some ⟨(-827695), (-1326799), 397960, 854357⟩)⟩ .empty) ⟨3, 386765, (some ⟨(-854546), (-1443968), 419855, 928327⟩)⟩ (.node .empty ⟨4, 398405, (some ⟨(-886195), (-1582075), 445663, 1015516⟩)⟩ .empty)) ⟨5, 411903, (some ⟨(-885139), (-1673432), 435572, 1049905⟩)⟩ (.node (.node .empty ⟨6, 427406, (some ⟨(-883727), (-1773320), 425189, 1088202⟩)⟩ .empty) ⟨7, 445439, (some ⟨(-925432), (-1973502), 457534, 1210252⟩)⟩ (.node .empty ⟨8, 466534, (some ⟨(-926833), (-2106463), 449653, 1266590⟩)⟩ .empty)))
private theorem g1rrl_ok : g1rrl.pass checker1 = true := by decide +kernel
def g1rrr : Staircase := (.node (.node (.node (.node .empty ⟨10, 518443, (some ⟨(-878110), (-2289352), 389885, 1304086⟩)⟩ .empty) ⟨11, 550103, (some ⟨(-827299), (-2325695), 342210, 1282990⟩)⟩ .empty) ⟨12, 585196, (some ⟨(-756781), (-2382160), 287765, 1282232⟩)⟩ (.node .empty ⟨13, 623171, (some ⟨(-663186), (-2292654), 217967, 1185376⟩)⟩ .empty)) ⟨14, 661891, (some ⟨(-515844), (-1998873), 122117, 971651⟩)⟩ (.node (.node .empty ⟨15, 698367, (some ⟨(-345773), (-1550868), 31173, 691020⟩)⟩ .empty) ⟨16, 730370, (some ⟨(-265448), (-1262785), 0, 516861⟩)⟩ (.node .empty ⟨17, 751790, (some ⟨(-18272), (-93510), 0, 0⟩)⟩ .empty)))
private theorem g1rrr_ok : g1rrr.pass checker1 = true := by decide +kernel
def g1rr : Staircase := .node g1rrl ⟨9, 490627, (some ⟨(-927527), (-2252071), 441087, 1328499⟩)⟩ g1rrr
private theorem g1rr_point : checker1 ⟨9, 490627, (some ⟨(-927527), (-2252071), 441087, 1328499⟩)⟩ = true := by decide +kernel
private theorem g1rr_ok : g1rr.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1rr_point,g1rrl_ok⟩,g1rrr_ok⟩
def g1r : Staircase := .node g1rl ⟨0, 361018, (some ⟨(-816000), (-1169455), 395423, 773487⟩)⟩ g1rr
private theorem g1r_point : checker1 ⟨0, 361018, (some ⟨(-816000), (-1169455), 395423, 773487⟩)⟩ = true := by decide +kernel
private theorem g1r_ok : g1r.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1r_point,g1rl_ok⟩,g1rr_ok⟩
def g1 : Staircase := .node g1l ⟨(-27), 291538, (some ⟨(-580484), (-211877), 203805, 186055⟩)⟩ g1r
private theorem g1_point : checker1 ⟨(-27), 291538, (some ⟨(-580484), (-211877), 203805, 186055⟩)⟩ = true := by decide +kernel
private theorem g1_ok : g1.pass checker1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g1_point,g1l_ok⟩,g1r_ok⟩
theorem check1 : g1.pass checker1 = true := g1_ok
def upper1 (h : ℤ) := g1.lookup h (cap 1 c box.rLo)
def checker2 := pointPass box upper1 1 8 c d
def g2llll : Staircase := (.node (.node (.node .empty ⟨(-180), (-89482), (some ⟨(-12189), (-50896), 12576, (-4203)⟩)⟩ .empty) ⟨(-131), (-88680), (some ⟨(-12189), (-50896), 12576, (-4203)⟩)⟩ .empty) ⟨(-109), (-87065), (some ⟨(-10002), (-43210), 9629, (-8892)⟩)⟩ (.node (.node .empty ⟨(-99), (-82522), (some ⟨(-10990), (-54041), 9341, 0⟩)⟩ .empty) ⟨(-95), (-80398), (some ⟨(-8048), (-53034), 5320, 0⟩)⟩ .empty))
private theorem g2llll_ok : g2llll.pass checker2 = true := by decide +kernel
def g2lllr : Staircase := (.node (.node (.node .empty ⟨(-87), (-72270), (some ⟨(-6518), (-61369), 0, 9936⟩)⟩ .empty) ⟨(-83), (-66063), (some ⟨(-9093), (-77875), 0, 25695⟩)⟩ .empty) ⟨(-80), (-59253), (some ⟨(-11629), (-93362), 0, 41561⟩)⟩ (.node (.node .empty ⟨(-77), (-48428), (some ⟨(-14969), (-113990), 0, 62983⟩)⟩ .empty) ⟨(-75), (-39438), (some ⟨(-17591), (-128122), 0, 79795⟩)⟩ .empty))
private theorem g2lllr_ok : g2lllr.pass checker2 = true := by decide +kernel
def g2lll : Staircase := .node g2llll ⟨(-91), (-77054), (some ⟨(-5607), (-51637), 1185, 734⟩)⟩ g2lllr
private theorem g2lll_point : checker2 ⟨(-91), (-77054), (some ⟨(-5607), (-51637), 1185, 734⟩)⟩ = true := by decide +kernel
private theorem g2lll_ok : g2lll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lll_point,g2llll_ok⟩,g2lllr_ok⟩
def g2llrl : Staircase := (.node (.node (.node .empty ⟨(-71), (-15428), (some ⟨(-23824), (-153436), 0, 119268⟩)⟩ .empty) ⟨(-70), (-7253), (some ⟨(-46940), (-76555), 0, 62568⟩)⟩ .empty) ⟨(-69), (-1838), (some ⟨(-71167), 5480, 0, 0⟩)⟩ (.node (.node .empty ⟨(-68), 2914, (some ⟨(-77985), 4867, 0, 0⟩)⟩ .empty) ⟨(-67), 7810, (some ⟨(-82607), 7609, 0, 0⟩)⟩ .empty))
private theorem g2llrl_ok : g2llrl.pass checker2 = true := by decide +kernel
def g2llrr : Staircase := (.node (.node (.node .empty ⟨(-65), 17356, (some ⟨(-97065), 33660, 0, (-19524)⟩)⟩ .empty) ⟨(-64), 22164, (some ⟨(-101652), 38021, 0, (-20749)⟩)⟩ .empty) ⟨(-63), 25721, (some ⟨(-109648), 66188, 0, (-40970)⟩)⟩ (.node .empty ⟨(-62), 30754, (some ⟨(-120525), 60273, 5453, (-35517)⟩)⟩ .empty))
private theorem g2llrr_ok : g2llrr.pass checker2 = true := by decide +kernel
def g2llr : Staircase := .node g2llrl ⟨(-66), 12715, (some ⟨(-92558), 30695, 0, (-19045)⟩)⟩ g2llrr
private theorem g2llr_point : checker2 ⟨(-66), 12715, (some ⟨(-92558), 30695, 0, (-19045)⟩)⟩ = true := by decide +kernel
private theorem g2llr_ok : g2llr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2llr_point,g2llrl_ok⟩,g2llrr_ok⟩
def g2ll : Staircase := .node g2lll ⟨(-73), (-28695), (some ⟨(-20261), (-135682), 0, 95458⟩)⟩ g2llr
private theorem g2ll_point : checker2 ⟨(-73), (-28695), (some ⟨(-20261), (-135682), 0, 95458⟩)⟩ = true := by decide +kernel
private theorem g2ll_ok : g2ll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2ll_point,g2lll_ok⟩,g2llr_ok⟩
def g2lrll : Staircase := (.node (.node (.node .empty ⟨(-60), 40028, (some ⟨(-155012), 31445, 27365, (-13605)⟩)⟩ .empty) ⟨(-59), 42782, (some ⟨(-173329), 12707, 39723, 0⟩)⟩ .empty) ⟨(-58), 46232, (some ⟨(-178241), 7014, 38276, 0⟩)⟩ (.node (.node .empty ⟨(-57), 50149, (some ⟨(-182489), 8293, 38814, 0⟩)⟩ .empty) ⟨(-56), 54254, (some ⟨(-186949), 9845, 39477, 0⟩)⟩ .empty))
private theorem g2lrll_ok : g2lrll.pass checker2 = true := by decide +kernel
def g2lrlr : Staircase := (.node (.node (.node .empty ⟨(-52), 65458, (some ⟨(-261702), (-190254), 100939, 120758⟩)⟩ .empty) ⟨(-50), 68517, (some ⟨(-269320), (-214508), 106740, 136359⟩)⟩ .empty) ⟨(-48), 73036, (some ⟨(-275536), (-239888), 111721, 152339⟩)⟩ (.node (.node .empty ⟨(-46), 76566, (some ⟨(-278526), (-258237), 113832, 164056⟩)⟩ .empty) ⟨(-44), 80584, (some ⟨(-279652), (-274030), 114209, 174040⟩)⟩ .empty))
private theorem g2lrlr_ok : g2lrlr.pass checker2 = true := by decide +kernel
def g2lrl : Staircase := .node g2lrll ⟨(-54), 60684, (some ⟨(-237493), (-122184), 80196, 78345⟩)⟩ g2lrlr
private theorem g2lrl_point : checker2 ⟨(-54), 60684, (some ⟨(-237493), (-122184), 80196, 78345⟩)⟩ = true := by decide +kernel
private theorem g2lrl_ok : g2lrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrl_point,g2lrll_ok⟩,g2lrlr_ok⟩
def g2lrrl : Staircase := (.node (.node (.node .empty ⟨(-39), 93764, (some ⟨(-277190), (-309202), 110525, 197162⟩)⟩ .empty) ⟨(-37), 100929, (some ⟨(-273133), (-320056), 105850, 204155⟩)⟩ .empty) ⟨(-35), 109540, (some ⟨(-269990), (-342259), 102371, 218317⟩)⟩ (.node (.node .empty ⟨(-33), 120078, (some ⟨(-265496), (-368094), 97466, 234652⟩)⟩ .empty) ⟨(-31), 132541, (some ⟨(-251020), (-385983), 80283, 238992⟩)⟩ .empty))
private theorem g2lrrl_ok : g2lrrl.pass checker2 = true := by decide +kernel
def g2lrrr : Staircase := (.node (.node (.node .empty ⟨(-28), 159885, (some ⟨(-231923), (-464007), 57643, 278303⟩)⟩ .empty) ⟨(-27), 171608, (some ⟨(-229764), (-506513), 54671, 305381⟩)⟩ .empty) ⟨(-26), 185067, (some ⟨(-213226), (-518373), 36765, 306887⟩)⟩ (.node .empty ⟨(-25), 200246, (some ⟨(-199445), (-539858), 22254, 317464⟩)⟩ .empty))
private theorem g2lrrr_ok : g2lrrr.pass checker2 = true := by decide +kernel
def g2lrr : Staircase := .node g2lrrl ⟨(-29), 149516, (some ⟨(-246615), (-452847), 74518, 279038⟩)⟩ g2lrrr
private theorem g2lrr_point : checker2 ⟨(-29), 149516, (some ⟨(-246615), (-452847), 74518, 279038⟩)⟩ = true := by decide +kernel
private theorem g2lrr_ok : g2lrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lrr_point,g2lrrl_ok⟩,g2lrrr_ok⟩
def g2lr : Staircase := .node g2lrl ⟨(-42), 85232, (some ⟨(-278819), (-285208), 112813, 181531⟩)⟩ g2lrr
private theorem g2lr_point : checker2 ⟨(-42), 85232, (some ⟨(-278819), (-285208), 112813, 181531⟩)⟩ = true := by decide +kernel
private theorem g2lr_ok : g2lr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2lr_point,g2lrl_ok⟩,g2lrr_ok⟩
def g2l : Staircase := .node g2ll ⟨(-61), 35844, (some ⟨(-133490), 51424, 12632, (-28338)⟩)⟩ g2lr
private theorem g2l_point : checker2 ⟨(-61), 35844, (some ⟨(-133490), 51424, 12632, (-28338)⟩)⟩ = true := by decide +kernel
private theorem g2l_ok : g2l.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2l_point,g2ll_ok⟩,g2lr_ok⟩
def g2rlll : Staircase := (.node (.node (.node .empty ⟨(-23), 236040, (some ⟨(-179957), (-621494), 0, 368669⟩)⟩ .empty) ⟨(-22), 258077, (some ⟨(-188088), (-689785), 0, 412193⟩)⟩ .empty) ⟨(-21), 283315, (some ⟨(-209213), (-667942), 0, 388494⟩)⟩ (.node (.node .empty ⟨(-20), 309636, (some ⟨(-236954), (-554871), 0, 302013⟩)⟩ .empty) ⟨(-19), 334449, (some ⟨(-260253), (-350777), 0, 162640⟩)⟩ .empty))
private theorem g2rlll_ok : g2rlll.pass checker2 = true := by decide +kernel
def g2rllr : Staircase := (.node (.node (.node .empty ⟨(-17), 363081, (some ⟨(-254205), (-75128), 0, 2050⟩)⟩ .empty) ⟨(-16), 375101, (some ⟨(-254951), (-73324), 23, 0⟩)⟩ .empty) ⟨(-15), 387073, (some ⟨(-254997), (-74290), 0, 0⟩)⟩ (.node (.node .empty ⟨(-14), 397109, (some ⟨(-299730), (-87740), 32591, 0⟩)⟩ .empty) ⟨(-13), 406641, (some ⟨(-297044), (-92841), 31685, 1⟩)⟩ .empty))
private theorem g2rllr_ok : g2rllr.pass checker2 = true := by decide +kernel
def g2rll : Staircase := .node g2rlll ⟨(-18), 350818, (some ⟨(-253134), (-77558), 0, 4422⟩)⟩ g2rllr
private theorem g2rll_point : checker2 ⟨(-18), 350818, (some ⟨(-253134), (-77558), 0, 4422⟩)⟩ = true := by decide +kernel
private theorem g2rll_ok : g2rll.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rll_point,g2rlll_ok⟩,g2rllr_ok⟩
def g2rlrl : Staircase := (.node (.node (.node .empty ⟨(-11), 423559, (some ⟨(-299584), (-108618), 42355, 13247⟩)⟩ .empty) ⟨(-10), 432498, (some ⟨(-304195), (-127463), 50685, 26081⟩)⟩ .empty) ⟨(-9), 439695, (some ⟨(-313841), (-153453), 66173, 48644⟩)⟩ (.node (.node .empty ⟨(-8), 442285, (some ⟨(-344529), (-186849), 110392, 101410⟩)⟩ .empty) ⟨(-7), 445746, (some ⟨(-355438), (-209167), 125129, 123279⟩)⟩ .empty))
private theorem g2rlrl_ok : g2rlrl.pass checker2 = true := by decide +kernel
def g2rlrr : Staircase := (.node (.node (.node .empty ⟨(-3), 454483, (some ⟨(-375158), (-268564), 150514, 170781⟩)⟩ .empty) ⟨(-1), 458857, (some ⟨(-380772), (-293922), 157384, 188291⟩)⟩ .empty) ⟨1, 462232, (some ⟨(-385275), (-317113), 162698, 203624⟩)⟩ (.node .empty ⟨3, 465803, (some ⟨(-389194), (-343084), 167517, 220324⟩)⟩ .empty))
private theorem g2rlrr_ok : g2rlrr.pass checker2 = true := by decide +kernel
def g2rlr : Staircase := .node g2rlrl ⟨(-5), 450731, (some ⟨(-367558), (-241707), 140998, 150749⟩)⟩ g2rlrr
private theorem g2rlr_point : checker2 ⟨(-5), 450731, (some ⟨(-367558), (-241707), 140998, 150749⟩)⟩ = true := by decide +kernel
private theorem g2rlr_ok : g2rlr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rlr_point,g2rlrl_ok⟩,g2rlrr_ok⟩
def g2rl : Staircase := .node g2rll ⟨(-12), 414998, (some ⟨(-291071), (-80289), 33653, 1⟩)⟩ g2rlr
private theorem g2rl_point : checker2 ⟨(-12), 414998, (some ⟨(-291071), (-80289), 33653, 1⟩)⟩ = true := by decide +kernel
private theorem g2rl_ok : g2rl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rl_point,g2rll_ok⟩,g2rlr_ok⟩
def g2rrll : Staircase := (.node (.node (.node .empty ⟨9, 479089, (some ⟨(-400883), (-427023), 180632, 272041⟩)⟩ .empty) ⟨11, 484977, (some ⟨(-386613), (-442499), 162264, 264177⟩)⟩ .empty) ⟨13, 492044, (some ⟨(-390033), (-483885), 166180, 288140⟩)⟩ (.node (.node .empty ⟨15, 497789, (some ⟨(-393315), (-535010), 170112, 317421⟩)⟩ .empty) ⟨16, 501949, (some ⟨(-396230), (-563019), 172783, 332973⟩)⟩ .empty))
private theorem g2rrll_ok : g2rrll.pass checker2 = true := by decide +kernel
def g2rrlr : Staircase := (.node (.node (.node .empty ⟨18, 513542, (some ⟨(-399090), (-634731), 176371, 372787⟩)⟩ .empty) ⟨19, 520698, (some ⟨(-381892), (-641689), 156769, 359590⟩)⟩ .empty) ⟨20, 528747, (some ⟨(-385530), (-688237), 160031, 384779⟩)⟩ (.node (.node .empty ⟨21, 537804, (some ⟨(-388957), (-739105), 163085, 411892⟩)⟩ .empty) ⟨22, 547840, (some ⟨(-370070), (-748557), 144119, 400839⟩)⟩ .empty))
private theorem g2rrlr_ok : g2rrlr.pass checker2 = true := by decide +kernel
def g2rrl : Staircase := .node g2rrll ⟨17, 507386, (some ⟨(-399111), (-594285), 175284, 349918⟩)⟩ g2rrlr
private theorem g2rrl_point : checker2 ⟨17, 507386, (some ⟨(-399111), (-594285), 175284, 349918⟩)⟩ = true := by decide +kernel
private theorem g2rrl_ok : g2rrl.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrl_point,g2rrll_ok⟩,g2rrlr_ok⟩
def g2rrrl : Staircase := (.node (.node (.node .empty ⟨24, 571179, (some ⟨(-350271), (-810965), 126645, 417114⟩)⟩ .empty) ⟨25, 584560, (some ⟨(-350843), (-872936), 127913, 448328⟩)⟩ .empty) ⟨26, 599056, (some ⟨(-329148), (-883249), 110529, 439769⟩)⟩ (.node (.node .empty ⟨27, 614648, (some ⟨(-296742), (-890662), 87974, 431634⟩)⟩ .empty) ⟨28, 630981, (some ⟨(-260195), (-855632), 62889, 395945⟩)⟩ .empty))
private theorem g2rrrl_ok : g2rrrl.pass checker2 = true := by decide +kernel
def g2rrrr : Staircase := (.node (.node (.node .empty ⟨30, 664027, (some ⟨(-157191), (-644553), 6070, 253914⟩)⟩ .empty) ⟨31, 680896, (some ⟨(-139187), (-591229), 0, 217653⟩)⟩ .empty) ⟨32, 694614, (some ⟨(-118943), (-513096), 0, 177847⟩)⟩ (.node .empty ⟨33, 704630, (some ⟨(-20244), (-94206), 0, 0⟩)⟩ .empty))
private theorem g2rrrr_ok : g2rrrr.pass checker2 = true := by decide +kernel
def g2rrr : Staircase := .node g2rrrl ⟨29, 647780, (some ⟨(-210436), (-767191), 32732, 331284⟩)⟩ g2rrrr
private theorem g2rrr_point : checker2 ⟨29, 647780, (some ⟨(-210436), (-767191), 32732, 331284⟩)⟩ = true := by decide +kernel
private theorem g2rrr_ok : g2rrr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rrr_point,g2rrrl_ok⟩,g2rrrr_ok⟩
def g2rr : Staircase := .node g2rrl ⟨23, 558900, (some ⟨(-370428), (-800997), 144611, 426693⟩)⟩ g2rrr
private theorem g2rr_point : checker2 ⟨23, 558900, (some ⟨(-370428), (-800997), 144611, 426693⟩)⟩ = true := by decide +kernel
private theorem g2rr_ok : g2rr.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2rr_point,g2rrl_ok⟩,g2rrr_ok⟩
def g2r : Staircase := .node g2rl ⟨6, 471895, (some ⟨(-395176), (-380602), 174156, 243798⟩)⟩ g2rr
private theorem g2r_point : checker2 ⟨6, 471895, (some ⟨(-395176), (-380602), 174156, 243798⟩)⟩ = true := by decide +kernel
private theorem g2r_ok : g2r.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2r_point,g2rl_ok⟩,g2rr_ok⟩
def g2 : Staircase := .node g2l ⟨(-24), 217239, (some ⟨(-188222), (-571019), 9927, 336060⟩)⟩ g2r
private theorem g2_point : checker2 ⟨(-24), 217239, (some ⟨(-188222), (-571019), 9927, 336060⟩)⟩ = true := by decide +kernel
private theorem g2_ok : g2.pass checker2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g2_point,g2l_ok⟩,g2r_ok⟩
theorem check2 : g2.pass checker2 = true := g2_ok
def upper2 (h : ℤ) := g2.lookup h (cap 2 c box.rLo)
def checker3 := pointPass box upper2 2 8 c d
def g3llll : Staircase := (.node (.node (.node .empty ⟨(-192), (-99380), none⟩ .empty) ⟨(-191), (-99021), none⟩ .empty) ⟨(-190), (-98656), none⟩ (.node .empty ⟨(-189), (-98286), none⟩ .empty))
private theorem g3llll_ok : g3llll.pass checker3 = true := by decide +kernel
def g3lllr : Staircase := (.node (.node (.node .empty ⟨(-100), (-97656), (some ⟨(-29532), (-4528), 0, (-21649)⟩)⟩ .empty) ⟨(-87), (-73227), (some ⟨(-78448), (-21457), 22282, (-3784)⟩)⟩ .empty) ⟨(-82), (-64834), (some ⟨(-87731), (-31922), 20834, 0⟩)⟩ (.node .empty ⟨(-78), (-56727), (some ⟨(-110635), (-98825), 38580, 42653⟩)⟩ .empty))
private theorem g3lllr_ok : g3lllr.pass checker3 = true := by decide +kernel
def g3lll : Staircase := .node g3llll ⟨(-188), (-97911), none⟩ g3lllr
private theorem g3lll_point : checker3 ⟨(-188), (-97911), none⟩ = true := by decide +kernel
private theorem g3lll_ok : g3lll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lll_point,g3llll_ok⟩,g3lllr_ok⟩
def g3llrl : Staircase := (.node (.node (.node .empty ⟨(-70), (-38443), (some ⟨(-115705), (-144660), 38563, 73671⟩)⟩ .empty) ⟨(-66), (-25197), (some ⟨(-111805), (-158284), 31693, 84249⟩)⟩ .empty) ⟨(-63), (-13464), (some ⟨(-104526), (-156967), 20718, 84558⟩)⟩ (.node .empty ⟨(-60), 5030, (some ⟨(-92438), (-147680), 2811, 77728⟩)⟩ .empty))
private theorem g3llrl_ok : g3llrl.pass checker3 = true := by decide +kernel
def g3llrr : Staircase := (.node (.node (.node .empty ⟨(-56), 42319, (some ⟨(-93365), (-277985), 0, 171303⟩)⟩ .empty) ⟨(-55), 54060, (some ⟨(-108578), (-220784), 0, 130996⟩)⟩ .empty) ⟨(-54), 60793, (some ⟨(-125450), (-91602), 0, 44649⟩)⟩ (.node .empty ⟨(-53), 67271, (some ⟨(-136410), (-26000), 0, 0⟩)⟩ .empty))
private theorem g3llrr_ok : g3llrr.pass checker3 = true := by decide +kernel
def g3llr : Staircase := .node g3llrl ⟨(-58), 20288, (some ⟨(-90159), (-199863), 0, 115299⟩)⟩ g3llrr
private theorem g3llr_point : checker3 ⟨(-58), 20288, (some ⟨(-90159), (-199863), 0, 115299⟩)⟩ = true := by decide +kernel
private theorem g3llr_ok : g3llr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3llr_point,g3llrl_ok⟩,g3llrr_ok⟩
def g3ll : Staircase := .node g3lll ⟨(-74), (-48603), (some ⟨(-116180), (-127543), 41446, 61540⟩)⟩ g3llr
private theorem g3ll_point : checker3 ⟨(-74), (-48603), (some ⟨(-116180), (-127543), 41446, 61540⟩)⟩ = true := by decide +kernel
private theorem g3ll_ok : g3ll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3ll_point,g3lll_ok⟩,g3llr_ok⟩
def g3lrll : Staircase := (.node (.node (.node .empty ⟨(-51), 82138, (some ⟨(-144161), (-26544), 0, 0⟩)⟩ .empty) ⟨(-50), 89687, (some ⟨(-146756), (-24929), 0, 0⟩)⟩ .empty) ⟨(-49), 97238, (some ⟨(-151464), (-21272), 0, (-3665)⟩)⟩ (.node .empty ⟨(-48), 104721, (some ⟨(-153922), (-5452), 0, (-12398)⟩)⟩ .empty))
private theorem g3lrll_ok : g3lrll.pass checker3 = true := by decide +kernel
def g3lrlr : Staircase := (.node (.node (.node .empty ⟨(-46), 118913, (some ⟨(-165359), 29707, 526, (-40444)⟩)⟩ .empty) ⟨(-45), 125641, (some ⟨(-176597), 20526, 9817, (-31153)⟩)⟩ .empty) ⟨(-44), 132075, (some ⟨(-182534), 16963, 13682, (-27288)⟩)⟩ (.node .empty ⟨(-43), 137948, (some ⟨(-195707), 5010, 24556, (-16414)⟩)⟩ .empty))
private theorem g3lrlr_ok : g3lrlr.pass checker3 = true := by decide +kernel
def g3lrl : Staircase := .node g3lrll ⟨(-47), 112118, (some ⟨(-160869), 20614, 0, (-33083)⟩)⟩ g3lrlr
private theorem g3lrl_point : checker3 ⟨(-47), 112118, (some ⟨(-160869), 20614, 0, (-33083)⟩)⟩ = true := by decide +kernel
private theorem g3lrl_ok : g3lrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrl_point,g3lrll_ok⟩,g3lrlr_ok⟩
def g3lrrl : Staircase := (.node (.node (.node .empty ⟨(-41), 149033, (some ⟨(-217451), (-19945), 39308, 1⟩)⟩ .empty) ⟨(-40), 154187, (some ⟨(-218400), (-17123), 39543, 0⟩)⟩ .empty) ⟨(-39), 159412, (some ⟨(-221800), (-22796), 39070, 0⟩)⟩ (.node .empty ⟨(-38), 164936, (some ⟨(-223855), (-23807), 38986, 0⟩)⟩ .empty))
private theorem g3lrrl_ok : g3lrrl.pass checker3 = true := by decide +kernel
def g3lrrr : Staircase := (.node (.node (.node .empty ⟨(-36), 177053, (some ⟨(-231219), (-36041), 42256, 6422⟩)⟩ .empty) ⟨(-34), 184923, (some ⟨(-265948), (-113105), 77749, 64347⟩)⟩ .empty) ⟨(-31), 192571, (some ⟨(-298721), (-211827), 110980, 130205⟩)⟩ (.node .empty ⟨(-27), 204802, (some ⟨(-305099), (-246723), 117265, 153056⟩)⟩ .empty))
private theorem g3lrrr_ok : g3lrrr.pass checker3 = true := by decide +kernel
def g3lrr : Staircase := .node g3lrrl ⟨(-37), 171099, (some ⟨(-225835), (-25244), 38770, 0⟩)⟩ g3lrrr
private theorem g3lrr_point : checker3 ⟨(-37), 171099, (some ⟨(-225835), (-25244), 38770, 0⟩)⟩ = true := by decide +kernel
private theorem g3lrr_ok : g3lrr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lrr_point,g3lrrl_ok⟩,g3lrrr_ok⟩
def g3lr : Staircase := .node g3lrl ⟨(-42), 143700, (some ⟨(-207864), (-6186), 35233, (-5221)⟩)⟩ g3lrr
private theorem g3lr_point : checker3 ⟨(-42), 143700, (some ⟨(-207864), (-6186), 35233, (-5221)⟩)⟩ = true := by decide +kernel
private theorem g3lr_ok : g3lr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3lr_point,g3lrl_ok⟩,g3lrr_ok⟩
def g3l : Staircase := .node g3ll ⟨(-52), 74688, (some ⟨(-140604), (-26613), 0, 0⟩)⟩ g3lr
private theorem g3l_point : checker3 ⟨(-52), 74688, (some ⟨(-140604), (-26613), 0, 0⟩)⟩ = true := by decide +kernel
private theorem g3l_ok : g3l.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3l_point,g3ll_ok⟩,g3lr_ok⟩
def g3rlll : Staircase := (.node (.node (.node .empty ⟨(-19), 230329, (some ⟨(-300612), (-306112), 112191, 187415⟩)⟩ .empty) ⟨(-16), 245925, (some ⟨(-285605), (-332416), 94089, 192262⟩)⟩ .empty) ⟨(-13), 271017, (some ⟨(-263148), (-384935), 68400, 208600⟩)⟩ (.node .empty ⟨(-11), 293830, (some ⟨(-252516), (-431755), 55829, 229747⟩)⟩ .empty))
private theorem g3rlll_ok : g3rlll.pass checker3 = true := by decide +kernel
def g3rllr : Staircase := (.node (.node (.node .empty ⟨(-7), 348913, (some ⟨(-205920), (-460309), 11586, 227801⟩)⟩ .empty) ⟨(-5), 380545, (some ⟨(-198942), (-421837), 0, 193162⟩)⟩ .empty) ⟨(-3), 412645, (some ⟨(-206988), (-275455), 0, 94982⟩)⟩ (.node .empty ⟨(-2), 422162, (some ⟨(-194642), (-130554), 0, 15303⟩)⟩ .empty))
private theorem g3rllr_ok : g3rllr.pass checker3 = true := by decide +kernel
def g3rll : Staircase := .node g3rlll ⟨(-9), 319432, (some ⟨(-240608), (-482366), 42286, 253408⟩)⟩ g3rllr
private theorem g3rll_point : checker3 ⟨(-9), 319432, (some ⟨(-240608), (-482366), 42286, 253408⟩)⟩ = true := by decide +kernel
private theorem g3rll_ok : g3rll.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rll_point,g3rlll_ok⟩,g3rllr_ok⟩
def g3rlrl : Staircase := (.node (.node (.node .empty ⟨0, 441634, (some ⟨(-199240), (-111623), 5167, 0⟩)⟩ .empty) ⟨1, 450561, (some ⟨(-194436), (-112954), 3977, 0⟩)⟩ .empty) ⟨2, 458961, (some ⟨(-196601), (-107343), 7491, (-6504)⟩)⟩ (.node .empty ⟨3, 466722, (some ⟨(-197353), (-83126), 18225, (-11723)⟩)⟩ .empty))
private theorem g3rlrl_ok : g3rlrl.pass checker3 = true := by decide +kernel
def g3rlrr : Staircase := (.node (.node (.node .empty ⟨5, 479721, (some ⟨(-196065), (-100021), 24571, 0⟩)⟩ .empty) ⟨6, 485843, (some ⟨(-191460), (-100341), 24084, 0⟩)⟩ .empty) ⟨7, 491156, (some ⟨(-187357), (-94447), 25865, 0⟩)⟩ (.node .empty ⟨8, 496874, (some ⟨(-183463), (-92486), 26266, 0⟩)⟩ .empty))
private theorem g3rlrr_ok : g3rlrr.pass checker3 = true := by decide +kernel
def g3rlr : Staircase := .node g3rlrl ⟨4, 473452, (some ⟨(-200431), (-96103), 26233, 0⟩)⟩ g3rlrr
private theorem g3rlr_point : checker3 ⟨4, 473452, (some ⟨(-200431), (-96103), 26233, 0⟩)⟩ = true := by decide +kernel
private theorem g3rlr_ok : g3rlr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rlr_point,g3rlrl_ok⟩,g3rlrr_ok⟩
def g3rl : Staircase := .node g3rll ⟨(-1), 432135, (some ⟨(-192342), (-122801), 0, 10129⟩)⟩ g3rlr
private theorem g3rl_point : checker3 ⟨(-1), 432135, (some ⟨(-192342), (-122801), 0, 10129⟩)⟩ = true := by decide +kernel
private theorem g3rl_ok : g3rl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rl_point,g3rll_ok⟩,g3rlr_ok⟩
def g3rrll : Staircase := (.node (.node (.node .empty ⟨10, 507138, (some ⟨(-181011), (-98446), 32019, 7933⟩)⟩ .empty) ⟨12, 513784, (some ⟨(-201083), (-126329), 64636, 48931⟩)⟩ .empty) ⟨16, 521205, (some ⟨(-210421), (-158990), 80744, 77956⟩)⟩ (.node .empty ⟨21, 529086, (some ⟨(-213587), (-194781), 87783, 101740⟩)⟩ .empty))
private theorem g3rrll_ok : g3rrll.pass checker3 = true := by decide +kernel
def g3rrlr : Staircase := (.node (.node (.node .empty ⟨29, 546639, (some ⟨(-205340), (-249276), 81435, 123666⟩)⟩ .empty) ⟨32, 555925, (some ⟨(-204592), (-285148), 82506, 142746⟩)⟩ .empty) ⟨34, 562038, (some ⟨(-202806), (-318023), 82179, 159646⟩)⟩ (.node .empty ⟨36, 570703, (some ⟨(-193037), (-339839), 72627, 162393⟩)⟩ .empty))
private theorem g3rrlr_ok : g3rrlr.pass checker3 = true := by decide +kernel
def g3rrl : Staircase := .node g3rrll ⟨25, 538170, (some ⟨(-214681), (-223086), 90778, 118142⟩)⟩ g3rrlr
private theorem g3rrl_point : checker3 ⟨25, 538170, (some ⟨(-214681), (-223086), 90778, 118142⟩)⟩ = true := by decide +kernel
private theorem g3rrl_ok : g3rrl.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rrl_point,g3rrll_ok⟩,g3rrlr_ok⟩
def g3rrr : Staircase := (.node (.node (.node (.node .empty ⟨40, 591306, (some ⟨(-169277), (-386903), 53649, 170423⟩)⟩ .empty) ⟨42, 605476, (some ⟨(-152812), (-405502), 42386, 171081⟩)⟩ .empty) ⟨43, 613451, (some ⟨(-137498), (-408354), 32622, 167735⟩)⟩ (.node .empty ⟨44, 622490, (some ⟨(-124378), (-404587), 24528, 160172⟩)⟩ .empty)) ⟨45, 633566, (some ⟨(-103448), (-372513), 12386, 136042⟩)⟩ (.node (.node .empty ⟨46, 643359, (some ⟨(-79957), (-322828), 951, 104412⟩)⟩ .empty) ⟨47, 651269, (some ⟨(-75693), (-316058), 0, 97064⟩)⟩ (.node .empty ⟨49, 659504, (some ⟨(-21557), (-94670), 0, 0⟩)⟩ .empty)))
private theorem g3rrr_ok : g3rrr.pass checker3 = true := by decide +kernel
def g3rr : Staircase := .node g3rrl ⟨38, 580471, (some ⟨(-182088), (-363312), 63297, 166375⟩)⟩ g3rrr
private theorem g3rr_point : checker3 ⟨38, 580471, (some ⟨(-182088), (-363312), 63297, 166375⟩)⟩ = true := by decide +kernel
private theorem g3rr_ok : g3rr.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3rr_point,g3rrl_ok⟩,g3rrr_ok⟩
def g3r : Staircase := .node g3rl ⟨9, 502220, (some ⟨(-179524), (-93972), 25455, 0⟩)⟩ g3rr
private theorem g3r_point : checker3 ⟨9, 502220, (some ⟨(-179524), (-93972), 25455, 0⟩)⟩ = true := by decide +kernel
private theorem g3r_ok : g3r.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3r_point,g3rl_ok⟩,g3rr_ok⟩
def g3 : Staircase := .node g3l ⟨(-23), 216489, (some ⟨(-304735), (-273779), 116601, 169195⟩)⟩ g3r
private theorem g3_point : checker3 ⟨(-23), 216489, (some ⟨(-304735), (-273779), 116601, 169195⟩)⟩ = true := by decide +kernel
private theorem g3_ok : g3.pass checker3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g3_point,g3l_ok⟩,g3r_ok⟩
theorem check3 : g3.pass checker3 = true := g3_ok
def upper3 (h : ℤ) := g3.lookup h (cap 3 c box.rLo)
def checker4 := pointPass box upper3 3 8 c d
def g4ll : Staircase := (.node (.node (.node .empty ⟨(-73), (-29069), (some ⟨(-122571), (-9680), 25155, (-9619)⟩)⟩ .empty) ⟨(-58), 27136, (some ⟨(-179278), (-129481), 56900, 66323⟩)⟩ (.node .empty ⟨(-49), 59063, (some ⟨(-177795), (-189820), 51869, 104420⟩)⟩ .empty)) ⟨(-44), 87535, (some ⟨(-148909), (-187428), 17621, 92169⟩)⟩ (.node (.node .empty ⟨(-40), 126479, (some ⟨(-140422), (-229067), 0, 113241⟩)⟩ .empty) ⟨(-37), 147533, (some ⟨(-158801), (-56232), 0, 0⟩)⟩ (.node .empty ⟨(-34), 169655, (some ⟨(-163070), (-57239), 0, 0⟩)⟩ .empty)))
private theorem g4ll_ok : g4ll.pass checker4 = true := by decide +kernel
def g4lr : Staircase := (.node (.node (.node .empty ⟨(-30), 201331, (some ⟨(-169003), (-25621), 0, (-23585)⟩)⟩ .empty) ⟨(-28), 208610, (some ⟨(-176471), (-6915), 6907, (-33486)⟩)⟩ (.node .empty ⟨(-27), 215225, (some ⟨(-183449), (-15511), 14201, (-25476)⟩)⟩ .empty)) ⟨(-26), 221544, (some ⟨(-186269), (-18402), 17804, (-21632)⟩)⟩ (.node (.node .empty ⟨(-25), 227615, (some ⟨(-191540), (-23786), 24293, (-14694)⟩)⟩ .empty) ⟨(-23), 239867, (some ⟨(-202123), (-36361), 35835, (-1782)⟩)⟩ .empty))
private theorem g4lr_ok : g4lr.pass checker4 = true := by decide +kernel
def g4l : Staircase := .node g4ll ⟨(-32), 182533, (some ⟨(-166266), (-49602), 0, (-6471)⟩)⟩ g4lr
private theorem g4l_point : checker4 ⟨(-32), 182533, (some ⟨(-166266), (-49602), 0, (-6471)⟩)⟩ = true := by decide +kernel
private theorem g4l_ok : g4l.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4l_point,g4ll_ok⟩,g4lr_ok⟩
def g4rl : Staircase := (.node (.node (.node .empty ⟨(-19), 261784, (some ⟨(-203984), (-46524), 34939, 0⟩)⟩ .empty) ⟨(-17), 272987, (some ⟨(-203265), (-52493), 33060, 0⟩)⟩ (.node .empty ⟨(-14), 287474, (some ⟨(-237664), (-132940), 73651, 65391⟩)⟩ .empty)) ⟨(-9), 304256, (some ⟨(-252258), (-190478), 91393, 106187⟩)⟩ (.node (.node .empty ⟨(-3), 326744, (some ⟨(-246875), (-220581), 87095, 121913⟩)⟩ .empty) ⟨2, 354372, (some ⟨(-229202), (-280580), 66611, 142583⟩)⟩ (.node .empty ⟨6, 390213, (some ⟨(-213404), (-353117), 49123, 172036⟩)⟩ .empty)))
private theorem g4rl_ok : g4rl.pass checker4 = true := by decide +kernel
def g4rr : Staircase := (.node (.node (.node .empty ⟨12, 450815, (some ⟨(-151342), (-275226), 0, 97874⟩)⟩ .empty) ⟨15, 470855, (some ⟨(-137791), (-108085), 0, 192⟩)⟩ (.node .empty ⟨18, 489502, (some ⟨(-128019), (-91108), 0, (-10622)⟩)⟩ .empty)) ⟨22, 503287, (some ⟨(-126223), (-69195), 16988, (-11626)⟩)⟩ (.node (.node .empty ⟨32, 538509, (some ⟨(-116750), (-81471), 37547, 14674⟩)⟩ .empty) ⟨41, 552076, (some ⟨(-117844), (-116583), 46235, 40090⟩)⟩ .empty))
private theorem g4rr_ok : g4rr.pass checker4 = true := by decide +kernel
def g4r : Staircase := .node g4rl ⟨9, 418770, (some ⟨(-178801), (-344211), 19599, 150311⟩)⟩ g4rr
private theorem g4r_point : checker4 ⟨9, 418770, (some ⟨(-178801), (-344211), 19599, 150311⟩)⟩ = true := by decide +kernel
private theorem g4r_ok : g4r.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4r_point,g4rl_ok⟩,g4rr_ok⟩
def g4 : Staircase := .node g4l ⟨(-21), 250638, (some ⟨(-204033), (-44673), 35385, 0⟩)⟩ g4r
private theorem g4_point : checker4 ⟨(-21), 250638, (some ⟨(-204033), (-44673), 35385, 0⟩)⟩ = true := by decide +kernel
private theorem g4_ok : g4.pass checker4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g4_point,g4l_ok⟩,g4r_ok⟩
theorem check4 : g4.pass checker4 = true := g4_ok
end Sharp.SmallMoments.Data.Box010
