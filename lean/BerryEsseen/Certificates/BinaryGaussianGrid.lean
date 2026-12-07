module

public import BerryEsseen.Analysis.GaussianTailBounds
public import BerryEsseen.Analysis.GaussianPhase

/-! # A lower normal-CDF envelope for the finite binomial comparison

On the mesh j/32 from −2 to 2, each integer in the table is a lower bound
in units of 2⁻²⁰, verified against the alternating integrated exponential
series. Between anchors the CDF can fall by at most (2/5) times the distance.
The estimate is valid at every real argument, including outside the mesh. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace BerryEsseen.BinaryGrid

/-- Common unit for the score, the Gaussian anchors and the square-root brackets. -/
def unit : ℕ := 1048576

def anchorData : Array Nat := #[
  23853, 25679, 27620, 29683, 31872, 34193, 36652, 39254, 42004, 44910,
  47976, 51207, 54611, 58191, 61955, 65906, 70052, 74396, 78945, 83702,
  88673, 93862, 99274, 104913, 110781, 116884, 123223, 129802, 136623, 143688,
  150999, 158557, 166362, 174414, 182715, 191262, 200054, 209090, 218368, 227884,
  237636, 247618, 257827, 268258, 278906, 289763, 300823, 312080, 323525, 335150,
  346946, 358906, 371017, 383272, 395659, 408167, 420786, 433504, 446309, 459190,
  472133, 485127, 498159, 511217, 524288, 537358, 550416, 563448, 576442, 589385,
  602266, 615071, 627789, 640408, 652916, 665303, 677558, 689669, 701629, 713425,
  725050, 736495, 747752, 758812, 769669, 780317, 790748, 800957, 810939, 820691,
  830207, 839485, 848521, 857313, 865860, 874161, 882213, 890018, 897576, 904887,
  911952, 918773, 925352, 931691, 937794, 943662, 949301, 954713, 959902, 964873,
  969630, 974179, 978523, 982668, 986620, 990384, 993964, 997367, 1000599, 1003665,
  1006570, 1009320, 1011922, 1014380, 1016700, 1018888, 1020949, 1022888, 1024711]

def anchor (j : ℕ) : ℤ := (j:ℤ)*32768 - 2097152

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem anchors_checked : ∀ j : Fin 129,
    (anchorData[j.val]! : ℚ) / 1048576 ≤ gaussianCDFRatLower 5 (((j.val:ℚ)-64)/32) := by
  decide +kernel

private theorem anchor_lower (j : ℕ) (hj : j ≤ 128) :
    (anchorData[j]! : ℝ) / unit ≤ gaussianCDF ((anchor j : ℝ)/unit) := by
  have h := anchors_checked ⟨j,by omega⟩
  have he := (Rat.cast_le (K := ℝ)).mpr h
  have hCDF := gaussianCDFRatLower_le 5 (((j:ℚ)-64)/32)
  dsimp only at he
  push_cast at he hCDF
  have ht : ((anchor j : ℤ) : ℝ)/unit = ((j:ℝ)-64)/32 := by
    unfold anchor unit; push_cast; ring
  rw [ht]
  exact he.trans hCDF

private theorem cdf_drop (a x : ℝ) : gaussianCDF a - (2/5)*max 0 (a-x) ≤ gaussianCDF x := by
  rcases le_total a x with h | h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,sub_zero]; exact gaussianCDF_mono h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have hsub := gaussianCDF_sub_eq_integral x a
    have hm := intervalIntegral.integral_mono_on h
      (show IntervalIntegrable (gaussianPDFReal 0 1) volume x a from
        (show Continuous (gaussianPDFReal 0 1) by unfold gaussianPDFReal; fun_prop).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (2/5:ℝ)))
      (fun t _ => (gaussianPDFReal_bounds_of_abs_le (le_refl |t|)).2.trans gaussianPDFReal_zero_lt_two_fifths.le)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hm
    linarith only [hsub,hm]

def anchorIndex (z : ℤ) : ℕ :=
  min 128 ((z + 2097152 + 32767).toNat / 32768)

/-- The two-term integrated Gaussian expansion on the positive half-line and
the three-term expansion on the negative half-line, rounded toward −∞. The
two integer coefficients enclose the standard Gaussian density at zero. -/
def centralPhiTicks (z : ℤ) : ℕ :=
  let Q : ℤ := unit
  let t := if 0 ≤ z then
    398942280401*(6*Q^2*z-z^3)/(6000000000000*Q^2)
  else
    398942280402*(120*Q^4*z-20*Q^2*z^3+3*z^5)/(120000000000000*Q^4)
  (524288+t).toNat

private theorem cast_int_div_le (a b : ℤ) (hb : 0 < b) :
    ((a/b : ℤ) : ℚ) ≤ (a:ℚ)/(b:ℚ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem centralPhiTicks_sound (z : ℤ) :
    (centralPhiTicks z : ℝ)/unit ≤ gaussianCDF ((z:ℝ)/unit) := by
  let a : ℚ := (z:ℚ)/1048576
  have hu : (0:ℚ) < 1048576 := by norm_num
  by_cases hzero : centralPhiTicks z = 0
  · simpa only [hzero,Nat.cast_zero,zero_div] using gaussianCDF_nonneg ((z:ℝ)/unit)
  have hc : (centralPhiTicks z : ℚ)/1048576 ≤ gaussianCDFRatLower 1 a := by
    by_cases hz : 0 ≤ z
    · have ha : 0 ≤ a := div_nonneg (by exact_mod_cast hz) hu.le
      let t : ℤ := 398942280401*(6*1048576^2*z-z^3)/(6000000000000*1048576^2)
      have ht := cast_int_div_le (398942280401*(6*1048576^2*z-z^3)) (6000000000000*1048576^2) (by norm_num)
      change (t:ℚ) ≤ _ at ht
      have heq : (centralPhiTicks z:ℚ) = ((524288+t).toNat:ℚ) := by simp only [centralPhiTicks,unit,hz,ite_true]; rfl
      rw [heq]
      by_cases h0 : 0 ≤ 524288+t
      · have her : ((524288+t).toNat:ℚ) = 524288+(t:ℚ) := by exact_mod_cast Int.toNat_of_nonneg h0
        rw [her]
        unfold gaussianCDFRatLower
        rw [ite_eq_left ha]
        apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num [phi0RatLo])) _)
        norm_num [gaussHalfIntRat,Finset.sum_range_succ,Nat.factorial,phi0RatLo,a] at ht ⊢
        linarith only [ht]
      · exfalso
        apply hzero
        have h := Int.toNat_eq_zero.mpr (show 524288+t ≤ 0 by omega)
        exact_mod_cast (show (centralPhiTicks z:ℚ) = 0 by simpa only [h,Nat.cast_zero] using heq)
    · have ha : ¬ 0 ≤ a := not_le.mpr (div_neg_of_neg_of_pos (by exact_mod_cast lt_of_not_ge hz) hu)
      let t : ℤ := 398942280402*(120*1048576^4*z-20*1048576^2*z^3+3*z^5)/(120000000000000*1048576^4)
      have ht := cast_int_div_le (398942280402*(120*1048576^4*z-20*1048576^2*z^3+3*z^5))
        (120000000000000*1048576^4) (by norm_num)
      change (t:ℚ) ≤ _ at ht
      have heq : (centralPhiTicks z:ℚ) = ((524288+t).toNat:ℚ) := by simp only [centralPhiTicks,unit,hz,ite_false]; rfl
      rw [heq]
      by_cases h0 : 0 ≤ 524288+t
      · have her : ((524288+t).toNat:ℚ) = 524288+(t:ℚ) := by exact_mod_cast Int.toNat_of_nonneg h0
        rw [her]
        norm_num [gaussianCDFRatLower,ha,gaussHalfIntRat,Finset.sum_range_succ,Nat.factorial,phi0RatHi,a] at ht ⊢
        linarith only [ht]
      · exfalso
        apply hzero
        have h := Int.toNat_eq_zero.mpr (show 524288+t ≤ 0 by omega)
        exact_mod_cast (show (centralPhiTicks z:ℚ) = 0 by simpa only [h,Nat.cast_zero] using heq)
  have hR := (Rat.cast_le (K := ℝ)).mpr hc
  have hCDF := gaussianCDFRatLower_le 1 a
  push_cast [a] at hR hCDF
  exact hR.trans hCDF

/-- A downward fixed-point CDF evaluation at z/2²⁰. -/
def meshPhiLower (z : ℤ) : ℕ :=
  let j := anchorIndex z
  anchorData[j]! - (2*(anchor j-z).toNat+4)/5

private theorem meshPhiLower_sound (z : ℤ) {x : ℝ} (hx : (z:ℝ)/unit ≤ x) :
    (meshPhiLower z : ℝ)/unit ≤ gaussianCDF x := by
  let j := anchorIndex z
  have hj : j ≤ 128 := min_le_left _ _
  let b := anchorData[j]!
  let t := (anchor j-z).toNat
  let l := (2*t+4)/5
  change ((b-l : ℕ):ℝ)/unit ≤ _
  by_cases h : l ≤ b
  · rw [Nat.cast_sub h]
    have hl : 2*t ≤ 5*l := by dsimp [l]; omega
    have hR : 2*(t:ℝ) ≤ 5*l := by exact_mod_cast hl
    have ht : max 0 ((anchor j : ℝ)/unit-(z:ℝ)/unit) = (t:ℝ)/unit := by
      have hu : (0:ℝ) < unit := by norm_num [unit]
      by_cases hz : z ≤ anchor j
      · have hnat : (t:ℤ) = anchor j - z := Int.toNat_of_nonneg (sub_nonneg.mpr hz)
        have hr : (t:ℝ) = (anchor j:ℝ)-z := by exact_mod_cast hnat
        have hzR : (z:ℝ) ≤ anchor j := by exact_mod_cast hz
        rw [max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_right hzR hu.le)), hr, sub_div]
      · have ht0 : t = 0 := Int.toNat_eq_zero.mpr (by omega)
        have hzR : (anchor j:ℝ) ≤ z := by exact_mod_cast (le_of_not_ge hz)
        rw [max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_right hzR hu.le)), ht0, Nat.cast_zero, zero_div]
    have hc := cdf_drop ((anchor j:ℝ)/unit) ((z:ℝ)/unit)
    rw [ht] at hc
    have ha := anchor_lower j hj
    change (b:ℝ)/unit ≤ _ at ha
    apply le_trans _ (gaussianCDF_mono hx)
    have hu : (0:ℝ) < unit := by norm_num [unit]
    have hd : (2/5:ℝ)*((t:ℝ)/unit) ≤ (l:ℝ)/unit := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hR]) hu.le
    rw [sub_div]
    linarith only [ha,hc,hd]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div]
    exact gaussianCDF_nonneg _

/-- Use the integrated Gaussian series in the central band, retaining the
mesh bound when it is stronger. -/
def phiLower (z : ℤ) : ℕ :=
  if z.natAbs ≤ unit/2 then max (meshPhiLower z) (centralPhiTicks z) else meshPhiLower z

theorem phiLower_sound (z : ℤ) {x : ℝ} (hx : (z:ℝ)/unit ≤ x) :
    (phiLower z : ℝ)/unit ≤ gaussianCDF x := by
  unfold phiLower
  split_ifs
  · rcases le_total (centralPhiTicks z) (meshPhiLower z) with h | h
    · rw [max_eq_left h]; exact meshPhiLower_sound z hx
    · rw [max_eq_right h]; exact (centralPhiTicks_sound z).trans (gaussianCDF_mono hx)
  · exact meshPhiLower_sound z hx

end BerryEsseen.BinaryGrid
