module

public import integration.FixedIndexCorners
public import Sharp.ConservationChecks

/-! At a score–moment corner, the two signs of the raw threshold
give two distinct quadratics in its magnitude. Keep the signs on the
linear term, since changing a signed coefficient into an absolute
bound would not reproduce the original conservation calculation. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory ProbabilityTheory Set
namespace Sharp.ConservationBudget

def densityBand (factor : ℚ) : RationalRange := ⟨(997/2500)*factor,2/5⟩

theorem density_band_at {n : ℕ} (hn : 0 < n) {H : ℝ} {factor : ℚ}
    (lower : (factor:ℝ) ≤ Real.exp (-(H^2/(2*n)))) :
    (densityBand factor).Contains (gaussianPDFReal 0 1 (H/Real.sqrt n)) := by
  obtain ⟨lo,hi⟩ := FixedIndex.density_at_zero
  rw [gaussianPDFReal_normalized_threshold n hn]
  have e : Real.exp (-(H^2/(2*n))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  dsimp only [densityBand,RationalRange.Contains]
  push_cast
  constructor
  · exact (mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ) ≤ 997/2500)).trans
      (mul_le_mul_of_nonneg_right lo (Real.exp_pos _).le)
  · simpa only [mul_one] using mul_le_mul hi e (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 2/5)

def lowerProduct (density : RationalRange) (z : ℚ) : ℚ :=
  min (density.lo*z) (density.hi*z)

def upperProduct (density : RationalRange) (z : ℚ) : ℚ :=
  max (density.lo*z) (density.hi*z)

private theorem product_at {φ : ℝ} {density : RationalRange} (h : density.Contains φ) (z : ℚ) :
    (lowerProduct density z:ℝ) ≤ φ*(z:ℝ) ∧ φ*(z:ℝ) ≤ (upperProduct density z:ℝ) := by
  dsimp only [lowerProduct,upperProduct]; push_cast
  rcases le_total (0:ℝ) (z:ℝ) with hz|hz
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right h.1 hz),
      (mul_le_mul_of_nonneg_right h.2 hz).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right h.2 hz),
      (mul_le_mul_of_nonpos_right h.1 hz).trans (le_max_left ..)⟩

def cornerQuadratic (negative : Bool) (c r β offset slope correction : ℚ)
    (linear density omega skew : RationalRange) : ThresholdQuadratic :=
  let signed := if negative then -(c*linear.lo+lowerProduct density omega.lo)
    else c*linear.hi+upperProduct density omega.hi
  ⟨offset+c*ContactCubic.price r β, signed+slope, c*r+lowerProduct density skew.lo/2+correction/2⟩

theorem corner_quadratic_at (n : ℕ) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {H : ℝ} {c r β offset slope correction : ℚ}
    {linear density omega skew : RationalRange} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (beta : |signedSecondMoment P| ≤ (β:ℝ))
    (hk : linear.Contains (k1Moment P)) (hω : omega.Contains (supportGapOmega P))
    (hγ : skew.Contains (thirdSignedMoment P))
    (hφ : density.Contains (gaussianPDFReal 0 1 (H/Real.sqrt n)))
    (fourier : |fourierRemainderE P n H| ≤ (offset:ℝ)+(slope:ℝ)*|H|) :
    let q := cornerQuadratic (decide (H < 0)) c r β offset slope correction linear density omega skew
    atMomentAt n P H c r-H^2*(correction:ℝ)/2 ≤ q.value |H| := by
  let φ := gaussianPDFReal 0 1 (H/Real.sqrt n)
  have φ₀ : 0 ≤ φ := gaussianPDFReal_nonneg ..
  have c₀ : (0:ℝ) ≤ c := by exact_mod_cast hc
  have β₀ : 0 ≤ β := by exact_mod_cast (abs_nonneg _).trans beta
  have payoff := mul_le_mul_of_nonneg_left (RoundedSupport.payoff_price law compact hr β₀ beta) c₀
  have err := (le_abs_self _).trans fourier
  have lower := add_le_add (mul_le_mul_of_nonneg_left hk.1 c₀)
    ((product_at hφ omega.lo).1.trans (mul_le_mul_of_nonneg_left hω.1 φ₀))
  have upper := add_le_add (mul_le_mul_of_nonneg_left hk.2 c₀)
    ((mul_le_mul_of_nonneg_left hω.2 φ₀).trans (product_at hφ omega.hi).2)
  dsimp only [φ] at upper
  have curve := (product_at hφ skew.lo).1.trans (mul_le_mul_of_nonneg_left hγ.1 φ₀)
  have charge := mul_le_mul_of_nonneg_left curve (sq_nonneg H)
  dsimp only [atMomentAt,ThresholdQuadratic.value,cornerQuadratic]
  by_cases neg : H < 0
  · simp only [decide_eq_true neg,ite_true,abs_of_neg neg,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,
      Rat.cast_div,Rat.cast_ofNat]
    rw [abs_of_neg neg] at err
    linarith only [payoff,err,charge,mul_le_mul_of_nonpos_left lower neg.le]
  · have pos := le_of_not_gt neg
    simp only [decide_eq_false neg,Bool.false_eq_true,ite_false,abs_of_nonneg pos,Rat.cast_add,
      Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
    rw [abs_of_nonneg pos] at err
    linarith only [payoff,err,charge,mul_le_mul_of_nonneg_left upper pos]

private theorem endpoint {x : ℝ} {a : RationalRange} (h : x = (a.lo:ℝ) ∨ x = (a.hi:ℝ)) :
    ∃ t : ℚ, (t = a.lo ∨ t = a.hi) ∧ x = (t:ℝ) := by
  rcases h with low|high
  · exact ⟨_,Or.inl rfl,low⟩
  · exact ⟨_,Or.inr rfl,high⟩

theorem first_quadratic_at {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ} (first : FixedIndex.FirstViolation n P H)
    {scores moments linear omega skew : RationalRange} {β offset slope : ℚ}
    (score : scores.Contains (optimalConstant n)) (cs : 0 ≤ scores.lo)
    (rho : moments.Contains (thirdAbsoluteMoment P)) (rs : 0 ≤ moments.lo)
    (beta : |signedSecondMoment P| ≤ (β:ℝ))
    (hk : linear.Contains (k1Moment P)) (hω : omega.Contains (supportGapOmega P))
    (hγ : skew.Contains (thirdSignedMoment P))
    (fourier : |fourierRemainderE P n H| ≤ (offset:ℝ)+(slope:ℝ)*|H|) :
    ∃ c r : ℚ, (c=scores.lo ∨ c=scores.hi) ∧ (r=moments.lo ∨ r=moments.hi) ∧
      conservationRemainder P n H (optimalConstant n) ≤
        (cornerQuadratic (decide (H<0)) c r β offset slope 0 linear (densityBand 0) omega skew).value |H| := by
  obtain ⟨C,R,hC,hR,dom⟩ := exists_corner_at n (H:=H) (d:=0) (eta:=0) (weight:=0)
    first.law first.compact score rho (by norm_num) le_rfl
  obtain ⟨c,hc,rfl⟩ := endpoint (a:=scores) hC
  obtain ⟨r,hr,rfl⟩ := endpoint (a:=moments) hR
  have nonneg {q : RationalRange} {x : ℝ} {t : ℚ} (h : q.Contains x)
      (lo : 0 ≤ q.lo) (side : t=q.lo ∨ t=q.hi) : 0 ≤ t := by
    rcases side with rfl|rfl
    · exact lo
    · exact lo.trans (by exact_mod_cast h.1.trans h.2)
  have density := density_band_at hn (H:=H) (factor:=0) (by rw [Rat.cast_zero]; exact (Real.exp_pos _).le)
  have estimate := corner_quadratic_at n (H:=H) (correction:=0) first.law first.compact
    (nonneg score cs hc) (nonneg rho rs hr) beta hk hω hγ density fourier
  simp only [zero_mul,sub_zero] at dom
  exact ⟨c,r,hc,hr,dom.trans (by simpa only [Rat.cast_zero,mul_zero,zero_div,sub_zero] using estimate)⟩

def checkRectangle (scores moments : RationalRange) (ok : ℚ → ℚ → Bool → Bool) : Bool :=
  [scores.lo,scores.hi].all fun c =>
    [moments.lo,moments.hi].all fun r => ok c r true && ok c r false

theorem rectangle_at {scores moments : RationalRange} {ok : ℚ → ℚ → Bool → Bool}
    (h : checkRectangle scores moments ok) {c r : ℚ}
    (hc : c=scores.lo ∨ c=scores.hi) (hr : r=moments.lo ∨ r=moments.hi) (neg : Bool) :
    ok c r neg := by
  have ch : c ∈ [scores.lo,scores.hi] := by simpa using hc
  have rh : r ∈ [moments.lo,moments.hi] := by simpa using hr
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h c ch) r rh)
  cases neg <;> assumption

theorem first_checked_bounds_at {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ} (first : FixedIndex.FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {scores moments linear omega skew : RationalRange}
    {β offset slope : ℚ} (score : scores.Contains (optimalConstant n)) (cs : 0 ≤ scores.lo)
    (rho : moments.Contains (thirdAbsoluteMoment P)) (rs : 0 ≤ moments.lo)
    (beta : |signedSecondMoment P| ≤ (β:ℝ))
    (hk : linear.Contains (k1Moment P)) (hω : omega.Contains (supportGapOmega P))
    (hγ : skew.Contains (thirdSignedMoment P))
    (fourier : |fourierRemainderE P n H| ≤ (offset:ℝ)+(slope:ℝ)*|H|) {b : Bounds}
    (check : checkRectangle scores moments (fun c r neg => b.checkFirstAt n moments.lo neg
      (cornerQuadratic neg c r β offset slope 0 linear (densityBand 0) omega skew))) :
    b.Contains (supportGapDefect P) H := by
  obtain ⟨c,r,hc,hr,dom⟩ := first_quadratic_at hn first score cs rho rs beta hk hω hγ fourier
  exact b.first_at (first.conservation hn bad) rs rho.1 dom (rectangle_at check hc hr _)

theorem next_checked_bounds_at {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FixedIndex.FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {scores moments linear omega skew : RationalRange}
    {β offset slope : ℚ} (score : scores.Contains (optimalConstant n)) (cs : 0 ≤ scores.lo)
    (rho : moments.Contains (thirdAbsoluteMoment P)) (rs : 0 ≤ moments.lo)
    (beta : |signedSecondMoment P| ≤ (β:ℝ))
    (hk : linear.Contains (k1Moment P)) (hω : omega.Contains (supportGapOmega P))
    (hγ : skew.Contains (thirdSignedMoment P))
    (fourier : |fourierRemainderE P n H| ≤ (offset:ℝ)+(slope:ℝ)*|H|) {previous b : Bounds}
    (old : previous.Contains (supportGapDefect P) H)
    (check : checkRectangle scores moments (fun c r neg => b.checkNextAt n previous neg
      (cornerQuadratic neg c r β offset slope (previous.correctionAt n r) linear (densityBand (previous.factorAt n)) omega skew))) :
    b.Contains (supportGapDefect P) H := by
  have radius := previous.abs_le old
  obtain ⟨C,R,hC,hR,dom⟩ := refined_corner_at hn f bad score rho radius old.1
  obtain ⟨c,hc,rfl⟩ := endpoint (a:=scores) hC
  obtain ⟨r,hr,rfl⟩ := endpoint (a:=moments) hR
  have nonneg {q : RationalRange} {x : ℝ} {t : ℚ} (h : q.Contains x)
      (lo : 0 ≤ q.lo) (side : t=q.lo ∨ t=q.hi) : 0 ≤ t := by
    rcases side with rfl|rfl
    · exact lo
    · exact lo.trans (by exact_mod_cast h.1.trans h.2)
  have density := density_band_at hn ((previous.factorAt_cast n).le.trans (density_floor_at (Nat.cast_pos.mpr hn) radius).2)
  have estimate := corner_quadratic_at n (H:=H) (correction:=previous.correctionAt n r) f.law f.compact
    (nonneg score cs hc) (nonneg rho rs hr) beta hk hω hγ density fourier
  apply b.next_at hn old f.law.supportGapDefect_nonneg _ (rectangle_at check hc hr _)
  apply dom.trans (_root_.le_trans _ estimate)
  rw [previous.correctionAt_cast n,previous.factorAt_cast n]; linarith

end Sharp.ConservationBudget
