module

public import SmallMoments.Staircase

/-! Conditioning on a compact support. An endpoint can carry an atom;
its height is the closed CDF of the preceding sum at the translated grid point.
Interior cells use their strict left endpoint as in the unrestricted checker. -/

@[expose] public section
open MeasureTheory BerryEsseen
namespace Sharp.SmallMoments.Compact

abbrev Supported (P : ProbabilityMeasure ℝ) :=
  ∀ᵐ x ∂(P : Measure ℝ), x ∈ Set.Icc (-4 : ℝ) 4

def edgeHeight (prev : ℤ → ℤ) (h d : ℤ) (right : Bool) : ℤ :=
  prev (h - (if right then 4 else -4)*d)

def rowCheck (w : Witness) (box : Box) (prev : ℤ → ℤ) (m fuel : ℕ) (h u c d : ℤ) : Bool :=
  let due (v : ℤ) := (v-u)*momentUnit+w.payment box
  let inner := (heights prev m h d c box.rLo).interior
  [false,true].all fun right =>
    decide (due (edgeHeight prev h d right) ≤ momentUnit*(w.outward c right).value 4) &&
    (w.side c d right).covers momentUnit (fun i => 3*d^3*due (inner i)) fuel
      (if right then 0 else -4*d) (if right then 4*d else 0)

private theorem endpoint_price (w : Witness) (c : ℤ) {price : ℤ} (right : Bool)
    (ok : price ≤ momentUnit*(w.outward c right).value 4) :
    let x : ℝ := if right then 4 else -4
    (price:ℝ) ≤ 8000000000*(w.realCoeffs.value x + cdfUnits c*|x|^3) := by
  have h : (price:ℝ) ≤ 10000*((w.outward c right).value 4 : ℤ) := by exact_mod_cast ok
  cases right <;>
    norm_num [Witness.outward,IntCubic.value,Witness.realCoeffs,Coefficients.value,cdfUnits] at h ⊢ <;>
    linarith only [h]

theorem row_sound {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (support : Supported P)
    (box : Box)
    (hg : (∫ x : ℝ, x^3 ∂(P : Measure ℝ)) ∈ Set.Icc (momentUnits box.gLo) (momentUnits box.gHi))
    (hr : thirdAbsoluteMoment P ∈ Set.Icc (momentUnits box.rLo) (momentUnits box.rHi))
    (w : Witness) (prev : ℤ → ℤ) {c d u h : ℤ} {m fuel : ℕ} (hd : 0 < d)
    (known : ∀ i, chargedCDF P (cdfUnits c) m (threshold i d) ≤ cdfUnits (prev i))
    (pass : rowCheck w box prev m fuel h u c d = true) :
    chargedCDF P (cdfUnits c) (m+1) (threshold h d) ≤ cdfUnits u := by
  let H : Heights := ⟨edgeHeight prev h d false, edgeHeight prev h d true,
    (heights prev m h d c box.rLo).interior⟩
  have checks (s : Bool) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp pass s (by cases s <;> simp))
  refine covered_row_sound law box hg hr w hd (fuel:=fuel) H support ?_
    (fun i _ _ x hx => interior_height (rLo:=box.rLo) prev hd known i x hx) (fun s => (checks s).2)
  intro x hx s hit
  have same : x = (if s then 4 else -4 : ℝ) := by
    cases s <;> simp at hit ⊢
    · exact le_antisymm hit hx.1
    · exact le_antisymm hx.2 hit
  subst x
  have grid : threshold h d - (if s then 4 else -4 : ℝ) =
      threshold (h-(if s then 4 else -4)*d) d := by
    have nonzero : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    cases s <;> simp [threshold] <;> field_simp
  have pp := endpoint_price w c s (of_decide_eq_true (checks s).1)
  rw [grid]
  cases s <;> exact ⟨known _,pp⟩

private theorem zero_below_support {P : ProbabilityMeasure ℝ} (support : Supported P) (m : ℕ)
    {t : ℝ} (ht : t < -4*(m:ℝ)) : rawSumCDF P m t = 0 := by
  induction m generalizing t with
  | zero =>
    have h := zero_draws P 0 t
    have neg : ¬ 0 ≤ t := by simpa using ht.not_ge
    simpa [chargedCDF,neg] using h
  | succ m ih =>
    rw [← integral_rawSumCDF_succ]
    have a : (fun x : ℝ => rawSumCDF P m (t-x)) =ᵐ[(P:Measure ℝ)] fun _ => 0 := by
      filter_upwards [support] with x hx
      apply ih; push_cast at ht; linarith only [ht,hx.1]
    rw [integral_congr_ae a]; simp

/-- Without a witness, use zero below the support, the one-sided variance
bound at negative thresholds, and total probability everywhere else. -/
def elementary (m : ℕ) (c r d h : ℤ) : ℤ :=
  let v := (m:ℤ)*d^2
  let probability := if h < -4*(m:ℤ)*d then 0 else if h < 0 then -((-unit*v)/(v+h^2)) else unit
  probability-((m:ℤ)*c*r/momentUnit)

theorem elementary_sound {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (support : Supported P)
    {m : ℕ} (hm : 0 < m) {d c r : ℤ} (hd : 0 < d) (hc : 0 ≤ c)
    (hr : momentUnits r ≤ thirdAbsoluteMoment P) (i : ℤ) :
    chargedCDF P (cdfUnits c) m (threshold i d) ≤ cdfUnits (elementary m c r d i) := by
  unfold elementary
  dsimp only
  split_ifs with below neg
  · have cut : threshold i d < -4*(m:ℝ) := by
      apply (div_lt_iff₀ (show (0:ℝ) < d by exact_mod_cast hd)).mpr
      exact_mod_cast below
    have pay := paid_charge m hc hr
    rw [chargedCDF,zero_below_support support m cut]
    unfold cdfUnits at pay ⊢
    push_cast; linarith
  · apply cantelli_sound law hm hd hc hr
    apply decide_eq_true; refine ⟨neg,?_⟩
    let v := (m:ℤ)*d^2
    let D := v+i^2
    have pos : 0 < D := by dsimp [D,v]; positivity
    have prob := Int.ediv_mul_le (-unit*v) pos.ne'
    have pay := Int.ediv_mul_le ((m:ℤ)*c*r) (by decide : momentUnit ≠ 0)
    change unit*v*momentUnit ≤ ((-((-unit*v)/D)-((m:ℤ)*c*r/momentUnit))*momentUnit+
      (m:ℤ)*c*r)*D
    nlinarith only [prob,mul_le_mul_of_nonneg_right pay pos.le]
  · exact cap_sound m hc hr _

def heightAt (g : Staircase) (m : ℕ) (c r d i : ℤ) : ℤ :=
  let base := elementary m c r d i
  min (g.lookup i base) base

def pointCheck (box : Box) (prev : ℤ → ℤ) (m fuel : ℕ) (c d : ℤ) (p : Point) : Bool :=
  match p.witness with
  | some w => rowCheck w box prev m fuel p.h p.u c d
  | none => false

theorem join_checks {test : Point → Bool} {left right : Staircase} {p : Point}
    (atPoint : test p = true) (lhs : left.pass test = true) (rhs : right.pass test = true) :
    (Staircase.node left p right).pass test = true := by
  simp only [Staircase.pass,atPoint,lhs,rhs,Bool.and_self]

theorem stage {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (support : Supported P)
    (box : Box)
    (hg : (∫ x : ℝ, x^3 ∂(P : Measure ℝ)) ∈ Set.Icc (momentUnits box.gLo) (momentUnits box.gHi))
    (hr : thirdAbsoluteMoment P ∈ Set.Icc (momentUnits box.rLo) (momentUnits box.rHi))
    (prev : ℤ → ℤ) {c d : ℤ} {m fuel : ℕ} (hd : 0 < d) (hc : 0 ≤ c)
    (known : ∀ i, chargedCDF P (cdfUnits c) m (threshold i d) ≤ cdfUnits (prev i))
    (g : Staircase) (checked : g.pass (pointCheck box prev m fuel c d) = true) (i : ℤ) :
    chargedCDF P (cdfUnits c) (m+1) (threshold i d) ≤ cdfUnits (heightAt g (m+1) c box.rLo d i) := by
  have base := elementary_sound law support (Nat.succ_pos m) hd hc hr.1 i
  have mono : Monotone (fun k : ℤ => chargedCDF P (cdfUnits c) (m+1) (threshold k d)) := by
    intro a b hab; apply charged_mono
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by exact_mod_cast hd.le)
  have nodes := g.all_mono (G:=fun pt => chargedCDF P (cdfUnits c) (m+1) (threshold pt.h d) ≤ cdfUnits pt.u)
    (fun p hit => by
      cases eq : p.witness with
      | none => simp [pointCheck,eq] at hit
      | some w => exact row_sound law support box hg hr w prev hd known (by simpa [pointCheck,eq] using hit))
    (g.pass_all _ checked)
  have row := g.lookup_sound mono nodes i _ base
  unfold heightAt cdfUnits at *
  rw [Int.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 800000)]
  exact le_min row base

end Sharp.SmallMoments.Compact
