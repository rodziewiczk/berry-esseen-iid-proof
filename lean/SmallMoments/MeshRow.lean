module

public import SmallMoments.Rays

/-! Reflection from the integer tests to the CDF after one more draw. -/

@[expose] public section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

structure Heights where
  left : ℤ
  right : ℤ
  interior : ℤ → ℤ

/-- All arithmetic in this test is integral, including the two unbounded rays. -/
def rowPass (w : Witness) (box : Box) (c d u : ℤ) (fuel : ℕ) (H : Heights) : Bool :=
  let due (v : ℤ) := (v-u)*momentUnit+w.payment box
  let required i := 3*d^3*due (H.interior i)
  w.rayPass c false (due H.left) && w.rayPass c true (due H.right) &&
    (w.side c d false).covers momentUnit required fuel (-4*d) 0 &&
    (w.side c d true).covers momentUnit required fuel 0 (4*d)

theorem covered_row_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (box : Box)
    (hg : (∫ x : ℝ, x^3 ∂(P : Measure ℝ)) ∈ Set.Icc (momentUnits box.gLo) (momentUnits box.gHi))
    (hr : thirdAbsoluteMoment P ∈ Set.Icc (momentUnits box.rLo) (momentUnits box.rHi))
    (w : Witness) {c d u : ℤ} (hd : 0 < d) {m fuel : ℕ} {t : ℝ} (H : Heights)
    {region : Set ℝ} (support : ∀ᵐ x ∂(P : Measure ℝ), x ∈ region)
    (edge : ∀ x ∈ region, ∀ side : Bool, (if side then 4 ≤ x else x ≤ -4) →
      let v := if side then H.right else H.left
      chargedCDF P (cdfUnits c) m (t-x) ≤ cdfUnits v ∧
      (((v-u)*momentUnit+w.payment box : ℤ):ℝ) ≤
        8000000000*(w.realCoeffs.value x + cdfUnits c*|x|^3))
    (interior : ∀ i : ℤ, -4*d ≤ i → i < 4*d → ∀ x : ℝ, i < d*x →
      chargedCDF P (cdfUnits c) m (t-x) ≤ cdfUnits (H.interior i))
    (sides : ∀ side : Bool, (w.side c d side).covers momentUnit
      (fun i => 3*d^3*((H.interior i-u)*momentUnit+w.payment box)) fuel
      (if side then 0 else -4*d) (if side then 4*d else 0) = true) :
    chargedCDF P (cdfUnits c) (m+1) t ≤ cdfUnits u := by
  let due (v : ℤ) := (v-u)*momentUnit+w.payment box
  let required i := 3*d^3*due (H.interior i)
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  apply of_ae_price hP hg hr w.realCoeffs
  filter_upwards [support] with x hx
  let actual := w.realCoeffs.value x + cdfUnits c*|x|^3
  have paid (v : ℤ) (h : chargedCDF P (cdfUnits c) m (t-x) ≤ cdfUnits v)
      (hp : (due v:ℝ) ≤ 8000000000*actual) :
      chargedCDF P (cdfUnits c) m (t-x)-actual +
        w.realCoeffs.cost (momentUnits box.gLo) (momentUnits box.gHi)
          (momentUnits box.rLo) (momentUnits box.rHi) ≤ cdfUnits u := by
    simp only [due,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at hp
    rw [Witness.cost_units]
    unfold cdfUnits at h ⊢
    linarith
  by_cases hL : x ≤ -4
  · exact paid H.left (edge x hx false hL).1 (edge x hx false hL).2
  by_cases hR : 4 ≤ x
  · exact paid H.right (edge x hx true hR).1 (edge x hx true hR).2
  have paySide (side : Bool) (l r : ℤ)
      (inside : (d:ℝ)*x ∈ Set.Ioc (l:ℝ) r) (lo : -4*d ≤ l) (hi : r ≤ 4*d)
      (pass : (w.side c d side).covers momentUnit required fuel l r = true)
      (id : (w.side c d side).eval (d*x) = 800000*(d:ℝ)^3*actual) :
      ∃ v, chargedCDF P (cdfUnits c) m (t-x) ≤ cdfUnits v ∧
        (due v:ℝ) ≤ 8000000000*actual := by
    obtain ⟨i,hli,hir,hix,pr⟩ := (w.side c d side).covers_sound (scale:=momentUnit)
      (by decide) required fuel inside pass
    refine ⟨H.interior i,interior i (lo.trans hli) (hir.trans_le hi) x hix,?_⟩
    rw [id] at pr
    have mulpos : (0:ℝ) < 3*(d:ℝ)^3 := by positivity
    apply (mul_le_mul_iff_right₀ mulpos).mp
    simp only [required,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at pr
    calc
      _ ≤ _ := pr
      _ = _ := by ring
  by_cases sign : x ≤ 0
  · have hin : (d:ℝ)*x ∈ Set.Ioc ((-4*d:ℤ):ℝ) (0:ℝ) := by
      constructor
      · push_cast
        nlinarith [mul_pos hdR (show 0 < x+4 by linarith)]
      · exact mul_nonpos_of_nonneg_of_nonpos hdR.le sign
    obtain ⟨v,h,hp⟩ := paySide false (-4*d) 0 (by simpa using hin) le_rfl (by omega)
      (sides false) (w.side_neg c d sign)
    exact paid v h hp
  · have hin : (d:ℝ)*x ∈ Set.Ioc (0:ℝ) ((4*d:ℤ):ℝ) := by
      constructor
      · exact mul_pos hdR (lt_of_not_ge sign)
      · push_cast
        nlinarith [mul_pos hdR (show 0 < 4-x by linarith)]
    obtain ⟨v,h,hp⟩ := paySide true 0 (4*d) (by simpa using hin) (by omega) le_rfl
      (sides true) (w.side_pos c d (le_of_not_ge sign))
    exact paid v h hp

theorem rowPass_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (box : Box)
    (hg : (∫ x : ℝ, x^3 ∂(P : Measure ℝ)) ∈ Set.Icc (momentUnits box.gLo) (momentUnits box.gHi))
    (hr : thirdAbsoluteMoment P ∈ Set.Icc (momentUnits box.rLo) (momentUnits box.rHi))
    (w : Witness) {c d u : ℤ} (hd : 0 < d) {m fuel : ℕ} {t : ℝ} (H : Heights)
    (left : ∀ x ≤ -4, chargedCDF P (cdfUnits c) m (t-x) ≤ cdfUnits H.left)
    (right : ∀ x ≥ 4, chargedCDF P (cdfUnits c) m (t-x) ≤ cdfUnits H.right)
    (interior : ∀ i : ℤ, -4*d ≤ i → i < 4*d → ∀ x : ℝ, i < d*x →
      chargedCDF P (cdfUnits c) m (t-x) ≤ cdfUnits (H.interior i))
    (checked : rowPass w box c d u fuel H = true) :
    chargedCDF P (cdfUnits c) (m+1) t ≤ cdfUnits u := by
  simp only [rowPass,Bool.and_eq_true] at checked
  refine covered_row_sound hP box hg hr w hd (fuel := fuel) H (region := Set.univ)
    (.of_forall fun _ => trivial) ?_ interior ?_
  · intro x _ side hx
    cases side
    · exact ⟨left x hx,w.ray_sound c false hx checked.1.1.1⟩
    · exact ⟨right x hx,w.ray_sound c true hx checked.1.1.2⟩
  · intro side; cases side
    · exact checked.1.2
    · exact checked.2

end Sharp.SmallMoments
