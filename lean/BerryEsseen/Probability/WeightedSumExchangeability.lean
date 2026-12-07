module

public import BerryEsseen.Analysis.FourierRemainderDefinitions
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coordinate-weighted expectations for actual iid sums

Permuting coordinates preserves the product of one common marginal and its
sum. Summing the equal coordinate-weighted integrals gives the factor n.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace BerryEsseen

private theorem rawSum_piCongrLeft {n : ℕ} (e : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) :
    rawSum n (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x) = rawSum n x := by
  unfold rawSum
  simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using
    (Equiv.sum_comp e
      (fun i => MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x i)).symm

/-- Every coordinate has the same weighted expectation, even for a payoff
whose sign changes. No atomlessness assumption is used. -/
theorem integral_coordinate_payoff_eq (P : ProbabilityMeasure ℝ) {n : ℕ}
    (i j : Fin n) (f : ℝ → ℝ) :
    (∫ x, x i * f (rawSum n x) ∂Measure.pi (fun _ : Fin n => (P : Measure ℝ))) =
      ∫ x, x j * f (rawSum n x) ∂Measure.pi (fun _ : Fin n => (P : Measure ℝ)) := by
  classical
  let e := Equiv.swap i j
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => (P : Measure ℝ)) e
  have h := hp.integral_comp' (fun x : Fin n → ℝ => x i * f (rawSum n x))
  simp only [rawSum_piCongrLeft] at h
  have he (x : Fin n → ℝ) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e x i = x j := by
    have hij : e j = i := by simp [e]
    rw [← hij, MeasurableEquiv.piCongrLeft_apply_apply]
  simp_rw [he] at h
  exact h.symm

/-- Integrability of one coordinate-weighted payoff propagates to every
coordinate by an actual measure-preserving permutation. -/
theorem integrable_coordinate_payoff_of_one (P : ProbabilityMeasure ℝ) {n : ℕ}
    (i j : Fin n) (f : ℝ → ℝ)
    (hi : Integrable (fun x => x i * f (rawSum n x))
      (Measure.pi (fun _ : Fin n => (P : Measure ℝ)))) :
    Integrable (fun x => x j * f (rawSum n x))
      (Measure.pi (fun _ : Fin n => (P : Measure ℝ))) := by
  classical
  let e := Equiv.swap i j
  have hp := measurePreserving_piCongrLeft (fun _ : Fin n => (P : Measure ℝ)) e
  have h := hp.integrable_comp_of_integrable hi
  apply h.congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp only [Function.comp_def]
    rw [rawSum_piCongrLeft]
    have hij : e j = i := by simp [e]
    rw [← hij, MeasurableEquiv.piCongrLeft_apply_apply]

/-- Averaging the actual coordinate contributions gives one n-th of the
sum-weighted integral. Integrability of all coordinates is derived from one. -/
theorem integral_coordinate_payoff_eq_average (P : ProbabilityMeasure ℝ)
    {n : ℕ} (hn : 0 < n) (i : Fin n) (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun x => x i * f (rawSum n x))
      (Measure.pi (fun _ : Fin n => (P : Measure ℝ)))) :
    (∫ x, x i * f (rawSum n x) ∂Measure.pi (fun _ : Fin n => (P : Measure ℝ))) =
      (∫ s, s * f s ∂rawSumLaw P n) / (n : ℝ) := by
  have hj (j : Fin n) : Integrable (fun x => x j * f (rawSum n x))
      (Measure.pi (fun _ : Fin n => (P : Measure ℝ))) :=
    integrable_coordinate_payoff_of_one P i j f hi
  have hsum := integral_finsetSum Finset.univ (fun j _ => hj j)
  have heq (x : Fin n → ℝ) :
      (∑ j : Fin n, x j * f (rawSum n x)) = rawSum n x * f (rawSum n x) := by
    rw [← Finset.sum_mul]
    rfl
  simp_rw [heq] at hsum
  have hp : (∫ s, s * f s ∂rawSumLaw P n) =
      ∫ x, rawSum n x * f (rawSum n x) ∂Measure.pi (fun _ : Fin n => (P : Measure ℝ)) := by
    exact integral_map (measurable_rawSum n).aemeasurable
      (measurable_id.mul hf).aestronglyMeasurable
  rw [← hp] at hsum
  simp_rw [integral_coordinate_payoff_eq P _ i f] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  apply (eq_div_iff (Nat.cast_pos.mpr hn).ne').2
  linarith

/-- Splitting off one actual iid coordinate and averaging its contribution.
The stated product integrability will be proved for each payoff application. -/
theorem integral_coordinate_payoff_succ (P : ProbabilityMeasure ℝ) (m : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f)
    (hint : Integrable (fun z : ℝ × ℝ => z.1 * f (z.1 + z.2))
      ((P : Measure ℝ).prod (rawSumLaw P m))) :
    (∫ x, ∫ s, x * f (x + s) ∂rawSumLaw P m ∂(P : Measure ℝ)) =
      (∫ s, s * f s ∂rawSumLaw P (m + 1)) / (m + 1 : ℝ) := by
  let πm := Measure.pi (fun _ : Fin m => (P : Measure ℝ))
  let πn := Measure.pi (fun _ : Fin (m+1) => (P : Measure ℝ))
  have hpSum : MeasurePreserving (rawSum m) πm (rawSumLaw P m) :=
    ⟨measurable_rawSum m, rfl⟩
  have hpPair := (MeasurePreserving.id (P : Measure ℝ)).prod hpSum
  have hpCons : MeasurePreserving
      (fun z : ℝ × (Fin m → ℝ) => Fin.cons z.1 z.2)
      ((P : Measure ℝ).prod πm) πn := by
    simpa [πm, πn, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero,
      Fin.consEquiv] using MeasurePreserving.symm _
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => (P : Measure ℝ)) 0)
  have hm : Measurable (fun x : Fin (m+1) → ℝ => x 0 * f (rawSum (m+1) x)) :=
    (measurable_pi_apply 0).mul (hf.comp (measurable_rawSum _))
  have hc : Integrable (fun x : Fin (m+1) → ℝ => x 0 * f (rawSum (m+1) x)) πn := by
    apply (hpCons.integrable_comp hm.aestronglyMeasurable).mp
    have h := hpPair.integrable_comp_of_integrable hint
    simpa [Function.comp_def, rawSum, Fin.sum_univ_succ] using h
  calc
    _ = ∫ z : ℝ × ℝ, z.1 * f (z.1 + z.2)
        ∂(P : Measure ℝ).prod (rawSumLaw P m) := integral_integral hint
    _ = ∫ z : ℝ × (Fin m → ℝ), z.1 * f (z.1 + rawSum m z.2)
        ∂(P : Measure ℝ).prod πm := by
      rw [← hpPair.map_eq]
      exact integral_map hpPair.measurable.aemeasurable
        (measurable_fst.mul (hf.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
    _ = ∫ x : Fin (m+1) → ℝ, x 0 * f (rawSum (m+1) x) ∂πn := by
      rw [← hpCons.map_eq, integral_map hpCons.measurable.aemeasurable hm.aestronglyMeasurable]
      simp only [rawSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    _ = _ := by
      simpa only [Nat.cast_succ, πn] using
        integral_coordinate_payoff_eq_average P (Nat.succ_pos m) 0 f hf hc

end BerryEsseen
