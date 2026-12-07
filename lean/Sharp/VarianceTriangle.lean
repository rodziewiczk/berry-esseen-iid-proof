module

public import Sharp.Phase
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The three variance vertices and their skew and weight endpoints control mixtures.
Only the fourth-moment cross term is nonlinear: it is bounded by the mean
of the vertex squares because the squared deviations from their mean are nonnegative. -/

@[expose] public section
namespace Sharp.Phase
open Finset

theorem mixture_bound {s : Phase} (hs : s.check = true)
    {y : ℝ} (hy : y ∈ Set.Icc (s.left : ℝ) s.right)
    {ι : Type*} [Fintype ι] (v : ι → Vertex) (hv : ∀ i, v i ∈ s.vertices)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    {second third fourth price : ℝ}
    (hsecond : second = ∑ i, w i * ((v i).variance : ℝ))
    (hthird : third = ∑ i, w i * ((v i).variance * ((v i).skewEndpoint : ℝ)))
    (hfourth : fourth ≤ (∑ i, w i * ((v i).variance * ((v i).skewEndpoint : ℝ)^2)) + 3*second^2)
    (hprice : price ≤ ∑ i, w i * ((v i).amount * ((v i).unitPrice : ℝ))) :
    momentCost s.majorant.real y second third fourth + price +
      (∑ i, w i * ((v i).amount : ℝ))/10000 ≤ s.allowance y := by
  have h₄ : 0 ≤ s.majorant.real.c₄ := by
    change (0 : ℝ) ≤ (s.majorant.c₄ : ℝ)
    have h : (0 : ℚ) ≤ s.majorant.c₄ := (of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1).1
    exact_mod_cast h
  have hsq : second^2 ≤ ∑ i, w i * ((v i).variance : ℝ)^2 := by
    have hn := sum_nonneg (s := (univ : Finset ι)) (fun i _ =>
      mul_nonneg (hw i) (sq_nonneg (((v i).variance : ℝ) - second)))
    simp only [sub_sq, mul_add, mul_sub, ← mul_assoc, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, hunit, one_mul] at hn
    simp_rw [show ∀ i, w i * 2 * ((v i).variance : ℝ) =
      (w i * ((v i).variance : ℝ))*2 from fun i => by ring] at hn
    rw [← sum_mul, ← hsecond] at hn
    nlinarith only [hn]
  have whole := sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    mul_le_mul_of_nonneg_left (vertex_bound hs hy (hv i)) (hw i))
  have totalFourth := mul_le_mul_of_nonneg_right (hfourth.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 3)) _)) h₄
  let A := s.majorant.real.c₂ + 3*s.majorant.real.c₃*y + 6*s.majorant.real.c₄*y^2
  let B := s.majorant.real.c₃ + 4*s.majorant.real.c₄*y
  change (∑ i, w i * (s.majorant.real.eval y + (v i).variance*A +
    ((v i).variance*((v i).skewEndpoint : ℝ))*B +
    ((v i).variance*((v i).skewEndpoint : ℝ)^2 + 3*((v i).variance : ℝ)^2)*s.majorant.real.c₄ +
    (v i).amount * (((v i).unitPrice : ℝ) + 1/10000))) ≤ _ at whole
  simp_rw [show ∀ i, w i * (s.majorant.real.eval y + (v i).variance*A +
    ((v i).variance*((v i).skewEndpoint : ℝ))*B +
    ((v i).variance*((v i).skewEndpoint : ℝ)^2 + 3*((v i).variance : ℝ)^2)*s.majorant.real.c₄ +
    (v i).amount * (((v i).unitPrice : ℝ) + 1/10000)) =
    w i * s.majorant.real.eval y + (w i*(v i).variance)*A +
    (w i*((v i).variance*((v i).skewEndpoint : ℝ)))*B +
    (w i*((v i).variance*((v i).skewEndpoint : ℝ)^2))*s.majorant.real.c₄ +
    (w i*((v i).variance : ℝ)^2)*(3*s.majorant.real.c₄) +
    w i*((v i).amount * ((v i).unitPrice : ℝ)) + (w i*(v i).amount)*(1/10000)
    from fun i => by ring] at whole
  simp only [sum_add_distrib, ← sum_mul, hunit, one_mul] at whole
  change s.majorant.real.eval y + second*A + third*B + fourth*s.majorant.real.c₄ +
    price + _ ≤ _
  rw [hsecond, hthird]
  linarith only [whole, totalFourth, hprice]

end Sharp.Phase
