module

public import integration.FourierTailRounding
import all integration.FourierTailRounding

/-! A rational bound for √n exp(-nr) valid simultaneously for n ≥ N.
The exact exponential is decreasing after its maximum. For small rates
we use its global maximum and require a positive rounded denominator. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set BerryEsseen Sharp.HighFrequency
namespace Sharp.UniformTail

def decayFloorCheck (N : ℕ) (rate : ℚ) : Bool :=
  decide (0 ≤ rate ∧ (1 ≤ 2*(N:ℚ)*rate ∨ 0 < RationalRoot.lower (16/3*rate)))

theorem decay_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {r : ℚ} (safe : decayFloorCheck N r) :
    Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)*(r:ℝ))) ≤ (decayAt N r:ℝ) := by
  obtain ⟨hr,branch⟩ := of_decide_eq_true safe
  by_cases gate : 1 ≤ 2*(N:ℚ)*r
  · have ord : (N:ℝ) ≤ n := by exact_mod_cast hn
    have anti := antitoneOn_sqrt_mul_exp_neg (Nat.cast_pos.mpr hN) (by exact_mod_cast gate : 1 ≤ 2*(N:ℝ)*(r:ℝ))
    have step := anti (show (N:ℝ) ∈ Ici (N:ℝ) from le_rfl) ord ord
    exact (by simpa only [neg_mul] using step :
      Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)*(r:ℝ))) ≤ Real.sqrt (N:ℝ)*Real.exp (-((N:ℝ)*(r:ℝ)))).trans
        (HighFrequency.decay_sound hN hr)
  · have pos := branch.resolve_left gate
    simp [decayAt, gate, pos]
    rw [←one_div]
    apply HighFrequency.global_decay (hN.trans_le hn) (by exact_mod_cast hr) (by exact_mod_cast pos)
    have lower := (Rat.cast_le (K:=ℝ)).mpr (RationalRoot.brackets (x:=16/3*r) (by positivity)).2.1
    push_cast at lower
    exact lower

theorem gaussian_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ))
    {M : ℚ} (four : fourthMoment P ≤ (M:ℝ)) (safe : decayFloorCheck N (LowFrequency.cutoff^2/2)) :
    Real.sqrt (n:ℝ)*(∫ t in Ioi (LowFrequency.cutoff:ℝ), ‖edgeworthCharFun P n t‖/t^3) ≤ (gaussianAt N M:ℝ) := by
  let b := LowFrequency.cutoff
  have hb : (0:ℝ) < (b:ℝ) := by norm_num [b,LowFrequency.cutoff]
  have M₀ : 0 ≤ M-1 := by exact_mod_cast sub_nonneg.mpr ((law.one_le_fourthMoment h4).trans four)
  have root := HighFrequency.sqrt_upper M₀
  push_cast at root
  have bound := mul_le_mul_of_nonneg_left (gaussian_tail (hN.trans_le hn) law h4 four hb) (Real.sqrt_nonneg (n:ℝ))
  rw [←mul_assoc] at bound
  have order : (N:ℝ)/2*(b:ℝ)^2 ≤ (n:ℝ)/2*(b:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by norm_num)) (sq_nonneg _)
  have integral := antitoneOn_highTailRationalL (show 0 ≤ (N:ℝ)/2*(b:ℝ)^2 by positivity)
    (show 0 ≤ (n:ℝ)/2*(b:ℝ)^2 by positivity) order
  have e := decay_at_floor hN hn safe
  change _ ≤ (decayAt N (b^2/2):ℝ) at e
  push_cast at e
  have norm : Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)/2)*(b:ℝ)^2) ≤ (decayAt N (b^2/2):ℝ) := by
    convert e using 3
    ring
  apply bound.trans
  dsimp only [gaussianAt]
  push_cast
  apply mul_le_mul norm _ (add_nonneg (div_nonneg (highTailRationalL_pos (by positivity)).le (by positivity))
    (div_nonneg (Real.sqrt_nonneg _) (by positivity))) ((by positivity : 0 ≤ Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)/2)*(b:ℝ)^2)).trans norm)
  have castFactor : (tailFactor ((N:ℚ)*b^2/2):ℝ) = highTailRationalL ((N:ℝ)*(b:ℝ)^2/2) := by
    unfold tailFactor highTailRationalL
    push_cast
    rfl
  rw [castFactor]
  change _ ≤ highTailRationalL ((N:ℝ)*(b:ℝ)^2/2)/(2*(b:ℝ)^2)+(RationalRoot.upper (M-1):ℝ)/(6*(b:ℝ))
  rw [show (N:ℝ)*(b:ℝ)^2/2 = (N:ℝ)/2*(b:ℝ)^2 by ring]
  exact add_le_add (div_le_div_of_nonneg_right integral (by positivity)) (div_le_div_of_nonneg_right root (by positivity))

end Sharp.UniformTail
#print axioms Sharp.UniformTail.gaussian_at_floor
