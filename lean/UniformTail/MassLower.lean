module

public import UniformTail.FrequencySegment
public import BerryEsseen.Analysis.GaussianTailBounds

/-! A lower bound for the mass of the reference jump. The three inputs
are the displacement radius, the minimum variance on the segment, and
an upper bound for the square root of the empirical variance. -/

@[expose] public section
noncomputable section
open Set BerryEsseen
namespace Sharp.UniformTail

theorem mass_lower {N n k : ℕ} (hN : 0 < N) (hn : N ≤ n) (hk : 0 < k) (hkn : k < n)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) {D V root : ℝ} (vpos : 0 < V)
    (radius : |(k:ℝ)-(n:ℝ)*p| ≤ D)
    (minimum : ∀ x ∈ uIcc p ((k:ℝ)/n), V ≤ x*(1-x))
    (maximum : Real.sqrt (((k:ℝ)/n)*(1-(k:ℝ)/n)) ≤ root)
    (small : 0 ≤ 1 - (D^2/2+1/12)/((N:ℝ)*V)) :
    (39894/100000)/root * (1-(D^2/2+1/12)/((N:ℝ)*V)) ≤
      Real.sqrt n * binomialMass n k p := by
  let r := (k:ℝ)/n
  let d := (k:ℝ)-(n:ℝ)*p
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have order : (N:ℝ) ≤ n := by exact_mod_cast hn
  have vr : V ≤ r*(1-r) := minimum r right_mem_uIcc
  obtain ⟨ξ,mem,entropyEq⟩ := entropy_at_frequency hk hkn hp
  have vξ := minimum ξ mem
  have ds : d^2 ≤ D^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans radius)).mpr radius
  have ent : (n:ℝ)^2*entropy r p ≤ D^2/(2*V) := by
    rw [entropyEq]
    exact (div_le_div_of_nonneg_right ds (by have := vpos.trans_le vξ; positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [vξ]))
  have corr : -(n:ℝ)*logCorrection n k ≤ 1/(12*V) :=
    (correction_bounds hk hkn).2.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [vr]))
  have cost : (n:ℝ)*entropy r p - logCorrection n k ≤ (D^2/2+1/12)/((N:ℝ)*V) := calc
    _ ≤ (D^2/2+1/12)/((n:ℝ)*V) := by
      apply (le_div_iff₀ (mul_pos npos vpos)).mpr
      have e := (le_div_iff₀ (show 0<2*V by positivity)).mp ent
      have c := (le_div_iff₀ (show 0<12*V by positivity)).mp corr
      linarith only [e,c]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos Npos vpos)
      (mul_le_mul_of_nonneg_right order vpos.le)
  have exponential : 1 - (D^2/2+1/12)/((N:ℝ)*V) ≤
      Real.exp (-(n:ℝ)*entropy r p+logCorrection n k) := by
    linarith only [cost, Real.add_one_le_exp (-(n:ℝ)*entropy r p+logCorrection n k)]
  have phi := phi0RatLo_lt.le
  rw [gaussianPDFReal_zero_eq] at phi
  have base : (39894/100000:ℝ) ≤ 1/Real.sqrt (2*Real.pi) :=
    (show (39894/100000:ℝ) ≤ (phi0RatLo:ℝ) by norm_num [phi0RatLo]).trans phi
  have pos := Real.sqrt_pos.mpr (vpos.trans_le vr)
  have prefactor := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 39894/100000) pos maximum).trans
    (div_le_div_of_nonneg_right base pos.le)
  rw [normalized_mass hk hkn hp.1 hp.2]
  exact mul_le_mul prefactor exponential small (by positivity)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.mass_lower
