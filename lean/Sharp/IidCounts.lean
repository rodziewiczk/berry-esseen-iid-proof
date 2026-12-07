module

public import BerryEsseen.Probability.OriginalLawMixture
public import Sharp.BinomialMass
public import Sharp.CountPhase

/-! Partition an actual marginal by its sign, assigning zero to the lower
cluster. For any positive gap g use the two centers -pg and (1-p)g.
The identities hold even before choosing g to be the conditional mean gap. -/

@[expose] public section
noncomputable section
open MeasureTheory BerryEsseen BerryEsseen.Mixture
namespace Sharp.IidCounts

def p (P : ProbabilityMeasure ℝ) : ℝ := P (Set.Ioi 0)

def lowerNoise (P : ProbabilityMeasure ℝ) (g : ℝ) : Measure ℝ :=
  partitionNoise P (Set.Ioi 0)ᶜ (-(p P)*g) g

def upperNoise (P : ProbabilityMeasure ℝ) (g : ℝ) : Measure ℝ :=
  partitionNoise P (Set.Ioi 0) (-(p P)*g+g) g

abbrev law (P : ProbabilityMeasure ℝ) (g : ℝ) (n : ℕ) :=
  pairedNoiseLaw (lowerNoise P g) (upperNoise P g) n

instance (P : ProbabilityMeasure ℝ) (g : ℝ) : IsProbabilityMeasure (lowerNoise P g) := by
  unfold lowerNoise; infer_instance

instance (P : ProbabilityMeasure ℝ) (g : ℝ) : IsProbabilityMeasure (upperNoise P g) := by
  unfold upperNoise; infer_instance

def position {n : ℕ} (j : ℕ) (ω : Fin n → ℝ × ℝ) : ℝ :=
  commonCountPosition n j (fun i => (ω i).1) (fun i => (ω i).2)

def noise {n : ℕ} (j : ℕ) (ω : Fin n → ℝ × ℝ) : ℝ :=
  commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)

theorem measurable_position {n : ℕ} (j : ℕ) : Measurable (position (n := n) j) :=
  measurable_commonCountPosition (fun i => measurable_fst.comp (measurable_pi_apply i))
    (fun i => measurable_snd.comp (measurable_pi_apply i)) j

/-- Every closed-threshold probability includes all the mass at equality.
The weight and reference threshold on the right use the actual law P. -/
theorem cdf_at_phase (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n)
    {g H u : ℝ} (hg : 0 < g) (k : ℕ) (hphase : (k : ℝ)+u = n*p P + H/g) :
    closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) =
      ∑ j ∈ Finset.range (n+1), binomialMass n j (p P) *
        (law P g n).real {ω | position j ω ≤ (k : ℝ)+u} := by
  have hm := congrArg (fun r : NNReal => (r : ℝ)) (partition_masses_add P (Set.Ioi 0) measurableSet_Ioi)
  have hq : ((P (Set.Ioi 0)ᶜ : NNReal) : ℝ) = 1-p P := by
    change ((P (Set.Ioi 0)ᶜ : NNReal) : ℝ) + p P = 1 at hm
    linarith
  have ht : (H - n * (-(p P)*g))/g = (k : ℝ)+u := by
    rw [hphase]; field_simp; ring
  rw [normalized_iid_closedCDF_commonNoise P (Set.Ioi 0) measurableSet_Ioi (-(p P)*g) g hg n hn H]
  rw [ht]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change (n.choose j : ℝ) * (p P)^j * ((P (Set.Ioi 0)ᶜ : NNReal) : ℝ)^(n-j) = _
  rw [hq]
  rfl

/-- A bound on the inward support of each conditional noise gives the
pathwise spacing simultaneously for every count. -/
theorem spacing (P : ProbabilityMeasure ℝ) (g : ℝ) (n : ℕ) {a b c : ℝ}
    (h₀ : ∀ᵐ x ∂lowerNoise P g, x ≤ a) (h₁ : ∀ᵐ x ∂upperNoise P g, -b ≤ x)
    (hc : c ≤ 1-(a+b)) :
    ∀ᵐ ω ∂law P g n, ∀ j, j < n → c ≤ position (j+1) ω - position j ω := by
  have hlo : ∀ᵐ ω ∂law P g n, ∀ i, (ω i).1 ≤ a :=
    ae_all_iff.2 (fun i => ae_pairedNoiseLaw_fst _ _ n i h₀)
  have hhi : ∀ᵐ ω ∂law P g n, ∀ i, -b ≤ (ω i).2 :=
    ae_all_iff.2 (fun i => ae_pairedNoiseLaw_snd _ _ n i h₁)
  filter_upwards [hlo, hhi] with ω hl hh
  exact commonCountPosition_gap n _ _ hl hh le_rfl hc

end Sharp.IidCounts
