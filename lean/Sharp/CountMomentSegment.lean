module

public import Sharp.IidProfile
public import Sharp.SupportMoments
public import Sharp.TwoClusterMoments

/-! Third and fourth moments of the coupled count noise are enclosed with
the same two skew parameters. The parameters come from the actual
conditional laws and can be used again in their normalization prices. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.IidCounts

def conditionalMoment (ν : Measure ℝ) (c : ℝ) (j : ℕ) : ℝ := ∫ x, (x/c)^j ∂ν

theorem conditionalMoment_div (ν : Measure ℝ) (c : ℝ) (j : ℕ) :
    conditionalMoment ν c j = (∫ x, x^j ∂ν)/c^j := by simp only [conditionalMoment,div_pow,integral_div]

theorem scaled_count_expansion {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : ℕ} (hk : k ≤ n) {A c : ℝ} (hc : 0 < c)
    (hl : ∀ᵐ x ∂lowerNoise P (gap P), |x| ≤ A) (hr : ∀ᵐ x ∂upperNoise P (gap P), |x| ≤ A) :
    let m₀ := conditionalMoment (lowerNoise P (gap P)) c
    let m₁ := conditionalMoment (upperNoise P (gap P)) c
    let m := scaledMoment P n k c
    m 2 = (n-k:ℕ)*m₀ 2+k*m₁ 2 ∧ m 3 = (n-k:ℕ)*m₀ 3+k*m₁ 3 ∧
      m 4 ≤ (n-k:ℕ)*m₀ 4+k*m₁ 4+3*(m 2)^2 := by
  intro m₀ m₁ m
  obtain ⟨hlz,hrz⟩ := noise_means hP
  obtain ⟨_,_,h₂,h₃,h₄⟩ := commonNoiseSum_moments_up_to_four _ _ hl hr hlz hrz n k hk
  dsimp only [scaledMoment,m,m₀,m₁]
  simp only [div_pow,integral_div,conditionalMoment_div]
  change (∫ ω, noise k ω^2 ∂law P (gap P) n) = _ at h₂
  change (∫ ω, noise k ω^3 ∂law P (gap P) n) = _ at h₃
  change (∫ ω, noise k ω^4 ∂law P (gap P) n) = _ at h₄
  rw [h₂,h₃,h₄]
  refine ⟨by ring,by ring,?_⟩
  have hlpos := mul_nonneg (show (0:ℝ) ≤ (n-k:ℕ) from Nat.cast_nonneg _)
    (sq_nonneg (∫ x : ℝ, x^2 ∂lowerNoise P (gap P)))
  have hrpos := mul_nonneg (show (0:ℝ) ≤ k from Nat.cast_nonneg _)
    (sq_nonneg (∫ x : ℝ, x^2 ∂upperNoise P (gap P)))
  field_simp [hc.ne']
  linarith only [hlpos,hrpos]

/-- L and U are the actual contributions to the fixed-count variance, in
units of c, before bounding them by the stored variances of the vertices. -/
theorem actual_moment_segments {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : ℕ} (hk : k ≤ n) {A c : ℝ} (hc : 0 < c) (l u : Cluster)
    (hl : ∀ᵐ x ∂lowerNoise P (gap P), |x| ≤ A) (hr : ∀ᵐ x ∂upperNoise P (gap P), |x| ≤ A)
    (ll : l.skewLo ≤ l.skewHi) (uu : u.skewLo ≤ u.skewHi)
    (sl : ∀ᵐ x ∂lowerNoise P (gap P), x/c ∈ Set.Icc (l.skewLo:ℝ) l.skewHi)
    (su : ∀ᵐ x ∂upperNoise P (gap P), x/c ∈ Set.Icc (u.skewLo:ℝ) u.skewHi) :
    let L := ((n-k:ℕ):ℝ)*conditionalMoment (lowerNoise P (gap P)) c 2
    let U := (k:ℝ)*conditionalMoment (upperNoise P (gap P)) c 2
    let m := scaledMoment P n k c
    ∃ tl ∈ Set.Icc (0:ℝ) 1, ∃ tu ∈ Set.Icc (0:ℝ) 1,
      (conditionalMoment (lowerNoise P (gap P)) c 3 = conditionalMoment (lowerNoise P (gap P)) c 2*l.skewAt tl) ∧
      (conditionalMoment (upperNoise P (gap P)) c 3 = conditionalMoment (upperNoise P (gap P)) c 2*u.skewAt tu) ∧
      m 2 = L+U ∧ m 3 = L*l.skewAt tl+U*u.skewAt tu ∧
        m 4 ≤ L*l.squaredSkewAt tl+U*u.squaredSkewAt tu+3*(m 2)^2 := by
  intro L U m
  have hm : Measurable (fun x : ℝ => x/c) := by fun_prop
  obtain ⟨tl,htl,h₃l,h₄l⟩ := support_moment_segment hm (Rat.cast_le.mpr ll) sl
  obtain ⟨tu,htu,h₃u,h₄u⟩ := support_moment_segment hm (Rat.cast_le.mpr uu) su
  obtain ⟨h₂,h₃,h₄⟩ := scaled_count_expansion hP hk hc hl hr
  change conditionalMoment _ _ 3 = conditionalMoment (lowerNoise P (gap P)) c 2 * l.skewAt tl at h₃l
  change conditionalMoment _ _ 3 = conditionalMoment (upperNoise P (gap P)) c 2 * u.skewAt tu at h₃u
  change conditionalMoment _ _ 4 ≤ conditionalMoment (lowerNoise P (gap P)) c 2 * l.squaredSkewAt tl at h₄l
  change conditionalMoment _ _ 4 ≤ conditionalMoment (upperNoise P (gap P)) c 2 * u.squaredSkewAt tu at h₄u
  refine ⟨tl,htl,tu,htu,h₃l,h₃u,h₂,?_,?_⟩
  · dsimp only [L,U,m]; rw [h₃,h₃l,h₃u]; ring
  · dsimp only [L,U,m]
    linarith only [h₄,mul_le_mul_of_nonneg_left h₄l (show (0:ℝ) ≤ (n-k:ℕ) from Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left h₄u (show (0:ℝ) ≤ k from Nat.cast_nonneg _)]

end Sharp.IidCounts
