module

public import BerryEsseen.Certificates.BinaryEndpointCover
public import UniformTail.NoiseFromMoments

/-! For a two-point law in one probability interval the two sides of
each jump are bounded by testing the interval and its reflection.
Only the counts 0 through n and the indicated sample sizes are used. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen BerryEsseen.BinaryGrid Sharp.IidCounts
namespace Sharp.UniformTail

def binaryStripAt (n a d : ℕ) : Bool :=
  (List.range (n+1)).all fun k =>
    coverCheckAt 4097 n k 4 a d && coverCheckAt 4097 n (n-k) 4 (d-(a+1)) d

theorem binary_strip_score {n a d : ℕ} (hn : 0 < n) (inside : a < d)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (lo : (a:ℝ) ≤ d*p) (hi : (d:ℝ)*p ≤ a+1)
    (test : binaryStripAt n a d) : normalizedScore (standardizedBernoulli p hp) n ≤ 4097/10000 := by
  apply (normalizedScore_standardizedBernoulli_le_iff p hp n hn _).mpr
  intro k hk
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test k (List.mem_range.mpr (by omega)))
  have cmp : a+1 ≤ d := by omega
  have reflect : d-(a+1) < d := by omega
  have low : (↑(d-(a+1)):ℝ) ≤ (d:ℝ)*(1-p) := by
    rw [Nat.cast_sub cmp, Nat.cast_add_one]; linarith only [hi]
  have high : (d:ℝ)*(1-p) ≤ (↑(d-(a+1)+1):ℝ) := by
    rw [Nat.cast_add_one,Nat.cast_sub cmp,Nat.cast_add_one]; linarith only [lo]
  constructor
  · exact_mod_cast coverCheckAt_sound hn hk hp 4 a d inside lo (by simpa only [Nat.cast_add_one] using hi) left
  · exact_mod_cast coverCheckAt_sound hn (Nat.sub_le n k) (p:=1-p) ⟨by linarith only [hp.2],by linarith only [hp.1]⟩
      4 (d-(a+1)) d reflect low high right

theorem binary_of_nonpositive_noise {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) : P = Mixture.bernoulliReferenceLaw P law := by
  obtain ⟨neg,pos⟩ := sign_second law
  have id : lowerAmountAt n P+upperAmountAt n P = (n:ℝ)*totalCondVariance P/(gap P)^2 := by
    unfold lowerAmountAt upperAmountAt
    rw [mul_assoc,mul_assoc,neg,pos,← law.posCondVariance_add_negCondVariance]
    ring
  apply law.totalCondVariance_eq_zero_iff.mp
  apply le_antisymm _ (totalCondVariance_nonneg P)
  by_contra! h
  have pos := div_pos (mul_pos (Nat.cast_pos.mpr hn) h) (sq_pos_of_pos (gap_pos law))
  exact (not_lt_of_ge quiet) (id ▸ pos)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.binary_strip_score
