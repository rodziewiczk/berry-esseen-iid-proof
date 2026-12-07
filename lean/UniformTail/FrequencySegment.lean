module

public import UniformTail.Entropy
public import Sharp.BernoulliVariance

/-! A probability strip and a displacement interval enclose the empirical
frequency k/n and every intermediate point used in Taylor's theorem. -/

@[expose] public section
open Set
namespace Sharp.UniformTail

def segment (N : ℕ) (prob delta : RationalRange) : RationalRange :=
  ⟨prob.lo + min 0 delta.lo/N, prob.hi + max 0 delta.hi/N⟩

theorem segment_all {N n k : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {p : ℝ} {prob delta : RationalRange} (hp : prob.Contains p)
    (hd : delta.Contains ((k:ℝ)-(n:ℝ)*p)) :
    ∀ x ∈ uIcc p ((k:ℝ)/n), (segment N prob delta).Contains x := by
  let d := (k:ℝ)-(n:ℝ)*p
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have order : (N:ℝ) ≤ n := by exact_mod_cast hn
  have lower : min 0 (delta.lo:ℝ)/N ≤ d/n := calc
    _ ≤ min 0 (delta.lo:ℝ)/n := by
      have z := div_le_div_of_nonneg_left (neg_nonneg.mpr (min_le_left 0 (delta.lo:ℝ))) Npos order
      simpa only [neg_div, neg_le_neg_iff] using z
    _ ≤ d/n := div_le_div_of_nonneg_right ((min_le_right _ _).trans hd.1) npos.le
  have upper : d/n ≤ max 0 (delta.hi:ℝ)/N := calc
    _ ≤ max 0 (delta.hi:ℝ)/n := div_le_div_of_nonneg_right (hd.2.trans (le_max_right _ _)) npos.le
    _ ≤ _ := div_le_div_of_nonneg_left (le_max_left _ _) Npos order
  have coord : (k:ℝ)/n = p+d/n := by dsimp [d]; field_simp; ring
  intro x hx
  change (((prob.lo + min 0 delta.lo/N):ℚ):ℝ) ≤ x ∧ x ≤ (((prob.hi + max 0 delta.hi/N):ℚ):ℝ)
  push_cast
  constructor
  · apply le_trans _ hx.1
    apply le_min
    · linarith only [hp.1, div_nonpos_of_nonpos_of_nonneg (min_le_left 0 (delta.lo:ℝ)) Npos.le]
    · linarith only [hp.1, coord, lower]
  · apply le_trans hx.2
    apply max_le
    · linarith only [hp.2, div_nonneg (le_max_left 0 (delta.hi:ℝ)) Npos.le]
    · linarith only [hp.2, coord, upper]

/-- At one point of the segment, the rescaled entropy is exactly a
quadratic in the physical count displacement, including the case k=np. -/
theorem entropy_at_frequency {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    let r := (k:ℝ)/n
    ∃ ξ ∈ uIcc p r, (n:ℝ)^2*entropy r p = ((k:ℝ)-(n:ℝ)*p)^2/(2*(ξ*(1-ξ))) := by
  have N : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have emp : (k:ℝ)/n ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos K N, (div_lt_one N).mpr (by exact_mod_cast hkn)⟩
  obtain ⟨ξ,mem,eq⟩ := entropy_taylor hp emp
  refine ⟨ξ,mem,?_⟩
  have offset : (n:ℝ)*((k:ℝ)/n-p) = (k:ℝ)-(n:ℝ)*p := by field_simp
  rw [eq,← offset,mul_pow]
  ring

end Sharp.UniformTail
#print axioms Sharp.UniformTail.segment_all
#print axioms Sharp.UniformTail.entropy_at_frequency
