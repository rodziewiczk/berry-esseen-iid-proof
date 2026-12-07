module

public import UniformTail.IntervalBounds
public import Sharp.CountLeafNoise

/-! The variance of one conditional law at the reference count is obtained
by changing its multiplicity from nq to j. Their difference j-nq is
the signed displacement for that cluster. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Sharp.IidCounts
namespace Sharp.UniformTail

def countFactor (N : ℕ) (q offset : RationalRange) : RationalRange :=
  ⟨1+min 0 offset.lo/(N*q.lo),1+max 0 offset.hi/(N*q.lo)⟩

theorem countFactor_sound {N n j : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {q offset : RationalRange} (pos : 0 < q.lo) {p : ℝ} (prob : q.Contains p)
    (delta : offset.Contains ((j:ℝ)-(n:ℝ)*p)) :
    (countFactor N q offset).Contains ((j:ℝ)/((n:ℝ)*p)) := by
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have qmin : (0:ℝ) < q.lo := by exact_mod_cast pos
  have ppos := qmin.trans_le prob.1
  have raw := variable_denominator (mul_pos Npos qmin)
    (mul_le_mul (by exact_mod_cast hn : (N:ℝ) ≤ n) prob.1 qmin.le npos.le) delta.1 delta.2
  have identity : (j:ℝ)/((n:ℝ)*p) = 1+((j:ℝ)-(n:ℝ)*p)/((n:ℝ)*p) := by field_simp; ring
  change (((1+_/_):ℚ):ℝ) ≤ _ ∧ _ ≤ (((1+_/_):ℚ):ℝ)
  push_cast
  rw [identity]
  exact ⟨add_le_add le_rfl raw.1,add_le_add le_rfl raw.2⟩

def checkWeight (s : Cluster) (c : ℚ) (f : RationalRange) : Bool :=
  decide (0 < s.amount ∧ 0 < c ∧ s.varianceLo*c^2 ≤ f.lo*s.amount ∧
    f.hi*s.amount ≤ s.varianceHi*c^2)

/-- The same interpolation weights used in the marginal noise budget pay
for the second moments of the law conditioned on the chosen count. -/
theorem weight_sound {s : Cluster} {c : ℚ} {f : RationalRange} (ok : checkWeight s c f)
    {p : ℝ} (ppos : 0 < p) {n j : ℕ} (npos : 0 < n)
    (freq : f.Contains ((j:ℝ)/((n:ℝ)*p))) (ν : Measure ℝ) :
    (j:ℝ)*conditionalMoment ν c 2 ∈ Icc
      ((n*p*second ν/(s.amount:ℝ))*s.varianceLo) ((n*p*second ν/(s.amount:ℝ))*s.varianceHi) := by
  obtain ⟨amount,sep,lo,hi⟩ := of_decide_eq_true ok
  have A : (0:ℝ) < s.amount := by exact_mod_cast amount
  have C : (0:ℝ) < (c:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast sep)
  have den := mul_pos (Nat.cast_pos.mpr npos) ppos
  have lower := (Rat.cast_le (K:=ℝ)).mpr lo
  have upper := (Rat.cast_le (K:=ℝ)).mpr hi
  push_cast at lower upper
  have l := mul_le_mul_of_nonneg_right freq.1 A.le
  have h := mul_le_mul_of_nonneg_right freq.2 A.le
  have lower' : (s.varianceLo:ℝ)*c^2*(n*p) ≤ j*(s.amount:ℝ) := by
    have e := (lower.trans l)
    rw [div_mul_eq_mul_div, le_div_iff₀ den] at e
    exact e
  have upper' : (j:ℝ)*s.amount ≤ s.varianceHi*(c:ℝ)^2*(n*p) := by
    have e := h.trans upper
    rw [div_mul_eq_mul_div, div_le_iff₀ den] at e
    exact e
  have L : (n:ℝ)*p*(s.varianceLo:ℝ)/s.amount ≤ j/(c:ℝ)^2 :=
    (div_le_div_iff₀ A C).mpr (by linarith only [lower'])
  have U : (j:ℝ)/(c:ℝ)^2 ≤ n*p*(s.varianceHi:ℝ)/s.amount :=
    (div_le_div_iff₀ C A).mpr (by linarith only [upper'])
  have nonneg : 0 ≤ second ν := integral_nonneg (fun x => sq_nonneg x)
  rw [conditionalMoment_div]
  change _ ≤ (j:ℝ)*(second ν/(c:ℝ)^2) ∧ (j:ℝ)*(second ν/(c:ℝ)^2) ≤ _
  constructor
  · convert mul_le_mul_of_nonneg_right L nonneg using 1 <;> ring
  · convert mul_le_mul_of_nonneg_right U nonneg using 1 <;> ring

end Sharp.UniformTail
#print axioms Sharp.UniformTail.weight_sound
