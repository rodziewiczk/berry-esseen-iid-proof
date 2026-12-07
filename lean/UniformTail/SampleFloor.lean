module

public import UniformTail.Displacement

/-! Raise the sample floor on a phase cell only after excluding every skipped
integer n. The possible count k lies between two rational endpoints before
any refinement of the noise budget at the new floor. -/

@[expose] public section
open Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

def countRange (n : ℕ) (d : CountDomain) (phase : RationalRange) : RationalRange :=
  let δ := displacement d phase
  ⟨n*d.probability.lo+δ.lo,n*d.probability.hi+δ.hi⟩

def noIntegerCount (n : ℕ) (d : CountDomain) (phase : RationalRange) : Bool :=
  let counts := countRange n d phase
  decide (⌊counts.hi⌋ < ⌈counts.lo⌉)

def floorCheck (N M : ℕ) (d : CountDomain) (phase : RationalRange) : Bool :=
  (List.range (M-N)).all (fun i => noIntegerCount (N+i) d phase)

theorem sample_floor {N M n k : ℕ} {d : CountDomain} {phase : RationalRange}
    (checked : floorCheck N M d phase) (raw : d.check N) (hn : N ≤ n) (noise : 0 ≤ d.noise)
    {P : ProbabilityMeasure ℝ} {H u : ℝ} (law : StandardizedLaw P) (box : d.Realizes n P H)
    (hu : phase.Contains u) (coord : (k:ℝ)+u = n*p P+H/gap P) : M ≤ n := by
  by_contra! h
  have excluded := List.all_eq_true.mp checked (n-N) (List.mem_range.mpr (by omega))
  rw [show N+(n-N) = n by omega] at excluded
  have empty := of_decide_eq_true excluded
  have off := displacement_contains raw hn noise law box hu coord
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have lo : ((countRange n d phase).lo:ℝ) ≤ k := by
    change ((n*d.probability.lo+(displacement d phase).lo:ℚ):ℝ) ≤ k
    push_cast
    linarith only [mul_le_mul_of_nonneg_left box.mass.1 n0,off.1]
  have hi : (k:ℝ) ≤ ((countRange n d phase).hi:ℝ) := by
    change (k:ℝ) ≤ ((n*d.probability.hi+(displacement d phase).hi:ℚ):ℝ)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left box.mass.2 n0,off.2]
  have lq : (countRange n d phase).lo ≤ (k:ℚ) := by exact_mod_cast lo
  have hq : (k:ℚ) ≤ (countRange n d phase).hi := by exact_mod_cast hi
  have lower : ⌈(countRange n d phase).lo⌉ ≤ (k:ℤ) := Int.ceil_le.mpr (by exact_mod_cast lq)
  have upper : (k:ℤ) ≤ ⌊(countRange n d phase).hi⌋ := Int.le_floor.mpr (by exact_mod_cast hq)
  exact (not_lt_of_ge (lower.trans upper)) empty

end Sharp.UniformTail
#print axioms Sharp.UniformTail.sample_floor
