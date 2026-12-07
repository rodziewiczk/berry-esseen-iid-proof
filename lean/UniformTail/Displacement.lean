module

public import UniformTail.MassWindow
public import Sharp.PhysicalCountDomain

/-! A parent box contains the raw threshold H, while a phase subinterval
contains u. They bound the signed displacement k - n*p for the same
distribution, even though the count and sample size are unknown. -/

@[expose] public section
open BerryEsseen MeasureTheory Sharp.IidCounts
namespace Sharp.UniformTail

def displacement (d : CountDomain) (phase : RationalRange) : RationalRange :=
  ⟨d.displacement.lo - phase.hi, d.displacement.hi - phase.lo⟩

theorem displacement_contains {d : CountDomain} {phase : RationalRange} {N n k : ℕ}
    (checked : d.check N) (hn : N ≤ n) (noise : 0 ≤ d.noise)
    {P : ProbabilityMeasure ℝ} {H u : ℝ} (law : StandardizedLaw P)
    (box : d.Realizes n P H) (hu : phase.Contains u) (coord : (k:ℝ)+u = n*p P+H/gap P) :
    (displacement d phase).Contains ((k:ℝ)-(n:ℝ)*p P) := by
  let v := totalVariance P - p P*(1-p P)
  have vn : (N:ℝ)*v ≤ d.noise := by
    rcases le_total 0 v with pos | neg
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) pos).trans box.total
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) neg).trans (by exact_mod_cast noise)
  have raw := CountDomain.displacement_sound checked law box.mass box.threshold vn
  change ((d.displacement.lo - phase.hi:ℚ):ℝ) ≤ _ ∧ _ ≤ ((d.displacement.hi - phase.lo:ℚ):ℝ)
  push_cast
  constructor <;> linarith only [raw.1,raw.2,hu.1,hu.2,coord]

end Sharp.UniformTail
