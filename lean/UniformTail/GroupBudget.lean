module

public import UniformTail.TriangleAtFloor

/-! A group records the Fourier allowance A for nD, the Bernoulli price b,
and the two conditional variance prices. These five scalars are shared by
all child thresholds and phases. -/

@[expose] public section
noncomputable section
open Real MeasureTheory BerryEsseen Sharp.IidCounts Sharp.ClusterSide
namespace Sharp.UniformTail

structure NoiseBudget where
  allowance : ℚ
  base : ℚ
  scale : ℚ
  lowerPrice : ℚ
  upperPrice : ℚ

namespace NoiseBudget

def ofGeometry (s : StripData) (a : Geometry) (A : ℚ) : NoiseBudget :=
  ⟨A,(s.prices a).base,s.weightCap a,(s.prices a).negative,(s.prices a).positive⟩

def Holds (z : NoiseBudget) (n : ℕ) (P : ProbabilityMeasure ℝ) : Prop :=
  (z.lowerPrice:ℝ)*lowerAmountAt n P+(z.upperPrice:ℝ)*upperAmountAt n P ≤
    (z.scale:ℝ)*((z.allowance:ℝ)-n*(z.base:ℝ))

theorem holds_of_geometry {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {g : BoundedSupportGap P} {s : StripData} {a : Geometry} (geometry : FinalGeometry g s a)
    (cap : (s.next a).theta < 1) {A : ℚ} {n : ℕ} (bound : (n:ℝ)*supportGapDefect P ≤ (A:ℝ)) :
    (ofGeometry s a A).Holds n P := weighted_noise law geometry cap bound

def check (z : NoiseBudget) (M : ℕ) (lower upper : ℚ) : Bool :=
  let balance := z.scale*(z.allowance-M*z.base)
  decide (0 ≤ z.base ∧ 0 < z.scale ∧ 0 < balance ∧ 0 < lower ∧ 0 < upper ∧
    balance ≤ z.lowerPrice*lower ∧ balance ≤ z.upperPrice*upper)

theorem triangle {z : NoiseBudget} {M n : ℕ} (hn : M ≤ n)
    {P : ProbabilityMeasure ℝ} (paid : z.Holds n P) {lo hi : ℚ} (ok : z.check M lo hi)
    (hl : 0 ≤ lowerAmountAt n P) (hu : 0 ≤ upperAmountAt n P) :
    lowerAmountAt n P/(lo:ℝ)+upperAmountAt n P/(hi:ℝ) ≤ 1 := by
  obtain ⟨base,scale,pos,l,r,capL,capR⟩ := of_decide_eq_true ok
  let K := (z.scale:ℝ)*((z.allowance:ℝ)-(M:ℝ)*z.base)
  have kp : 0 < K := by dsimp [K];exact_mod_cast pos
  have a : K ≤ (z.lowerPrice:ℝ)*lo := by dsimp [K];exact_mod_cast capL
  have b : K ≤ (z.upperPrice:ℝ)*hi := by dsimp [K];exact_mod_cast capR
  have sub := sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (M:ℝ) ≤ n)
    ((Rat.cast_nonneg (K:=ℝ)).mpr base)) (z.allowance:ℝ)
  have reduce := mul_le_mul_of_nonneg_left sub ((Rat.cast_pos (K:=ℝ)).mpr scale).le
  exact triangle_of_prices kp ((Rat.cast_pos (K:=ℝ)).mpr l) ((Rat.cast_pos (K:=ℝ)).mpr r)
    a b hl hu (paid.trans reduce)

end NoiseBudget
end Sharp.UniformTail
#print axioms Sharp.UniformTail.NoiseBudget.holds_of_geometry
