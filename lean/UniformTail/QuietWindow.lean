module

public import UniformTail.QuietSquare
public import UniformTail.IntervalBounds
public import UniformTail.WindowCover

/-! Two moment identities restrict a projected row at an exactly two-point
law. The signed second moment is 1 − 2p. With v = p(1 − p) the third
absolute moment obeys v ρ² = (1 − 2v)². A proposed probability interval
can therefore be discarded by its endpoints, the scaled defect budget,
or disjoint interval bounds on the two sides of the latter identity. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail.QuietWindow

def signedMass (a : ProjectedCell) : RationalRange :=
  commonMass a.row.mass ⟨(1-a.moments.beta.hi)/2,(1-a.moments.beta.lo)/2⟩

def flip (q : RationalRange) : RationalRange := ⟨1-2*q.hi,1-2*q.lo⟩

def distance (q : RationalRange) : ℚ := max 0 (max (4188/10000-q.hi) (q.lo-4189/10000))

def separate (a b : RationalRange) : Bool := decide (a.hi < b.lo ∨ b.hi < a.lo)

def excludesInterval (N : ℕ) (a : ProjectedCell) (q : RationalRange) : Bool :=
  decide (q.hi < q.lo) || decide (19*a.row.bounds.defect < (N:ℚ)*(616/25)*(distance q)^2) ||
    let v := q.bernoulliVariance
    let rho := a.moments.rho
    let num := flip v
    separate (intervalProduct v (intervalProduct rho rho)) (intervalProduct num num)

def checks (N : ℕ) (target : RationalRange) (a : ProjectedCell) : Bool :=
  let q := signedMass a
  excludesInterval N a ⟨q.lo,min q.hi target.lo⟩ && excludesInterval N a ⟨max q.lo target.hi,q.hi⟩

private theorem signed_mass_contains {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (law : StandardizedLaw P) (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0)
    {a : ProjectedCell} (actual : a.Contains P H) : (signedMass a).Contains (P (Ioi 0):ℝ) := by
  have zero := law.totalCondVariance_eq_zero_iff.mpr (binary_of_nonpositive_noise hn law quiet)
  have lo := law.signedSecondMoment_ge
  have hi := law.signedSecondMoment_le
  change 1-2*(P (Ioi 0):ℝ)-2*(1-(P (Ioi 0):ℝ))*totalCondVariance P ≤ _ at lo
  change _ ≤ 1-2*(P (Ioi 0):ℝ)+2*(P (Ioi 0):ℝ)*totalCondVariance P at hi
  rw [zero,mul_zero,sub_zero] at lo
  rw [zero,mul_zero,add_zero] at hi
  apply commonMass_contains (by simpa only [probMeasure_coe_eq_measureReal] using actual.2.mass)
  change (((1-a.moments.beta.hi)/2:ℚ):ℝ) ≤ _ ∧ _ ≤ (((1-a.moments.beta.lo)/2:ℚ):ℝ)
  push_cast
  constructor <;> linarith only [lo,hi,actual.1.firstMoments.moments.2.1.1,actual.1.firstMoments.moments.2.1.2]

private theorem common_point {a b : RationalRange} {x : ℝ} (ha : a.Contains x) (hb : b.Contains x) :
    separate a b = false := by
  apply decide_eq_false
  intro impossible
  rcases impossible with h | h
  · exact (not_lt_of_ge (hb.1.trans ha.2)) ((Rat.cast_lt (K:=ℝ)).mpr h)
  · exact (not_lt_of_ge (ha.1.trans hb.2)) ((Rat.cast_lt (K:=ℝ)).mpr h)

private theorem excludesInterval_impossible {N n : ℕ} (hn : N ≤ n) (positive : 0 < n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0)
    {a : ProjectedCell} (actual : a.Contains P H) (paid : (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ))
    {q : RationalRange} (contains : q.Contains (P (Ioi 0):ℝ)) : excludesInterval N a q = false := by
  let p : ℝ := P (Ioi 0)
  have ordered : q.lo ≤ q.hi := (Rat.cast_le (K:=ℝ)).mp (contains.1.trans contains.2)
  have d0 : 0 ≤ distance q := le_max_left _ _
  have small : (distance q:ℝ) ≤ |p-pstar| := by
    unfold distance; push_cast
    apply max_le (abs_nonneg _)
    apply max_le
    · linarith only [star_bracket.1,contains.2,neg_le_abs (p-pstar)]
    · linarith only [star_bracket.2,contains.1,le_abs_self (p-pstar)]
  have ds := pow_le_pow_left₀ ((Rat.cast_nonneg (K:=ℝ)).mpr d0) small 2
  rw [sq_abs] at ds
  have price := quiet_refined_squared_distance positive law quiet
  have lower : (N:ℝ)*((616/25)*(distance q:ℝ)^2) ≤ (n:ℝ)*supportGapDefect P :=
    mul_le_mul (by exact_mod_cast hn) ((mul_le_mul_of_nonneg_left ds (by norm_num : (0:ℝ) ≤ 616/25)).trans price)
      (by positivity) (Nat.cast_nonneg n)
  have permitted : (N:ℚ)*(616/25)*(distance q)^2 ≤ 19*a.row.bounds.defect := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    linarith only [lower,paid]
  have hp := law.real_positive_weight_mem_Ioo
  have identity : thirdAbsoluteMoment P = rhoB p :=
    (congrArg thirdAbsoluteMoment (binary_of_nonpositive_noise positive law quiet)).trans
      (thirdAbsoluteMoment_standardizedBernoulli p hp)
  let v := p*(1-p)
  have vp : 0 < v := mul_pos hp.1 (sub_pos.mpr hp.2)
  have numerator : rhoB p * Real.sqrt v = 1-2*v := by
    unfold rhoB v; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr vp).ne']; ring
  have eq : v*(thirdAbsoluteMoment P*thirdAbsoluteMoment P) = (1-2*v)*(1-2*v) := by
    rw [identity,←numerator]
    nlinarith only [Real.sq_sqrt vp.le,show (Real.sqrt v)^2*(rhoB p)^2=v*(rhoB p)^2 by rw [Real.sq_sqrt vp.le]]
  have var := RationalRange.bernoulli_sound contains
  have num : (flip q.bernoulliVariance).Contains (1-2*v) := by
    change ((1-2*q.bernoulliVariance.hi:ℚ):ℝ) ≤ _ ∧ _ ≤ ((1-2*q.bernoulliVariance.lo:ℚ):ℝ)
    push_cast
    constructor <;> linarith only [var.1,var.2]
  have mr := actual.1.firstMoments.moments.1
  have product := intervalProduct_mem var (intervalProduct_mem mr mr)
  have compatible := common_point (eq ▸ product) (intervalProduct_mem num num)
  simp only [excludesInterval,decide_eq_false (not_lt_of_ge ordered),decide_eq_false (not_lt_of_ge permitted),
    Bool.false_or,compatible]

theorem mass_of_check {N n : ℕ} (hn : N ≤ n) (positive : 0 < n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P) (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0)
    {a : ProjectedCell} (actual : a.Contains P H) (paid : (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ))
    {target : RationalRange} (test : checks N target a) : target.Contains (P (Ioi 0):ℝ) := by
  have mass := signed_mass_contains positive law quiet actual
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
  constructor
  · by_contra! h
    have inSide : (RationalRange.mk (signedMass a).lo (min (signedMass a).hi target.lo)).Contains (P (Ioi 0):ℝ) := by
      exact ⟨mass.1,by simpa only [Rat.cast_min] using le_min mass.2 h.le⟩
    exact Bool.noConfusion (left.symm.trans (excludesInterval_impossible hn positive law quiet actual paid inSide))
  · by_contra! h
    have inSide : (RationalRange.mk (max (signedMass a).lo target.hi) (signedMass a).hi).Contains (P (Ioi 0):ℝ) := by
      exact ⟨by simpa only [Rat.cast_max] using max_le mass.1 h.le,mass.2⟩
    exact Bool.noConfusion (right.symm.trans (excludesInterval_impossible hn positive law quiet actual paid inSide))

end Sharp.UniformTail.QuietWindow
#print axioms Sharp.UniformTail.QuietWindow.mass_of_check
