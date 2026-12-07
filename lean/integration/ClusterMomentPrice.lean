module

public import integration.NineClusterSteps
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Enclose an original moment using a tangent, a chord and the two
variance prices from the last inner iteration. This works also when
the Bernoulli moment or a residual coefficient changes sign. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

inductive Degree where
  | two | three | four
  deriving DecidableEq

def Degree.power : Degree → ℚ
  | .two => 1 | .three => 3/2 | .four => 2

def Degree.halfPower : Degree → ℚ → RationalRange
  | .two, x => ⟨x,x⟩
  | .three, x => ⟨x*RationalRoot.lower x,x*RationalRoot.upper x⟩
  | .four, x => ⟨x^2,x^2⟩

theorem Degree.halfPower_sound (j : Degree) {x : ℚ} (hx : 0 ≤ x) :
    (j.halfPower x).Contains ((x:ℝ)^(j.power:ℝ)) := by
  have real0 : (0:ℝ) ≤ x := by exact_mod_cast hx
  cases j with
  | two => simp [halfPower,power,RationalRange.Contains]
  | four => simp [halfPower,power,RationalRange.Contains]
  | three =>
    obtain ⟨l,sq,u,gt⟩ := RationalRoot.brackets hx
    have ls : (RationalRoot.lower x:ℝ) ≤ Real.sqrt (x:ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast sq)
    have rs : Real.sqrt (x:ℝ) ≤ (RationalRoot.upper x:ℝ) :=
      (Real.sqrt_le_left (by exact_mod_cast u.le)).mpr (by exact_mod_cast gt.le)
    unfold halfPower power RationalRange.Contains
    push_cast; rw [rpow_three_halves_eq_mul_sqrt real0]
    exact ⟨mul_le_mul_of_nonneg_left ls real0,mul_le_mul_of_nonneg_left rs real0⟩

def Degree.chord (j : Degree) (T : ℚ) :=
  if T = 0 then j.power else (1-(j.halfPower (1-T)).hi)/T

theorem Degree.slopes (j : Degree) {T : ℚ} {θ : ℝ} (var0 : 0 ≤ θ)
    (cap : θ ≤ (T:ℝ)) (one : T ≤ 1) :
    1-(j.power:ℝ)*θ ≤ (1-θ)^(j.power:ℝ) ∧ (1-θ)^(j.power:ℝ) ≤ 1-(j.chord T:ℝ)*θ := by
  have t1 : (T:ℝ) ≤ 1 := by exact_mod_cast one
  have pow1 : (1:ℝ) ≤ j.power := by cases j <;> norm_num [power]
  have lower := one_add_mul_self_le_rpow_one_add (by linarith only [cap,t1] : -1 ≤ -θ) pow1
  refine ⟨by simpa only [sub_eq_add_neg,mul_neg,neg_mul] using lower,?_⟩
  by_cases zero : T = 0
  · subst T; rw [Rat.cast_zero] at cap
    have eq := le_antisymm cap var0
    simp [eq]
  have tpos : (0:ℝ) < T := by
    apply lt_of_le_of_ne (var0.trans cap); exact (by exact_mod_cast Ne.symm zero)
  let w := θ/(T:ℝ)
  have w0 : 0 ≤ w := div_nonneg var0 tpos.le
  have w1 : w ≤ 1 := (div_le_one tpos).mpr cap
  have cancel : w*(T:ℝ) = θ := div_mul_cancel₀ _ tpos.ne'
  have convex := (convexOn_rpow pow1).2 (x:=(1:ℝ)) (y:=1-(T:ℝ))
    (show (0:ℝ) ≤ 1 by norm_num) (sub_nonneg.mpr t1)
    (sub_nonneg.mpr w1) w0 (sub_add_cancel _ _)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at convex
  rw [show 1-w+w*(1-(T:ℝ)) = 1-θ by linarith only [cancel]] at convex
  have endp := (j.halfPower_sound (sub_nonneg.mpr one)).2
  rw [Rat.cast_sub,Rat.cast_one] at endp
  have top := convex.trans (add_le_add_right (mul_le_mul_of_nonneg_left endp w0) _)
  unfold chord; rw [ite_eq_right zero]; push_cast
  apply top.trans_eq; dsimp only [w]; ring

def StripData.variancePrice (s : StripData) (a : Geometry) (pos neg : ℚ) :=
  let c := s.prices a
  (s.defect-c.base)*max 0 (max (pos/c.positive) (neg/c.negative))

theorem StripData.variancePrice_sound {s : StripData} {a : Geometry} {P : ProbabilityMeasure ℝ}
    {g : BoundedSupportGap P} (data : s.Contains P) (step : RoundBounds s a g)
    (pos : 0 < (s.prices a).positive) (neg : 0 < (s.prices a).negative) (u v : ℚ) :
    (u:ℝ)*posCondVariance P+(v:ℝ)*negCondVariance P ≤ (s.variancePrice a u v:ℝ) := by
  let c := s.prices a
  let k := max 0 (max (u/c.positive) (v/c.negative))
  have k0 : 0 ≤ k := le_max_left _ _
  have up : u ≤ k*c.positive := (div_le_iff₀ pos).mp ((le_max_left _ _).trans (le_max_right _ _))
  have vn : v ≤ k*c.negative := (div_le_iff₀ neg).mp ((le_max_right _ _).trans (le_max_right _ _))
  have sum := step.paid.variances.trans (sub_le_sub_right data.defect _)
  change _ ≤ (((s.defect-c.base)*k:ℚ):ℝ)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left sum (by exact_mod_cast k0 : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_right (by exact_mod_cast up : (u:ℝ) ≤ (k:ℝ)*c.positive) (posCondVariance_nonneg P),
    mul_le_mul_of_nonneg_right (by exact_mod_cast vn : (v:ℝ) ≤ (k:ℝ)*c.negative) (negCondVariance_nonneg P)]

def StripData.momentBand (s : StripData) (a : Geometry) (j : Degree) (base pos neg : RationalRange) : RationalRange :=
  let slope := j.chord (s.next a).theta
  let low := min (j.power*base.hi) (slope*base.hi)
  let high := max (j.power*base.lo) (slope*base.lo)
  ⟨base.lo-s.variancePrice a (high-pos.lo) (high-neg.lo),
   base.hi+s.variancePrice a (pos.hi-low) (neg.hi-low)⟩

/-- Multiply a nonnegative reference scale by a signed endpoint.
Either end of the slope interval may govern the product. -/
private theorem product_slopes {θ f p c b : ℝ} (θ0 : 0 ≤ θ)
    (lower : 1-p*θ ≤ f) (upper : f ≤ 1-c*θ) :
    b-max (p*b) (c*b)*θ ≤ f*b ∧ f*b ≤ b-min (p*b) (c*b)*θ := by
  rcases le_total 0 b with h | h
  · constructor
    · linarith only [mul_le_mul_of_nonneg_right lower h,mul_le_mul_of_nonneg_right (le_max_left (p*b) (c*b)) θ0]
    · linarith only [mul_le_mul_of_nonneg_right upper h,mul_le_mul_of_nonneg_right (min_le_right (p*b) (c*b)) θ0]
  · constructor
    · linarith only [mul_le_mul_of_nonpos_right upper h,mul_le_mul_of_nonneg_right (le_max_right (p*b) (c*b)) θ0]
    · linarith only [mul_le_mul_of_nonpos_right lower h,mul_le_mul_of_nonneg_right (min_le_left (p*b) (c*b)) θ0]

theorem StripData.momentBand_sound {s : StripData} {a : Geometry} {P : ProbabilityMeasure ℝ}
    {g : BoundedSupportGap P} (law : StandardizedLaw P) (data : s.Contains P) (step : RoundBounds s a g)
    (posPrice : 0 < (s.prices a).positive) (negPrice : 0 < (s.prices a).negative) (cap : (s.next a).theta ≤ 1)
    (j : Degree) {base pos neg : RationalRange} {B X : ℝ} (binary : base.Contains B)
    (resid : let f := (1-totalCondVariance P)^(j.power:ℝ)
      (pos.lo:ℝ)*posCondVariance P+(neg.lo:ℝ)*negCondVariance P ≤ X-f*B ∧
      X-f*B ≤ (pos.hi:ℝ)*posCondVariance P+(neg.hi:ℝ)*negCondVariance P) :
    (s.momentBand a j base pos neg).Contains X := by
  let θ := totalCondVariance P
  let T := (s.next a).theta
  let f := (1-θ)^(j.power:ℝ)
  let hi := max (j.power*base.lo) (j.chord T*base.lo)
  let lo := min (j.power*base.hi) (j.chord T*base.hi)
  have θ0 : 0 ≤ θ := totalCondVariance_nonneg P
  have f0 : 0 ≤ f := Real.rpow_nonneg (sub_nonneg.mpr law.totalCondVariance_lt_one.le) _
  obtain ⟨lower,upper⟩ := j.slopes θ0 step.next.variance cap
  have l := (product_slopes (b:=(base.lo:ℝ)) θ0 lower upper).1.trans (mul_le_mul_of_nonneg_left binary.1 f0)
  have u := (mul_le_mul_of_nonneg_left binary.2 f0).trans (product_slopes (b:=(base.hi:ℝ)) θ0 lower upper).2
  have L : (base.lo:ℝ)-(hi:ℝ)*θ ≤ f*B := by simpa only [hi,Rat.cast_max,Rat.cast_mul] using l
  have U : f*B ≤ (base.hi:ℝ)-(lo:ℝ)*θ := by simpa only [lo,Rat.cast_min,Rat.cast_mul] using u
  have lc := s.variancePrice_sound data step posPrice negPrice (hi-pos.lo) (hi-neg.lo)
  have uc := s.variancePrice_sound data step posPrice negPrice (pos.hi-lo) (neg.hi-lo)
  rw [Rat.cast_sub,Rat.cast_sub] at lc uc
  have id : posCondVariance P+negCondVariance P = θ := law.posCondVariance_add_negCondVariance
  change (pos.lo:ℝ)*_+(neg.lo:ℝ)*_ ≤ X-f*B ∧ X-f*B ≤ (pos.hi:ℝ)*_+(neg.hi:ℝ)*_ at resid
  constructor
  · change ((base.lo-s.variancePrice a (hi-pos.lo) (hi-neg.lo):ℚ):ℝ) ≤ X
    rw [Rat.cast_sub]; linarith only [L,lc,resid.1,congrArg (fun x : ℝ => (hi:ℝ)*x) id]
  · change X ≤ ((base.hi+s.variancePrice a (pos.hi-lo) (neg.hi-lo):ℚ):ℝ)
    rw [Rat.cast_add]; linarith only [U,uc,resid.2,congrArg (fun x : ℝ => (lo:ℝ)*x) id]

end Sharp.ClusterSide
