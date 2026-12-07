module

public import Sharp.CountCover
public import Sharp.RationalRoot
public import Sharp.ReferenceChord
public import Sharp.EndpointCover
public import Sharp.CountPhase

/-! Enclosures used in both the binomial reference and its normalization
at the physical variance. The same displacement k+u-np is restricted
by the count rectangle and by the raw threshold H of its parent. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set Sharp.IidCounts
namespace Sharp

def CountRectangle.variance (r : CountRectangle) : RationalRange :=
  ⟨varianceMin r.probability.lo r.probability.hi,varianceMax r.probability.lo r.probability.hi⟩

def CountRectangle.massRangeAt (r : CountRectangle) (n : ℕ) : RationalRange :=
  let k := r.count
  let p := r.probability
  let f := ratBinomialMass n k
  ⟨min (f p.lo) (f p.hi),f (min p.hi (max p.lo (k/n:ℚ)))⟩

def CountRectangle.offsetAt (r : CountRectangle) (d : CountDomain) (n : ℕ) : RationalRange :=
  ⟨max (r.count-n*r.probability.hi) (d.displacement.lo-r.phase.hi),
   min (r.count-n*r.probability.lo) (d.displacement.hi-r.phase.lo)⟩

def CountRectangle.displacementAt (r : CountRectangle) (d : CountDomain) (n : ℕ) : RationalRange :=
  ⟨max d.displacement.lo ((r.offsetAt d n).lo+r.phase.lo),min d.displacement.hi ((r.offsetAt d n).hi+r.phase.hi)⟩

theorem CountRectangle.massRangeAt_sound {n : ℕ} {r : CountRectangle} {p : ℝ} (hp : r.probability.Contains p)
    (hl : 0 ≤ r.probability.lo) (hh : r.probability.hi ≤ 1) (hk : 0 < r.count) (hkn : r.count < n) :
    (r.massRangeAt n).Contains (binomialMass n r.count p) := by
  have zero : (0:ℝ) ≤ r.probability.lo := by exact_mod_cast hl
  have one : (r.probability.hi:ℝ) ≤ 1 := by exact_mod_cast hh
  have lo := min_binomialMass_le hkn.le zero one hp
  have hi := binomialMass_le_clamped hk hkn zero one hp
  simpa only [massRangeAt,RationalRange.Contains,mem_Icc,Rat.cast_min,Rat.cast_max,ratBinomialMass_cast,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_ofNat] using And.intro lo hi

theorem CountRectangle.windowAt_sound {n : ℕ} {r : CountRectangle} {d : CountDomain} (valid : d.check n)
    {P : ProbabilityMeasure ℝ} {H u : ℝ} (law : StandardizedLaw P)
    (prob : d.probability.Contains (p P)) (threshold : d.threshold.Contains H)
    (noise : (n:ℝ)*(totalVariance P-p P*(1-p P)) ≤ d.noise)
    (mass : r.probability.Contains (p P)) (phase : r.phase.Contains u)
    (coord : (r.count:ℝ)+u = n*p P+H/gap P) :
    (r.offsetAt d n).Contains (r.count-n*p P) ∧ (r.displacementAt d n).Contains (r.count+u-n*p P) := by
  have raw := CountDomain.displacement_sound valid law prob threshold noise
  have delta : (r.offsetAt d n).Contains (r.count-n*p P) := by
    change ((max _ _:ℚ):ℝ) ≤ _ ∧ _ ≤ ((min _ _:ℚ):ℝ)
    push_cast
    constructor
    · apply max_le <;> linarith only [mul_le_mul_of_nonneg_left mass.2 (Nat.cast_nonneg (α:=ℝ) n),coord,raw.1,phase.2]
    · apply le_min <;> linarith only [mul_le_mul_of_nonneg_left mass.1 (Nat.cast_nonneg (α:=ℝ) n),coord,raw.2,phase.1]
  refine ⟨delta,?_⟩
  change ((max _ _:ℚ):ℝ) ≤ _ ∧ _ ≤ ((min _ _:ℚ):ℝ)
  push_cast
  exact ⟨max_le (by linarith only [raw.1,coord]) (by linarith only [delta.1,phase.1]),
    le_min (by linarith only [raw.2,coord]) (by linarith only [delta.2,phase.2])⟩

theorem RationalRoot.real_bounds {x : ℚ} (h : 0 ≤ x) :
    (RationalRoot.lower x:ℝ) ≤ Real.sqrt (x:ℝ) ∧ Real.sqrt (x:ℝ) ≤ (RationalRoot.upper x:ℝ) := by
  obtain ⟨_,l,u,q⟩ := RationalRoot.brackets h
  have s := Real.sq_sqrt ((Rat.cast_nonneg (K:=ℝ)).mpr h)
  have L : (RationalRoot.lower x:ℝ)^2 ≤ x := by exact_mod_cast l
  have U : (x:ℝ) < (RationalRoot.upper x:ℝ)^2 := by exact_mod_cast q
  have pos : (0:ℝ) < RationalRoot.upper x := by exact_mod_cast u
  exact ⟨by nlinarith only [L,s,Real.sqrt_nonneg (x:ℝ)],by nlinarith only [U,s,pos]⟩

end Sharp
