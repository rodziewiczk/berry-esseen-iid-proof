module

public import Sharp.FourierPrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Rational bounds used for the Fourier integral above frequency 4/5.
The scale and decayAt n depend on the number of summands. -/

@[expose] public section
namespace Sharp.HighFrequency

def down (x : ℚ) (scale : ℕ) : ℚ := (⌊x*scale⌋ : ℚ)/scale
def up (x : ℚ) (scale : ℕ) : ℚ := -down (-x) scale

theorem down_le (x : ℚ) {k : ℕ} (hk : 0 < k) : down x k ≤ x :=
  (div_le_iff₀ (by exact_mod_cast hk : (0:ℚ) < k)).mpr (Int.floor_le _)

theorem le_up (x : ℚ) {k : ℕ} (hk : 0 < k) : x ≤ up x k :=
  neg_le_neg_iff.mp (by simpa [up] using down_le (-x) hk)

def exponential (x : ℚ) : ℚ :=
  let y := down (min 64 x) (10^6)
  let total := ∑ j ∈ Finset.range 45, y^j/(j.factorial:ℚ)
  up (1/total) (10^13)

def decayAt (n : ℕ) (rate : ℚ) : ℚ :=
  if 1 ≤ 2*(n:ℚ)*rate then RationalRoot.upper (n:ℚ) * exponential ((n:ℚ)*rate)
  else
    let root := RationalRoot.lower (16/3*rate)
    if 0 < root then 1/root else RationalRoot.upper (n:ℚ)

def tailFactor (x : ℚ) : ℚ := (x+2)/(x^2+4*x+2)

def gaussianAt (n : ℕ) (fourth : ℚ) : ℚ :=
  let t := LowFrequency.cutoff
  decayAt n (t^2/2)*(tailFactor ((n:ℚ)*t^2/2)/(2*t^2)+RationalRoot.upper (fourth-1)/(6*t))

structure PeriodPrices where
  mass : ℚ
  second : ℚ

def periodPricesAt (n : ℕ) (alpha : ℚ) : PeriodPrices :=
  let s := (n:ℚ)*alpha
  let common := RationalRoot.upper ((22/7)/(8*alpha))
  let outer := decayAt n (alpha/2)
  ⟨common+outer*min (1/2) (1/s),
   common/(16*s)+outer*min (7/96) (1/(16*s)+3/(8*s^2))⟩

def positivePeriodsAt (n : ℕ) (alpha pairSecond : ℚ) : ℚ :=
  let p := periodPricesAt n alpha
  pairSecond/(4*(333/106)^2)*((1203/1000)*p.mass + (340/27)*(1038/1000)*p.second)

def chordAngle (τ d : ℚ) : ℚ := min (333/212) (τ*d/2)
def chordBottom (τ d : ℚ) : ℚ :=
  let x := chordAngle τ d
  (x*(1-x^2/6))^2

def principalPeriodAt (n : ℕ) (alpha distance t : ℚ) : ℚ :=
  let longest := (22/7)/distance
  if t < longest then
    let bottom := chordBottom t distance
    let slope := (1-bottom)/(longest^2-t^2)
    decayAt n (alpha*bottom)*tailFactor ((n:ℚ)*alpha*slope*t^2)/(2*t^2)
  else 0

def periodsFromAt (n : ℕ) (alpha pairSecond distance t : ℚ) : ℚ :=
  positivePeriodsAt n alpha pairSecond + principalPeriodAt n alpha distance t

def arcPriceAt (n : ℕ) (K rootLo rootHi lo hi : ℚ) : ℚ :=
  let x := max 0 (min (lo*rootLo/2) (min (333/106-hi*rootHi/2) (333/212)))
  let sine := x*(1-x^2/6+x^4/120-x^6/5040)
  let loss := 4*sine^2/K
  decayAt n (loss/2+loss^2/4)*(1/lo^2-1/hi^2)/2

def firstArcAt (n : ℕ) (fourth stop : ℚ) : Option ℚ :=
  let K := fourth+3
  let lo := RationalRoot.lower K
  let hi := RationalRoot.upper K
  if stop*hi < 2*(333/106) then
    let start := LowFrequency.cutoff
    let edge (j : ℕ) := start+(stop-start)*j/24
    some (up (∑ j ∈ Finset.range 24, arcPriceAt n K lo hi (edge j) (edge (j+1))) (10^9))
  else none

def refinePeriodPriceAt (n : ℕ) (alpha pairSecond distance fourth saved stop : ℚ) : ℚ :=
  match firstArcAt n (up fourth 16) stop with
  | none => saved
  | some arc => min saved (arc+up (periodsFromAt n alpha pairSecond distance stop) (10^9))

def wholePeriodsAt (n : ℕ) (alpha pairSecond distance fourth : ℚ) : ℚ :=
  let direct := periodsFromAt n alpha pairSecond distance LowFrequency.cutoff
  let best := ([3/2,2,5/2] : List ℚ).foldl (refinePeriodPriceAt n alpha pairSecond distance fourth) direct
  up best (10^9) + gaussianAt n fourth

def unconditionalAt (n : ℕ) (fourth : ℚ) : ℚ :=
  let d : ℚ := 3/4
  let h := 2-d^2
  let V := 2*fourth+2
  wholePeriodsAt n (h^2/(V+h^2)) (2+V/h) d fourth

abbrev decay := decayAt 15
abbrev gaussian := gaussianAt 15
abbrev periodPrices := periodPricesAt 15
abbrev positivePeriods := positivePeriodsAt 15
abbrev principalPeriod := principalPeriodAt 15
abbrev periodsFrom := periodsFromAt 15
abbrev arcPrice := arcPriceAt 15
abbrev firstArc := firstArcAt 15
abbrev refinePeriodPrice := refinePeriodPriceAt 15
abbrev wholePeriods := wholePeriodsAt 15
abbrev unconditional := unconditionalAt 15

end Sharp.HighFrequency
