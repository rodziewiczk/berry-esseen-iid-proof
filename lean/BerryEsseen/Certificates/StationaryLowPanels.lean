module

public import BerryEsseen.Certificates.StationaryBinomialPanels

/-! # Local parameter bounds for the finite binomial remainder

Each box bounds the sign probability, the displacement of the count below
its mean, and the inverse standard deviation. Localizing the last quantity
prevents a loss of accuracy in the sixth powers in the logarithmic remainder.
The integration interval [0,73/8] has 876 equal panels.
-/

@[expose] public section
namespace BerryEsseen.StationaryPanels
open Set

structure LowBox where
  pLo : ℕ
  pHi : ℕ
  dLo : ℕ
  dHi : ℕ
  sLo : ℕ
  sHi : ℕ

def LowBox.prob (B : LowBox) := band B.pLo B.pHi 1000
def LowBox.phase (B : LowBox) := (band B.dLo B.dHi 1000).neg
def LowBox.sigma (B : LowBox) := band B.sLo B.sHi 10000

/-- Squaring at the two probability endpoints checks the inverse
standard deviation on the entire cell, since p(1-p) increases here. -/
def LowBox.SigmaValid (B : LowBox) : Prop :=
  let l := (B.pLo:ℚ)/1000
  let h := (B.pHi:ℚ)/1000
  ((B.sLo:ℚ)/10000)^2*h*(1-h) ≤ 1 ∧ 1 ≤ ((B.sHi:ℚ)/10000)^2*l*(1-l)

def LowBox.costDistance (B : LowBox) : ℚ :=
  max 0 (max (41886/100000-(B.pHi:ℚ)/1000) ((B.pLo:ℚ)/1000-41887/100000))

/-- The completed-square bound is sharper on the two nested central strips. -/
def LowBox.deficit (B : LowBox) : ℚ :=
  if 416 ≤ B.pLo ∧ B.pHi ≤ 422 then 27/1000
  else if 408 ≤ B.pLo ∧ B.pHi ≤ 430 then 26/1000
  else 25/1000

/-- Sufficient room for the integration error and the required 1/(500n)
at every sample size from 700. The distance term is the loss in the
first-order coefficient away from the Esseen weight. -/
def LowBox.Margin (B : LowBox) (cap : ℕ) : Prop :=
  ((2/5:ℚ)*((cap:ℚ)/100)+2/25)/(529/20)+1/500 < B.deficit+980*B.costDistance^2

instance (B : LowBox) : Decidable B.SigmaValid := by unfold LowBox.SigmaValid; infer_instance
instance (B : LowBox) (cap : ℕ) : Decidable (B.Margin cap) := by unfold LowBox.Margin; infer_instance

/-- For 700 ≤ n ≤ 2,916, the variable 1/√n lies in [1/54,20/529]. -/
def lowTime := band 529 1080 28566
def lowPanel (i : ℕ) := band i (i+1) 96

def lowLogRanges (B : LowBox) (U : DInterval) : DInterval × DInterval :=
  let base := (band 1 1 6).neg
  let plus := ((((DInterval.ofNat 1).sub B.prob).mul B.sigma).mul U).mul lowTime
  let minus := ((B.prob.mul B.sigma).mul U).mul lowTime
  (base.add ((band 7 10 70).mul plus), base.sub ((band 3 5 21).mul minus))

def lowPrice (B : LowBox) (i : ℕ) :=
  let U := lowPanel i
  let es := lowLogRanges B U
  residualUpper B.prob B.phase B.sigma lowTime es.1 es.2 U

theorem lowPrice_sound (B : LowBox) (i : ℕ) {p d s t a b u : ℝ}
    (hp : B.prob.mem p) (hd : B.phase.mem d) (hs : B.sigma.mem s) (ht : lowTime.mem t)
    (ha : a ∈ Icc (1/10:ℝ) (1/7)) (hb : b ∈ Icc (1/7:ℝ) (5/21))
    (hu : (lowPanel i).mem u) :
    residual (coefficients p d s t (-1/6+a*((1-p)*s*u*t)) (-1/6+b*(-(p*s*u*t))))
      t u (Real.exp (-u^2/2)) (51/50*Real.exp (-(11/25)*u^2)) ≤
        (lowPrice B i:ℝ)/prawitzGridScale := by
  have base := DInterval.mem_neg (band_mem (lo:=1) (hi:=1) (den:=6) (by decide)
    (x:=1/6) (by norm_num [Set.mem_Icc]))
  have A := band_mem (lo:=7) (hi:=10) (den:=70) (by decide) (x:=a)
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have C := band_mem (lo:=3) (hi:=5) (den:=21) (by decide) (x:=b)
    ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have x := DInterval.mem_mul (DInterval.mem_mul
    (DInterval.mem_mul (DInterval.mem_sub (DInterval.mem_ofNat 1) hp) hs) hu) ht
  have z := DInterval.mem_mul (DInterval.mem_mul (DInterval.mem_mul hp hs) hu) ht
  apply residualUpper_sound hp hd hs ht _ _ hu
  · simpa only [lowLogRanges,Nat.cast_one,neg_div] using DInterval.mem_add base (DInterval.mem_mul A x)
  · simpa only [lowLogRanges,Nat.cast_one,neg_div,mul_neg,sub_eq_add_neg] using
      DInterval.mem_sub base (DInterval.mem_mul C z)

def lowTotal (B : LowBox) : ℕ → ℤ
  | 0 => 0
  | i+1 => lowTotal B i + lowPrice B i

end BerryEsseen.StationaryPanels
