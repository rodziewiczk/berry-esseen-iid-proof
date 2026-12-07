module

public import BerryEsseen.Certificates.StationaryLowPanels

/-! # Remainder prices for sample sizes 421–700

Splitting the reciprocal square root at 1/23 offsets the wider signed bounds
on the seventh-order logarithmic coefficients. The panel width and the
conserved signed residual are the same as in the cover above 700. -/

@[expose] public section
namespace BerryEsseen.StationaryPanels
open Set

/-- The smaller sample-size floor pays for distance with coefficient 875. -/
def LowBox.Margin625 (B : LowBox) (cap : ℕ) : Prop :=
  ((2/5:ℚ)*((cap:ℚ)/100)+2/25)/25+1/500 < B.deficit+875*B.costDistance^2

instance (B : LowBox) (cap : ℕ) : Decidable (B.Margin625 cap) := by
  unfold LowBox.Margin625
  infer_instance

/-- Two time slabs keep the signed panel enclosure tight at smaller sample sizes. -/
inductive ShortBand where
  | lower
  | upper

def ShortBand.time : ShortBand → DInterval
  | .lower => band 2051 2300 47173  -- [1/23, 100/2051]
  | .upper => band 23 27 621        -- [1/27, 1/23]

def ShortBand.root : ShortBand → ℚ
  | .lower => 2051/100
  | .upper => 23

def ShortBand.weight : ShortBand → ℚ
  | .lower => (7/5)*421
  | .upper => (7/5)*529

def LowBox.ShortMargin (B : LowBox) (w : ShortBand) (cap : ℕ) : Prop :=
  ((2/5:ℚ)*((cap:ℚ)/100)+2/25)/w.root+1/500 < B.deficit+w.weight*B.costDistance^2

instance (B : LowBox) (w : ShortBand) (cap : ℕ) : Decidable (B.ShortMargin w cap) := by
  unfold LowBox.ShortMargin
  infer_instance

def shortLogRanges (w : ShortBand) (B : LowBox) (U : DInterval) : DInterval × DInterval :=
  let base := (band 1 1 6).neg
  let plus := ((((DInterval.ofNat 1).sub B.prob).mul B.sigma).mul U).mul w.time
  let minus := ((B.prob.mul B.sigma).mul U).mul w.time
  (base.add ((band 14 25 175).mul plus), base.sub ((band 1 2 7).mul minus))

def shortPrice (w : ShortBand) (B : LowBox) (i : ℕ) :=
  let U := lowPanel i
  let es := shortLogRanges w B U
  residualUpper B.prob B.phase B.sigma w.time es.1 es.2 U

theorem shortPrice_sound (w : ShortBand) (B : LowBox) (i : ℕ) {p d s t a b u : ℝ}
    (hp : B.prob.mem p) (hd : B.phase.mem d) (hs : B.sigma.mem s) (ht : w.time.mem t)
    (ha : a ∈ Icc (2/25:ℝ) (1/7)) (hb : b ∈ Icc (1/7:ℝ) (2/7))
    (hu : (lowPanel i).mem u) :
    residual (coefficients p d s t (-1/6+a*((1-p)*s*u*t)) (-1/6+b*(-(p*s*u*t))))
      t u (Real.exp (-u^2/2)) (51/50*Real.exp (-(11/25)*u^2)) ≤
        (shortPrice w B i:ℝ)/prawitzGridScale := by
  have base := DInterval.mem_neg (band_mem (lo:=1) (hi:=1) (den:=6) (by decide)
    (x:=1/6) (by norm_num [Set.mem_Icc]))
  have A := band_mem (lo:=14) (hi:=25) (den:=175) (by decide) (x:=a)
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have C := band_mem (lo:=1) (hi:=2) (den:=7) (by decide) (x:=b)
    ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  have x := DInterval.mem_mul (DInterval.mem_mul
    (DInterval.mem_mul (DInterval.mem_sub (DInterval.mem_ofNat 1) hp) hs) hu) ht
  have z := DInterval.mem_mul (DInterval.mem_mul (DInterval.mem_mul hp hs) hu) ht
  apply residualUpper_sound hp hd hs ht _ _ hu
  · simpa only [shortLogRanges,Nat.cast_one,neg_div] using DInterval.mem_add base (DInterval.mem_mul A x)
  · simpa only [shortLogRanges,Nat.cast_one,neg_div,mul_neg,sub_eq_add_neg] using
      DInterval.mem_sub base (DInterval.mem_mul C z)

def shortTotal (w : ShortBand) (B : LowBox) : ℕ → ℤ
  | 0 => 0
  | i+1 => shortTotal w B i + shortPrice w B i

/-- Compatibility names for the upper time slab. -/
abbrev midTime := ShortBand.time .upper
abbrev midLogRanges := shortLogRanges .upper
abbrev midPrice := shortPrice .upper
abbrev midTotal := shortTotal .upper

theorem midPrice_sound (B : LowBox) (i : ℕ) {p d s t a b u : ℝ}
    (hp : B.prob.mem p) (hd : B.phase.mem d) (hs : B.sigma.mem s) (ht : midTime.mem t)
    (ha : a ∈ Icc (2/25:ℝ) (1/7)) (hb : b ∈ Icc (1/7:ℝ) (2/7))
    (hu : (lowPanel i).mem u) :
    residual (coefficients p d s t (-1/6+a*((1-p)*s*u*t)) (-1/6+b*(-(p*s*u*t))))
      t u (Real.exp (-u^2/2)) (51/50*Real.exp (-(11/25)*u^2)) ≤
        (midPrice B i:ℝ)/prawitzGridScale :=
  shortPrice_sound .upper B i hp hd hs ht ha hb hu

end BerryEsseen.StationaryPanels
