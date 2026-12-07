module

public import SmallMoments.TargetWindow

/-! A terminal interval uses the CDF bound at its right endpoint and the
normal CDF at its left endpoint. Adjacent intervals meet exactly. -/

@[expose] public section
open MeasureTheory BerryEsseen
namespace Sharp.SmallMoments.Compact

structure Span where
  right : ℤ
  anchor : ℚ

def spansPass (q : Target) (F : ℤ → ℤ) (box : Box) (d c : ℤ) :
    ℤ → List Span → Bool
  | left, [] => decide (q.H*d ≤ left)
  | left, s :: rest =>
    decide (left < s.right ∧ s.anchor ≤ q.arg ((left:ℚ)/d) ∧
      (F s.right:ℚ)/800000 ≤ max 0 (gaussianCDFRatLower 6 s.anchor) + q.allowance c box) &&
      spansPass q F box d c s.right rest

theorem bounds_of_spans (q : Target) (v : q.valid = true) {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (box : Box)
    (hr : thirdAbsoluteMoment P ∈ Set.Icc (momentUnits box.rLo) (momentUnits box.rHi))
    (F : ℤ → ℤ) {d c : ℤ} (hd : 0 < d)
    (known : ∀ i, chargedCDF P (cdfUnits c) q.n (threshold i d) ≤ cdfUnits (F i))
    (spans : List Span) (pass : spansPass q F box d c (q.L*d) spans = true) (t : ℝ) :
    rawSumCDF P q.n t - gaussianCDF (t / Real.sqrt q.n) ≤ (q.k:ℝ)*thirdAbsoluteMoment P := by
  by_cases out : t ≤ (q.L:ℝ) ∨ (q.H:ℝ) ≤ t
  · exact q.outside v law (Or.inr out)
  push Not at out
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  have init : threshold (q.L*d) d ≤ t := by
    simpa [threshold,pos.ne'] using out.1.le
  generalize he : q.L*d = left at init pass
  clear he
  induction spans generalizing left with
  | nil =>
    have last : (q.H:ℝ)*d ≤ left := by exact_mod_cast of_decide_eq_true pass
    have inside := (div_le_iff₀ pos).mp init
    exact False.elim ((not_le_of_gt (mul_lt_mul_of_pos_right out.2 pos)) (last.trans inside))
  | cons s rest ih =>
    obtain ⟨hit,next⟩ := Bool.and_eq_true_iff.mp pass
    by_cases beyond : threshold s.right d < t
    · exact ih s.right beyond.le next
    obtain ⟨_,anchor,price⟩ := of_decide_eq_true hit
    have a : (s.anchor:ℝ) ≤ (q.arg ((left:ℚ)/d):ℝ) := by exact_mod_cast anchor
    have ref := a.trans (q.arg_lower v _)
    push_cast only [Rat.cast_div,Rat.cast_intCast] at ref
    have normal := gaussianCDF_mono (ref.trans (div_le_div_of_nonneg_right init (Real.sqrt_nonneg _)))
    have lower := max_le (gaussianCDF_nonneg _) (gaussianCDFRatLower_le 6 s.anchor)
    have pay := (Rat.cast_le (K:=ℝ)).mpr price
    push_cast only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_add,Rat.cast_max,Rat.cast_zero] at pay
    have row := (charged_mono P (cdfUnits c) q.n (le_of_not_gt beyond)).trans (known s.right)
    have allowance := q.allowance_le c box hr
    unfold chargedCDF cdfUnits at row
    unfold cdfUnits at allowance
    linarith only [row,pay,lower,normal,allowance]

end Sharp.SmallMoments.Compact

namespace Sharp.SmallMoments.Target

open Compact

/-- The right endpoint of each plateau gives a candidate upper CDF value. -/
def thresholds : Staircase → List ℤ
  | .empty => []
  | .node l p r => thresholds l ++ p.h :: thresholds r

def intervals (q : Target) (d left : ℤ) : List ℤ → List Span
  | [] => []
  | right :: rest =>
    ⟨right, q.arg ((left:ℚ) / d)⟩ :: intervals q d right rest

def windows (q : Target) (g : Staircase) (d : ℤ) : List Span :=
  let lo := q.L * d
  let hi := q.H * d
  let inner := (thresholds g).filter fun x => lo < x && x < hi
  q.intervals d lo (inner ++ [hi])

/-- Check every gap and both prices. Soundness is independent of how the
intervals were chosen, even when the bounds share a threshold. -/
def finalPass (q : Target) (g : Staircase) (box : Box) (d c : ℤ) : Bool :=
  let height i := g.lookup i (SmallMoments.cap q.n c box.rLo)
  spansPass q height box d c (q.L * d) (q.windows g d)

end Sharp.SmallMoments.Target
