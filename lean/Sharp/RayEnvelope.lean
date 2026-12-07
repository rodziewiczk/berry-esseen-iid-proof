module

public import Sharp.QuinticRange
public import Mathlib.Tactic.Linarith

/-! Polynomial part of the one-sided support test at a fixed sample size.
On the known interval [radius,13/3] the fourth-order Gaussian cap has
four polynomial branches. One Horner bound covers each whole branch. -/

@[expose] public section
namespace Sharp.SupportRay

def density : ℚ := 39895/100000
def score : ℚ := 819/2000
def direction (positive : Bool) : ℚ := if positive then 1 else -1

def leading (positive branch : Bool) : ℚ :=
  direction positive * (if branch then density else -density/2)

/-- The square-root bounds are explicit rational witnesses for the preceding
sample size and the change in normalization between the two sample sizes. -/
structure Envelope where
  previous : ℕ
  scale : ℚ
  root : ℚ

namespace Envelope

def excess (e : Envelope) : ℚ := (e.previous+1:ℚ)*(e.scale-1)-1/2
def fifthError (e : Envelope) : ℚ := (6/5)/(120*(e.previous:ℚ))
def varianceError (e : Envelope) : ℚ := (51/20)/(48*(e.previous:ℚ)*e.root)
def nextCoeff (e : Envelope) (branch : Bool) : ℚ :=
  (if branch then 16/25 else -16/25)/(24*e.root)

noncomputable def inner (e : Envelope) (positive : Bool) (x : ℝ) : ℝ :=
  let a := (direction positive:ℝ)*(x^3-3*x)/6
  let w := x^4-6*x^2+3
  max ((density:ℝ)*a) (-(density:ℝ)*a/2)
    + (e.nextCoeff true:ℝ)*|w| + e.fifthError*(x^5+15*x) + e.varianceError*(3*x^2-2)

noncomputable def gaussianCap (e : Envelope) (positive : Bool) (x : ℝ) : ℝ := (e.scale:ℝ)^3 * e.inner positive x

noncomputable def momentCap (e : Envelope) (rho beta : ℚ) (x : ℝ) : ℝ :=
  -x^3+(3/2:ℝ)*rho*x^2+3*beta*x+(rho:ℝ)*e.excess

def polynomial (e : Envelope) (positive lead next : Bool) (rho beta : ℚ) : Quintic :=
  let S := e.scale^3
  let a := leading positive lead
  let b := e.nextCoeff next
  ⟨S*(3*b-2*e.varianceError)+score*rho*e.excess,
   S*(-a/2+15*e.fifthError)+3*score*beta, S*(-6*b+3*e.varianceError)+3/2*score*rho,
   S*a/6-score,S*b,S*e.fifthError⟩

def check (e : Envelope) (positive : Bool) (rho beta radius : ℚ) : Bool :=
  decide (1 ≤ radius ∧ radius ≤ 13/3) &&
    [true,false].all (fun a => [true,false].all (fun b =>
      decide ((e.polynomial positive a b rho beta).upper radius (13/3) < 0)))

private theorem four_branches (e : Envelope) {positive : Bool} (rho beta : ℚ) (x : ℝ) :
    ∃ a b : Bool, e.gaussianCap positive x + (score:ℝ)*e.momentCap rho beta x =
      (e.polynomial positive a b rho beta).eval x := by
  let t := (direction positive:ℝ)*(x^3-3*x)/6
  let w := x^4-6*x^2+3
  obtain ⟨a,ha⟩ : ∃ a : Bool, max ((density:ℝ)*t) (-(density:ℝ)*t/2) =
      (leading positive a:ℝ)*(x^3-3*x)/6 := by
    rcases le_total (-(density:ℝ)*t/2) ((density:ℝ)*t) with hl | hr
    · refine ⟨true,?_⟩
      rw [max_eq_left hl]; simp [leading,t]; ring
    · refine ⟨false,?_⟩
      rw [max_eq_right hr]; simp [leading,t]; ring
  obtain ⟨b,hb⟩ : ∃ b : Bool, (e.nextCoeff true:ℝ)*|w| = (e.nextCoeff b:ℝ)*w := by
    rcases le_total 0 w with h | h
    · exact ⟨true,by rw [abs_of_nonneg h]⟩
    · refine ⟨false,?_⟩
      rw [abs_of_nonpos h]
      have flip : e.nextCoeff false = -e.nextCoeff true := by simp [nextCoeff, neg_div]
      rw [flip,Rat.cast_neg]; ring
  refine ⟨a,b,?_⟩
  unfold gaussianCap inner
  change (e.scale:ℝ)^3 * (max _ _ + (e.nextCoeff true:ℝ)*|w| + _ + _) + _ = _
  rw [ha,hb]
  unfold Quintic.eval polynomial momentCap
  dsimp only [w]
  push_cast
  ring

theorem sound {e : Envelope} {positive : Bool} {rho beta radius : ℚ} (h : e.check positive rho beta radius)
    {x : ℝ} (hl : (radius:ℝ) ≤ x) (hh : x ≤ 13/3) :
    e.gaussianCap positive x + (score:ℝ)*e.momentCap rho beta x < 0 := by
  obtain ⟨_,checks⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b,eq⟩ := e.four_branches (positive := positive) rho beta x
  have mem (q : Bool) : q ∈ [true,false] := by cases q <;> simp
  have low := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checks a (mem a)) b (mem b))
  rw [eq]
  exact ((e.polynomial positive a b rho beta).eval_le_upper hl
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hh : x ≤ ((13/3:ℚ):ℝ))).trans_lt
    (by exact_mod_cast low)

end Envelope
end Sharp.SupportRay
