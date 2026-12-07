module

public import SmallMoments.Heights

/-! A stage stores only the right endpoints of constant CDF bounds.
The binary tree accelerates lookup. Soundness only uses the comparison
between the requested threshold and the chosen right endpoint. -/

@[expose] public section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

structure Point where
  h : ℤ
  u : ℤ
  witness : Option Witness
  deriving Repr

inductive Staircase where
  | empty
  | node (left : Staircase) (point : Point) (right : Staircase)
  deriving Repr

namespace Staircase

def lookup : Staircase → ℤ → ℤ → ℤ
  | .empty, _, fallback => fallback
  | .node left point right, i, fallback =>
      if i ≤ point.h then left.lookup i point.u else right.lookup i fallback

def All (hold : Point → Prop) : Staircase → Prop
  | .empty => True
  | .node left point right => hold point ∧ left.All hold ∧ right.All hold

theorem lookup_sound (g : Staircase) {F : ℤ → ℝ} (mono : Monotone F)
    (nodes : g.All (fun pt => F pt.h ≤ cdfUnits pt.u))
    (i fallback : ℤ) (bound : F i ≤ cdfUnits fallback) :
    F i ≤ cdfUnits (g.lookup i fallback) := by
  induction g generalizing fallback with
  | empty => exact bound
  | node left pt right ihL ihR =>
    obtain ⟨hit,L,R⟩ := nodes
    by_cases h : i ≤ pt.h
    · simpa only [lookup,ite_eq_left h] using ihL L pt.u ((mono h).trans hit)
    · simpa only [lookup,ite_eq_right h] using ihR R fallback bound

def pass (checkPoint : Point → Bool) : Staircase → Bool
  | .empty => true
  | .node left pt right => checkPoint pt && left.pass checkPoint && right.pass checkPoint

theorem pass_all (g : Staircase) (checkPoint : Point → Bool) (checked : g.pass checkPoint = true) :
    g.All (fun pt => checkPoint pt = true) := by
  induction g with
  | empty => trivial
  | node left pt right ihL ihR =>
    simp only [pass,Bool.and_eq_true] at checked
    exact ⟨checked.1.1,ihL checked.1.2,ihR checked.2⟩

theorem all_mono (g : Staircase) {F G : Point → Prop}
    (h : ∀ pt, F pt → G pt) (nodes : g.All F) : g.All G := by
  induction g with
  | empty => trivial
  | node left pt right ihL ihR =>
    exact ⟨h pt nodes.1,ihL nodes.2.1,ihR nodes.2.2⟩

end Staircase

def pointPass (box : Box) (prev : ℤ → ℤ) (m fuel : ℕ) (c d : ℤ) (pt : Point) : Bool :=
  match pt.witness with
  | none => cantelliPass (m+1) pt.h d c box.rLo pt.u
  | some w => rowPass w box c d pt.u fuel (heights prev m pt.h d c box.rLo)

theorem step {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (box : Box)
    (hg : (∫ x : ℝ, x^3 ∂(P : Measure ℝ)) ∈ Set.Icc (momentUnits box.gLo) (momentUnits box.gHi))
    (hr : thirdAbsoluteMoment P ∈ Set.Icc (momentUnits box.rLo) (momentUnits box.rHi))
    (prev : ℤ → ℤ) {m fuel : ℕ} {c d : ℤ} (hc : 0 ≤ c) (hd : 0 < d)
    (known : ∀ i, chargedCDF P (cdfUnits c) m (threshold i d) ≤ cdfUnits (prev i))
    (g : Staircase) (checked : g.pass (pointPass box prev m fuel c d) = true) : ∀ i,
    chargedCDF P (cdfUnits c) (m+1) (threshold i d) ≤ cdfUnits (g.lookup i (cap (m+1) c box.rLo)) := by
  intro i
  have mono : Monotone (fun k : ℤ => chargedCDF P (cdfUnits c) (m+1) (threshold k d)) := by
    intro a b hab
    apply charged_mono
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by exact_mod_cast hd.le)
  apply g.lookup_sound mono _ i _ (cap_sound (m+1) hc hr.1 _)
  apply g.all_mono _ (g.pass_all _ checked)
  intro pt hit
  cases eq : pt.witness with
  | none =>
    simp only [pointPass,eq] at hit
    exact cantelli_sound hP (by omega) hd hc hr.1 hit
  | some w =>
    simp only [pointPass,eq] at hit
    exact at_row hP box hg hr prev w hd hc known hit

end Sharp.SmallMoments
