module

public import SmallMoments.PackedRows
public import SmallMoments.RowList
public import SmallMoments.Controls

/-! With five draws the law need not have bounded support. In addition to
the two cubic comparisons on the interior, check both infinite rays.
A point with no cubic witness uses Cantelli's inequality instead. -/

@[expose] public section
namespace Sharp.SmallMoments.Five
open Compact

def packedPoint (a : HeightCode) (box : Box) (prev : ℤ → ℤ) (m : ℕ)
    (c d : ℤ) (p : Point) : Bool :=
  match p.witness with
  | none => cantelliPass (m+1) p.h d c box.rLo p.u
  | some w =>
    let H := heights prev m p.h d c box.rLo
    let due v := (v-p.u)*momentUnit + w.payment box
    w.rayPass c false (due H.left) && w.rayPass c true (due H.right) &&
      a.checkSide (w.side c d false) p.h d p.u (w.payment box) (-4*d) &&
      a.checkSide (w.side c d true) p.h d p.u (w.payment box) 0

theorem point_sound {a : HeightCode} {box : Box} {prev : ℤ → ℤ} {m fuel : ℕ}
    {c d : ℤ} {p : Point} (valid : a.Valid prev m) (hd : 0 < d)
    (size : 4*d ≤ (2:ℤ)^fuel) (checked : packedPoint a box prev m c d p) :
    pointPass box prev m fuel c d p = true := by
  cases eq : p.witness with
  | none => simpa only [pointPass, packedPoint, eq] using checked
  | some w =>
    simp only [packedPoint, eq, Bool.and_eq_true] at checked
    obtain ⟨⟨ends, neg⟩, pos⟩ := checked
    have lower := HeightCode.checkSide_sound valid hd size neg
    have upper := HeightCode.checkSide_sound valid hd size pos
    simp only [prior_eq prev m p.h d c box.rLo, neg_mul, neg_add_cancel,
      zero_add] at lower upper
    simp only [pointPass, eq, rowPass, Bool.and_eq_true, neg_mul]
    exact ⟨⟨ends, lower⟩, upper⟩

theorem check_draw {a : HeightCode} {box : Box} {prev : ℤ → ℤ} {m fuel : ℕ}
    {c d : ℤ} {g : Staircase} (valid : a.Valid prev m) (hd : 0 < d)
    (size : 4*d ≤ (2:ℤ)^fuel) (checked : g.pass (packedPoint a box prev m c d)) :
    g.pass (pointPass box prev m fuel c d) = true := by
  induction g with
  | empty => rfl
  | node left p right ihL ihR =>
    simp only [Staircase.pass, Bool.and_eq_true] at checked
    exact join_checks (point_sound valid hd size checked.1.1) (ihL checked.1.2) (ihR checked.2)

end Sharp.SmallMoments.Five
