module

public import SmallMoments.PackedHeights

/-! The batched arithmetic proves the same Boolean proposition as the
scalar checker. All later steps still use the original conditioning lemma. -/

@[expose] public section
namespace Sharp.SmallMoments.Compact

def packedRow (a : HeightCode) (box : Box) (prev : ℤ → ℤ) (c d : ℤ) (pt : Point) : Bool :=
  match pt.witness with
  | none => false
  | some w =>
    [false,true].all fun right =>
      decide ((edgeHeight prev pt.h d right-pt.u)*momentUnit + w.payment box ≤
        momentUnit*(w.outward c right).value 4) &&
      a.checkSide (w.side c d right) pt.h d pt.u (w.payment box) (if right then 0 else -4*d)

theorem packedRow_sound {a : HeightCode} {prev : ℤ → ℤ} {m fuel : ℕ}
    (valid : a.Valid prev m) {box : Box} {d c : ℤ}
    (pos : 0 < d) (size : 4*d ≤ (2:ℤ)^fuel) {pt : Point}
    (checked : packedRow a box prev c d pt = true) : pointCheck box prev m fuel c d pt = true := by
  cases eq : pt.witness with
  | none => simp [packedRow,eq] at checked
  | some w =>
    simp only [packedRow,eq] at checked
    simp only [pointCheck,eq,rowCheck]
    apply List.all_eq_true.mpr
    intro right member
    obtain ⟨edge,side⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked right member)
    have result := HeightCode.checkSide_sound valid pos size side
    simp only [prior_eq prev m pt.h d c box.rLo] at result
    apply Bool.and_eq_true_iff.mpr
    refine ⟨edge,?_⟩
    cases right <;> simpa only [Bool.false_eq_true, ite_false, ite_true, neg_mul,
      neg_add_cancel, zero_add] using result

theorem packedStage {a : HeightCode} {prev : ℤ → ℤ} {m fuel : ℕ}
    (valid : a.Valid prev m) {box : Box} {d c : ℤ}
    (pos : 0 < d) (size : 4*d ≤ (2:ℤ)^fuel) {g : Staircase}
    (checked : g.pass (packedRow a box prev c d) = true) :
    g.pass (pointCheck box prev m fuel c d) = true := by
  induction g with
  | empty => rfl
  | node left pt right ihL ihR =>
    obtain ⟨⟨here,L⟩,R⟩ :=
      (Bool.and_eq_true_iff.mp checked).imp_left Bool.and_eq_true_iff.mp
    exact join_checks (packedRow_sound valid pos size here) (ihL L) (ihR R)

end Sharp.SmallMoments.Compact
