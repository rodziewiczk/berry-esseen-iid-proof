module

public import BerryEsseen.Analysis.GapFamily
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Monotone

/-!
# The actual bounded gaps of the support

A bounded support gap has two distinct support endpoints and no support point
between them. Thus its interval is a maximal bounded component of the open
complement, rather than an arbitrarily supplied family of null intervals.
Distinct gaps are disjoint and their type is countable. The order completeness
of the real line constructs the unique gap around every exterior point that
has support on both sides; no bounded-support hypothesis is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-- The endpoint pairs of all bounded complementary gaps of the actual closed support. -/
def BoundedSupportGap (P : ProbabilityMeasure ℝ) :=
  { uv : ℝ × ℝ // uv.1 < uv.2 ∧ uv.1 ∈ (P : Measure ℝ).support ∧
      uv.2 ∈ (P : Measure ℝ).support ∧
      ∀ x ∈ Set.Ioo uv.1 uv.2, x ∉ (P : Measure ℝ).support }

namespace BoundedSupportGap

def left {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) : ℝ := g.val.1

def right {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) : ℝ := g.val.2

theorem left_lt_right {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) :
    g.left < g.right := g.property.1

theorem left_mem {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) :
    g.left ∈ (P : Measure ℝ).support := g.property.2.1

theorem right_mem {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) :
    g.right ∈ (P : Measure ℝ).support := g.property.2.2.1

theorem not_mem_support {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P)
    {x : ℝ} (hx : x ∈ Set.Ioo g.left g.right) :
    x ∉ (P : Measure ℝ).support := g.property.2.2.2 x hx

theorem measure_gap {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) :
    (P : Measure ℝ) (Set.Ioo g.left g.right) = 0 :=
  measure_mono_null (fun _ hx => g.not_mem_support hx) Measure.measure_compl_support

/-- Overlapping gaps must have identical endpoints, including when an endpoint is an atom. -/
theorem eq_of_mem {P : ProbabilityMeasure ℝ} (g h : BoundedSupportGap P)
    {x : ℝ} (hg : x ∈ Set.Ioo g.left g.right)
    (hh : x ∈ Set.Ioo h.left h.right) : g = h := by
  have hleft : g.left = h.left := by
    apply le_antisymm
    · by_contra hn
      exact h.not_mem_support ⟨lt_of_not_ge hn, hg.1.trans hh.2⟩ g.left_mem
    · by_contra hn
      exact g.not_mem_support ⟨lt_of_not_ge hn, hh.1.trans hg.2⟩ h.left_mem
  have hright : g.right = h.right := by
    apply le_antisymm
    · by_contra hn
      exact g.not_mem_support ⟨hg.1.trans hh.2, lt_of_not_ge hn⟩ h.right_mem
    · by_contra hn
      exact h.not_mem_support ⟨hh.1.trans hg.2, lt_of_not_ge hn⟩ g.right_mem
  apply Subtype.ext
  exact Prod.ext hleft hright

theorem pairwise_disjoint (P : ProbabilityMeasure ℝ) :
    Pairwise fun g h : BoundedSupportGap P =>
      Disjoint (Set.Ioo g.left g.right) (Set.Ioo h.left h.right) := by
  intro g h hne
  exact Set.disjoint_left.mpr fun _ hg hh => hne (g.eq_of_mem h hg hh)

/-- Every gap contains a rational point, so disjoint gaps form a countable type. -/
instance instCountable (P : ProbabilityMeasure ℝ) : Countable (BoundedSupportGap P) :=
  (pairwise_disjoint P).countable_of_isOpen_disjoint (fun _ => isOpen_Ioo)
    (fun g => Set.nonempty_Ioo.mpr g.left_lt_right)

/-- A support point cannot lie strictly inside any of the canonical gaps. -/
theorem no_crossing_of_mem_support {P : ProbabilityMeasure ℝ}
    {x : ℝ} (hx : x ∈ (P : Measure ℝ).support) (g : BoundedSupportGap P) :
    x ≤ g.left ∨ g.right ≤ x := by
  by_contra hn
  push Not at hn
  exact g.not_mem_support ⟨hn.1, hn.2⟩ hx

/-- A null open interval with support endpoints is already one of the canonical gaps. -/
def ofNullInterval {P : ProbabilityMeasure ℝ} {u v : ℝ} (huv : u < v)
    (hu : u ∈ (P : Measure ℝ).support) (hv : v ∈ (P : Measure ℝ).support)
    (hnull : (P : Measure ℝ) (Set.Ioo u v) = 0) : BoundedSupportGap P :=
  ⟨(u, v), huv, hu, hv,
    fun _ hx => Measure.subset_compl_support_of_isOpen isOpen_Ioo hnull hx⟩

/-- No strictly larger null open interval can contain a canonical gap. -/
theorem maximal_null_interval {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P)
    {a b : ℝ} (ha : a ≤ g.left) (hb : g.right ≤ b)
    (hnull : (P : Measure ℝ) (Set.Ioo a b) = 0) :
    a = g.left ∧ b = g.right := by
  have hdisj := Measure.subset_compl_support_of_isOpen isOpen_Ioo hnull
  constructor
  · apply le_antisymm ha
    by_contra hn
    exact hdisj ⟨lt_of_not_ge hn, g.left_lt_right.trans_le hb⟩ g.left_mem
  · apply le_antisymm _ hb
    by_contra hn
    exact hdisj ⟨ha.trans_lt g.left_lt_right, lt_of_not_ge hn⟩ g.right_mem

end BoundedSupportGap

/-- The gap family used in the manuscript: all bounded gaps of this law's support. -/
def boundedSupportGaps (P : ProbabilityMeasure ℝ) : GapFamily P (BoundedSupportGap P) where
  u g := g.left
  v g := g.right
  le g := g.left_lt_right.le
  pairwise_disjoint := BoundedSupportGap.pairwise_disjoint P
  support_gap g := g.measure_gap

/-- A point outside the support lies in a unique bounded gap whenever the support
has a point on each side of it. The construction uses the nearest support points
given by a supremum and an infimum; it does not assume compact support. -/
theorem existsUnique_boundedSupportGap_of_between {P : ProbabilityMeasure ℝ} {x : ℝ}
    (hx : x ∉ (P : Measure ℝ).support)
    (hleft : ∃ a ∈ (P : Measure ℝ).support, a < x)
    (hright : ∃ b ∈ (P : Measure ℝ).support, x < b) :
    ∃! g : BoundedSupportGap P, x ∈ Set.Ioo g.left g.right := by
  let K := (P : Measure ℝ).support
  let L := K ∩ Set.Iic x
  let R := K ∩ Set.Ici x
  have hK : IsClosed K := Measure.isClosed_support
  have hL_nonempty : L.Nonempty := by
    obtain ⟨a, ha, hax⟩ := hleft
    exact ⟨a, ha, hax.le⟩
  have hR_nonempty : R.Nonempty := by
    obtain ⟨b, hb, hxb⟩ := hright
    exact ⟨b, hb, hxb.le⟩
  have hL_bdd : BddAbove L := ⟨x, fun _ hy => hy.2⟩
  have hR_bdd : BddBelow R := ⟨x, fun _ hy => hy.2⟩
  have hu : sSup L ∈ L := (hK.inter isClosed_Iic).csSup_mem hL_nonempty hL_bdd
  have hv : sInf R ∈ R := (hK.inter isClosed_Ici).csInf_mem hR_nonempty hR_bdd
  have hux : sSup L < x := lt_of_le_of_ne hu.2 (fun heq => hx (heq ▸ hu.1))
  have hxv : x < sInf R := lt_of_le_of_ne hv.2 (fun heq => hx (heq.symm ▸ hv.1))
  have hgap : ∀ y ∈ Set.Ioo (sSup L) (sInf R), y ∉ K := by
    intro y hy hyK
    rcases le_total y x with hyx | hxy
    · exact not_le_of_gt hy.1 (le_csSup hL_bdd ⟨hyK, hyx⟩)
    · exact not_le_of_gt hy.2 (csInf_le hR_bdd ⟨hyK, hxy⟩)
  let g : BoundedSupportGap P :=
    ⟨(sSup L, sInf R), hux.trans hxv, hu.1, hv.1, hgap⟩
  have hg : x ∈ Set.Ioo g.left g.right := ⟨hux, hxv⟩
  exact ⟨g, hg, fun h hh => h.eq_of_mem g hh hg⟩

/-- Exact coverage of the bounded part of the support complement. Exterior rays
are excluded because a bounded gap has a support endpoint on each side. -/
theorem mem_boundedSupportGap_iff {P : ProbabilityMeasure ℝ} {x : ℝ} :
    (∃ g : BoundedSupportGap P, x ∈ Set.Ioo g.left g.right) ↔
      x ∉ (P : Measure ℝ).support ∧
        (∃ a ∈ (P : Measure ℝ).support, a < x) ∧
        (∃ b ∈ (P : Measure ℝ).support, x < b) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.not_mem_support hg, ⟨g.left, g.left_mem, hg.1⟩,
      ⟨g.right, g.right_mem, hg.2⟩⟩
  · rintro ⟨hx, hl, hr⟩
    exact (existsUnique_boundedSupportGap_of_between hx hl hr).exists

/-- Standardization forces actual support points of both signs. This uses the
positive strict sign masses and conullness of the closed support. -/
theorem StandardizedLaw.exists_support_points_of_both_signs {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∃ a ∈ (P : Measure ℝ).support, a < 0) ∧
      (∃ b ∈ (P : Measure ℝ).support, 0 < b) := by
  constructor
  · by_contra hn
    have hsub : Set.Iio (0 : ℝ) ⊆ (P : Measure ℝ).supportᶜ := by
      intro a ha hmem
      exact hn ⟨a, hmem, ha⟩
    have hz : (P : Measure ℝ) (Set.Iio 0) = 0 :=
      measure_mono_null hsub Measure.measure_compl_support
    exact (ne_of_gt hP.measure_Iio_zero_pos) hz
  · by_contra hn
    have hsub : Set.Ioi (0 : ℝ) ⊆ (P : Measure ℝ).supportᶜ := by
      intro b hb hmem
      exact hn ⟨b, hmem, hb⟩
    have hz : (P : Measure ℝ) (Set.Ioi 0) = 0 :=
      measure_mono_null hsub Measure.measure_compl_support
    exact (ne_of_gt hP.measure_Ioi_zero_pos) hz

/-- Excluding zero from the actual support licenses exactly one central gap. -/
theorem StandardizedLaw.existsUnique_boundedSupportGap_at_zero {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (hzero : (0 : ℝ) ∉ (P : Measure ℝ).support) :
    ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right := by
  obtain ⟨hl, hr⟩ := hP.exists_support_points_of_both_signs
  exact existsUnique_boundedSupportGap_of_between hzero hl hr

/-- For a standardized law, excluding zero from the support is exactly the
existence of its unique zero-crossing bounded gap. -/
theorem StandardizedLaw.not_mem_support_zero_iff_central_gap {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (0 : ℝ) ∉ (P : Measure ℝ).support ↔
      ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right := by
  refine ⟨hP.existsUnique_boundedSupportGap_at_zero, ?_⟩
  rintro ⟨g, hg, _⟩
  exact g.not_mem_support hg

/-- If zero belongs to the support, every canonical gap stays on one side. -/
theorem boundedSupportGaps_no_zero_crossing {P : ProbabilityMeasure ℝ}
    (hzero : (0 : ℝ) ∈ (P : Measure ℝ).support) :
    ∀ g : BoundedSupportGap P, 0 ≤ (boundedSupportGaps P).u g ∨
      (boundedSupportGaps P).v g ≤ 0 :=
  fun g => g.no_crossing_of_mem_support hzero

end BerryEsseen
