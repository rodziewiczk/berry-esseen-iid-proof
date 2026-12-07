module

public import BerryEsseen.Certificates.CompactSlabChecker

/-!
# Independent checks of short pieces of a Prawitz grid

Each reduction bounds one small block of panels. Joining blocks requires an
identical tick at the common boundary. The final proof adds the integer bounds
and invokes the same moving-split and budget theorems as the single-grid check.
-/

@[expose] public section
open Set MeasureTheory
namespace BerryEsseen

def compactPiecePanel (high : Bool) (lo hi : Nat) : URat → URat → Option SInt :=
  if high then compactHighPanel (compactSlabBox lo hi) else compactLowPanel (compactSlabBox lo hi)

noncomputable def compactPieceIntegrand (high : Bool) (a : ℝ) : ℝ → ℝ :=
  if high then compactHighIntegrand a else compactLowIntegrand a

/-- One successful summation and comparison. All inputs are untrusted. -/
def compactPieceCheck (high : Bool) (lo hi x y rate fuel : Nat) (v : SInt) : Bool :=
  if 0 < x ∧ x ≤ y ∧ y ≤ compactFrequencyScale then
    match compactGridSum (compactPiecePanel high lo hi) compactFrequencyScale rate y fuel x with
    | none => false
    | some u => u.ble v
  else false

structure CompactPieceBound (high : Bool) (lo hi x y : Nat) (v : SInt) : Prop where
  ordered : x ≤ y
  estimate : ∀ {a : ℝ}, (lo:ℝ)/60000 ≤ a → a ≤ (hi:ℝ)/60000 →
    IntegrableOn (compactPieceIntegrand high a)
      (Ioc (compactTick compactFrequencyScale x) (compactTick compactFrequencyScale y)) ∧
      (∫ t in Ioc (compactTick compactFrequencyScale x) (compactTick compactFrequencyScale y),
          compactPieceIntegrand high a t) ≤ v.toReal

theorem compactPieceCheck_sound {high : Bool} {lo hi x y rate fuel : Nat} {v : SInt}
    (h : compactPieceCheck high lo hi x y rate fuel v = true) :
    CompactPieceBound high lo hi x y v := by
  unfold compactPieceCheck at h
  split at h
  next hg =>
    obtain ⟨hx,hxy,hy⟩ := hg
    cases hs : compactGridSum (compactPiecePanel high lo hi) compactFrequencyScale rate y fuel x with
    | none => simp [hs] at h
    | some u =>
      rw [hs] at h
      have huv := (SInt.ble_iff_toReal_le u v).mp h
      have h1 : compactTick compactFrequencyScale compactFrequencyScale = 1 := by
        norm_num [compactTick,compactFrequencyScale]
      have hx0 : 0 < compactTick compactFrequencyScale x := by unfold compactTick compactFrequencyScale; positivity
      have hy1 := compactTick_mono compactFrequencyScale hy
      rw [h1] at hy1
      refine ⟨hxy,?_⟩
      intro a hal har
      have hf : IntegrableOn (compactPieceIntegrand high a)
          (Ioc (compactTick compactFrequencyScale x) (compactTick compactFrequencyScale y)) := by
        cases high
        · exact (integrableOn_compactLow (a := a) (τ := 1) ⟨zero_lt_one,le_rfl⟩).mono_set
            (Ioc_subset_Ioc hx0.le hy1)
        · exact (integrableOn_uniformPrawitzHigh (a := a)
            ⟨hx0,(compactTick_mono compactFrequencyScale hxy).trans hy1⟩).mono_set
            (Ioc_subset_Ioc_right hy1)
      refine ⟨hf,(compactGridSum_sound (by decide) hxy hf ?_ hs).trans huv⟩
      intro l r b hxl _ hry hb t ht
      have ht0 := hx0.trans_le ((compactTick_mono compactFrequencyScale hxl).trans ht.1.le)
      have ht1 := ht.2.trans_le ((compactTick_mono compactFrequencyScale hry).trans hy1)
      cases high
      · exact compactLowPanel_sound (compactSlabBox_mem hal har)
          (Nat.ble_eq_true_of_le (by dsimp; decide)) (Nat.ble_eq_true_of_le (by dsimp; decide))
          ⟨ht.1.le,ht.2.le⟩ ht0.le ht1 hb
      · exact compactHighPanel_sound (compactSlabBox_mem hal har)
          (Nat.ble_eq_true_of_le (by dsimp; decide)) (Nat.ble_eq_true_of_le (by dsimp; decide))
          ⟨ht.1.le,ht.2.le⟩ ht0.le ht1 hb
  next => contradiction

theorem CompactPieceBound.join {high : Bool} {lo hi x y z : Nat} {v w : SInt}
    (h₁ : CompactPieceBound high lo hi x y v) (h₂ : CompactPieceBound high lo hi y z w) :
    CompactPieceBound high lo hi x z (v.add w) := by
  refine ⟨h₁.ordered.trans h₂.ordered,?_⟩
  intro a hal har
  obtain ⟨hf₁,hu₁⟩ := h₁.estimate hal har
  obtain ⟨hf₂,hu₂⟩ := h₂.estimate hal har
  have hdisj : Disjoint (Ioc (compactTick compactFrequencyScale x) (compactTick compactFrequencyScale y))
      (Ioc (compactTick compactFrequencyScale y) (compactTick compactFrequencyScale z)) :=
    Set.disjoint_left.mpr fun _ hp hq => (not_lt_of_ge hp.2) hq.1
  rw [← Ioc_union_Ioc_eq_Ioc (compactTick_mono compactFrequencyScale h₁.ordered)
      (compactTick_mono compactFrequencyScale h₂.ordered)]
  refine ⟨hf₁.union hf₂,?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioc hf₁ hf₂,SInt.toReal_add]
  exact add_le_add hu₁ hu₂

/-- Final budget comparison for two collections of independently checked blocks. -/
def compactPiecesBudget (lo hi : Nat) (low high : SInt) : Bool :=
  if 0 < lo ∧ lo ≤ hi ∧ hi ≤ 80000 then
    match compactTailChecked (compactSlabBox lo hi) with
    | some t => compactSlabBudget lo low high t
    | none => false
  else false

theorem compactCapOn_of_pieces {lo hi : Nat} {l h : SInt}
    (hl : CompactPieceBound false lo hi (Nat.mul 1000 lo) (compactSplitTick hi) l)
    (hh : CompactPieceBound true lo hi (compactSplitTick lo) compactFrequencyScale h)
    (hb : compactPiecesBudget lo hi l h = true) : CompactCapOn lo hi := by
  unfold compactPiecesBudget at hb
  split at hb
  next hg =>
    obtain ⟨hlo,_,hhi⟩ := hg
    cases ht : compactTailChecked (compactSlabBox lo hi) with
    | none => simp [ht] at hb
    | some t =>
      rw [ht] at hb
      intro a ha
      have heps : compactTick compactFrequencyScale (Nat.mul 1000 lo) = (lo:ℝ)/60000/64 := by
        simp [compactTick,compactFrequencyScale]
        ring
      have hsplit (n : Nat) : compactTick compactFrequencyScale (compactSplitTick n) =
          uniformPrawitzTau ((n:ℝ)/60000) := by
        simp [compactTick,compactFrequencyScale,compactSplitTick,uniformPrawitzTau]
        ring
      have h1 : compactTick compactFrequencyScale compactFrequencyScale = 1 := by
        norm_num [compactTick,compactFrequencyScale]
      have hhi' : (hi:ℝ) ≤ 80000 := by exact_mod_cast hhi
      have hL := (hl.estimate ha.1 ha.2).2
      have hH := (hh.estimate ha.1 ha.2).2
      rw [heps, hsplit] at hL
      rw [hsplit, h1] at hH
      exact uniformPrawitzCap_le_of_slab (by positivity) ha.1 ha.2 (by linarith) hL hH
        (compactTailChecked_sound (compactSlabBox_mem ha.1 ha.2) ht) (compactSlabBudget_sound hb)
  next => contradiction

end BerryEsseen
