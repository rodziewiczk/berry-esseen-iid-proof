module

public import BerryEsseen.Analysis.CompactPrawitzEndpoint
public import BerryEsseen.Certificates.CompactGrid
public import BerryEsseen.Certificates.CompactKernelRational
public import BerryEsseen.Certificates.CompactProfileEnvelope

/-!
# From Prawitz panel heights to fixed-slab integral bounds

The parameter numerators have denominator 60000. The frequency tick scale
represents both the small endpoint and the affine split exactly. Low and
high sums use independent step sizes and fuel bounds.
-/

@[expose] public section
open MeasureTheory Set

namespace BerryEsseen

/-- Rounded product of two upper bounds on nonnegative quantities. -/
def compactUpperProduct (x y : SInt) : SInt := DInterval.mulHi ⟨x,x⟩ ⟨y,y⟩

theorem compactUpperProduct_sound {x y : SInt} {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : u ≤ x.toReal) (hy : v ≤ y.toReal) :
    u*v ≤ (compactUpperProduct x y).toReal :=
  (mul_le_mul hx hy hv (hu.trans hx)).trans
    (DInterval.le_mulHi (show (DInterval.mk x x).mem x.toReal from ⟨le_rfl,le_rfl⟩)
      (show (DInterval.mk y y).mem y.toReal from ⟨le_rfl,le_rfl⟩))

def compactLowPanel (A : DInterval) (l r : URat) : Option SInt := do
  let B ← compactEnvelopeChecked A (DInterval.hullURat l r)
  let k ← compactFastKernelUpper l
  let c ← compactFastCorrectionUpper l r
  return (compactUpperProduct k B.difference).add (compactUpperProduct c B.gaussian)

def compactHighPanel (A : DInterval) (l r : URat) : Option SInt := do
  let m ← compactModulusChecked A (DInterval.hullURat l r)
  let k ← compactFastKernelUpper l
  return compactUpperProduct k m

theorem compactLowPanel_sound {A : DInterval} {l r : URat} {a t : ℝ}
    (hA : A.mem a) (hl : l.valid = true) (hr : r.valid = true)
    (hT : t ∈ Icc l.toReal r.toReal) (ht : 0 ≤ t) (ht1 : t < 1)
    {v : SInt} (h : compactLowPanel A l r = some v) :
    compactLowIntegrand a t ≤ v.toReal := by
  have hh := DInterval.mem_hullURat hl hr hT
  unfold compactLowPanel at h
  cases hb : compactEnvelopeChecked A (DInterval.hullURat l r) with
  | none => simp [hb] at h
  | some B =>
    cases hk : compactFastKernelUpper l with
    | none => simp [hb,hk] at h
    | some k =>
      cases hc : compactFastCorrectionUpper l r with
      | none => simp [hb,hk,hc] at h
      | some c =>
        simp [hb,hk,hc] at h
        subst v
        rcases compactEnvelopeChecked_sound hA hh ht hb with ⟨hD,_,hG⟩
        rw [SInt.toReal_add]
        exact add_le_add
          (compactUpperProduct_sound (norm_nonneg _) (uniformPrawitzDifference_nonneg a ht)
            (compactFastKernelUpper_sound hk hT.1 ht1) hD)
          (compactUpperProduct_sound (norm_nonneg _) (Real.exp_pos _).le
            (compactFastCorrectionUpper_sound hc hT.1 hT.2) hG)

theorem compactHighPanel_sound {A : DInterval} {l r : URat} {a t : ℝ}
    (hA : A.mem a) (hl : l.valid = true) (hr : r.valid = true)
    (hT : t ∈ Icc l.toReal r.toReal) (ht : 0 ≤ t) (ht1 : t < 1)
    {v : SInt} (h : compactHighPanel A l r = some v) :
    compactHighIntegrand a t ≤ v.toReal := by
  unfold compactHighPanel at h
  cases hm : compactModulusChecked A (DInterval.hullURat l r) with
  | none => simp [hm] at h
  | some m =>
    cases hk : compactFastKernelUpper l with
    | none => simp [hm,hk] at h
    | some k =>
      simp [hm,hk] at h
      subst v
      exact compactUpperProduct_sound (norm_nonneg _) (Real.exp_pos _).le
        (compactFastKernelUpper_sound hk hT.1 ht1)
        (compactModulusChecked_sound hA (DInterval.mem_hullURat hl hr hT) ht hm)

def compactSlabBox (lo hi : Nat) : DInterval :=
  DInterval.hullURat ⟨lo,60000⟩ ⟨hi,60000⟩

theorem compactSlabBox_mem {lo hi : Nat} {a : ℝ}
    (hal : (lo:ℝ)/60000 ≤ a) (har : a ≤ (hi:ℝ)/60000) : (compactSlabBox lo hi).mem a :=
  DInterval.mem_hullURat (Nat.ble_eq_true_of_le (by dsimp; decide))
    (Nat.ble_eq_true_of_le (by dsimp; decide)) ⟨hal,har⟩

def compactFrequencyScale : Nat := 3840000000

def compactSplitTick (n : Nat) : Nat := Nat.add 307200000 (Nat.mul 32000 n)

def compactSlabLowSum (lo hi rate fuel : Nat) : Option SInt :=
  compactGridSum (compactLowPanel (compactSlabBox lo hi)) compactFrequencyScale rate
    (compactSplitTick hi) fuel (Nat.mul 1000 lo)

def compactSlabHighSum (lo hi rate fuel : Nat) : Option SInt :=
  compactGridSum (compactHighPanel (compactSlabBox lo hi)) compactFrequencyScale rate
    compactFrequencyScale fuel (compactSplitTick lo)

private theorem compactTick_eps (lo : Nat) :
    compactTick compactFrequencyScale (1000*lo) = (lo:ℝ)/60000/64 := by
  simp [compactTick, compactFrequencyScale]
  ring

private theorem compactTick_split (n : Nat) :
    compactTick compactFrequencyScale (compactSplitTick n) = uniformPrawitzTau ((n:ℝ)/60000) := by
  simp [compactTick, compactFrequencyScale, compactSplitTick, uniformPrawitzTau, Nat.cast_add,
    Nat.cast_mul]
  ring

private theorem compactTick_one : compactTick compactFrequencyScale compactFrequencyScale = 1 := by
  norm_num [compactTick, compactFrequencyScale]

theorem compactSlabLowSum_sound {lo hi rate fuel : Nat} {a : ℝ}
    (hal : (lo:ℝ)/60000 ≤ a) (har : a ≤ (hi:ℝ)/60000) (hlo : 0 < lo) (hhi : hi ≤ 80000)
    {v : SInt} (h : compactSlabLowSum lo hi rate fuel = some v) :
    (∫ t in Ioc ((lo:ℝ)/60000/64) (uniformPrawitzTau ((hi:ℝ)/60000)), compactLowIntegrand a t)
      ≤ v.toReal := by
  have hlh : lo ≤ hi := by exact_mod_cast (show (lo:ℝ) ≤ hi by linarith)
  have hτ : uniformPrawitzTau ((hi:ℝ)/60000) ∈ Ioc (0:ℝ) 1 := by
    unfold uniformPrawitzTau
    constructor
    · positivity
    · have hu : (hi:ℝ) ≤ 80000 := by exact_mod_cast hhi
      have hu' : (lo:ℝ) ≤ hi := by exact_mod_cast hlh
      linarith
  have hxs : 1000*lo ≤ compactSplitTick hi := by change 1000*lo ≤ 307200000 + 32000*hi; omega
  rw [← compactTick_eps, ← compactTick_split]
  apply compactGridSum_sound (by decide) hxs _ _ h
  · rw [compactTick_eps, compactTick_split]
    exact (integrableOn_compactLow hτ).mono_set (Ioc_subset_Ioc_left (by positivity))
  · intro x y V _ _ hys hv t ht
    have tym := compactTick_mono compactFrequencyScale hys
    rw [compactTick_split] at tym
    have htx : 0 ≤ compactTick compactFrequencyScale x := by unfold compactTick; positivity
    exact compactLowPanel_sound (compactSlabBox_mem hal har)
      (Nat.ble_eq_true_of_le (by dsimp; decide)) (Nat.ble_eq_true_of_le (by dsimp; decide))
      ⟨ht.1.le, ht.2.le⟩ (htx.trans ht.1.le) (ht.2.trans_le (tym.trans hτ.2)) hv

theorem compactSlabHighSum_sound {lo hi rate fuel : Nat} {a : ℝ}
    (hal : (lo:ℝ)/60000 ≤ a) (har : a ≤ (hi:ℝ)/60000) (hlo : 0 < lo) (hhi : hi ≤ 80000)
    {v : SInt} (h : compactSlabHighSum lo hi rate fuel = some v) :
    (∫ t in Ioc (uniformPrawitzTau ((lo:ℝ)/60000)) 1, compactHighIntegrand a t) ≤ v.toReal := by
  have hlh : lo ≤ hi := by exact_mod_cast (show (lo:ℝ) ≤ hi by linarith)
  have hτ : uniformPrawitzTau ((lo:ℝ)/60000) ∈ Ioc (0:ℝ) 1 := by
    unfold uniformPrawitzTau
    constructor
    · positivity
    · have hu : (hi:ℝ) ≤ 80000 := by exact_mod_cast hhi
      have hu' : (lo:ℝ) ≤ hi := by exact_mod_cast hlh
      linarith
  have hxs : compactSplitTick lo ≤ compactFrequencyScale := by
    change 307200000 + 32000*lo ≤ 3840000000
    omega
  rw [← compactTick_split, ← compactTick_one]
  apply compactGridSum_sound (by decide) hxs _ _ h
  · rw [compactTick_split, compactTick_one]
    exact integrableOn_uniformPrawitzHigh hτ
  · intro x y V _ _ hys hv t ht
    have tym := compactTick_mono compactFrequencyScale hys
    rw [compactTick_one] at tym
    have htx : 0 ≤ compactTick compactFrequencyScale x := by unfold compactTick; positivity
    exact compactHighPanel_sound (compactSlabBox_mem hal har)
      (Nat.ble_eq_true_of_le (by dsimp; decide)) (Nat.ble_eq_true_of_le (by dsimp; decide))
      ⟨ht.1.le, ht.2.le⟩ (htx.trans ht.1.le) (ht.2.trans_le tym) hv

end BerryEsseen
