module

public import BerryEsseen.Certificates.FourierIntervalBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Darboux bounds on an exact geometric grid

Every frequency knot is an integer number of ticks. The proposed next step
is proportional to the current knot, with a minimum of one tick and a final
clamp at the prescribed right endpoint. A successful computation certifies
arrival at that endpoint. Insufficient fuel and failed panel checks return
`none`. Each panel uses an open interval for its pointwise estimate, so the
value of the Prawitz kernel at the rightmost point does not affect the proof.
-/

@[expose] public section
open MeasureTheory Set

namespace BerryEsseen

/-- A panel height is rounded up on the fixed-point grid after multiplication
by its width. The width is formed by subtracting integer tick counts first. -/
def compactPanelArea (den x y : Nat) (v : SInt) : SInt :=
  DInterval.mulHi (DInterval.ofURat ⟨Nat.sub y x, den⟩) ⟨v,v⟩

/-- Upper Darboux sum. Its type records success separately from the bound. -/
def compactGridSum (panel : URat → URat → Option SInt) (den rate stop : Nat) :
    Nat → Nat → Option SInt
  | 0, x => if x == stop then some SInt.zero else none
  | fuel+1, x =>
    if x == stop then some SInt.zero else
      let y := Nat.min stop (Nat.add x (Nat.max 1 (Nat.div x rate)))
      match panel ⟨x,den⟩ ⟨y,den⟩ with
      | none => none
      | some v => (compactGridSum panel den rate stop fuel y).map
          (fun s => SInt.add (compactPanelArea den x y v) s)

/-- Real position of a tick, used only in the soundness statement. -/
noncomputable def compactTick (den x : Nat) : ℝ := (x:ℝ)/(den:ℝ)

theorem compactTick_mono (den : Nat) {x y : Nat} (hxy : x ≤ y) :
    compactTick den x ≤ compactTick den y :=
  div_le_div_of_nonneg_right (by exact_mod_cast hxy) (Nat.cast_nonneg den)

theorem compactPanelArea_sound {den x y : Nat} (hd : 0 < den) (hxy : x ≤ y)
    (v : SInt) :
    (compactTick den y-compactTick den x)*v.toReal ≤ (compactPanelArea den x y v).toReal := by
  have hv : (URat.mk (y-x) den).valid = true := Nat.ble_eq_true_of_le hd
  have hw := DInterval.mem_ofURat hv
  have he : (URat.mk (y-x) den).toReal = compactTick den y-compactTick den x := by
    unfold URat.toReal compactTick
    rw [Nat.cast_sub hxy, sub_div]
  rw [he] at hw
  exact DInterval.le_mulHi hw (show (DInterval.mk v v).mem v.toReal from ⟨le_rfl,le_rfl⟩)

/-- Soundness for a full grid. The hypotheses on a panel height hold on its
open interior and need only be proved for panels inside the input interval. -/
theorem compactGridSum_sound {panel : URat → URat → Option SInt} {den rate stop : Nat}
    {f : ℝ → ℝ} (hd : 0 < den) {start : Nat} (hs : start ≤ stop)
    (hf : IntegrableOn f (Ioc (compactTick den start) (compactTick den stop)))
    (hp : ∀ x y v, start ≤ x → x < y → y ≤ stop →
      panel ⟨x,den⟩ ⟨y,den⟩ = some v →
      ∀ t ∈ Ioo (compactTick den x) (compactTick den y), f t ≤ v.toReal)
    {fuel : Nat} {out : SInt} (h : compactGridSum panel den rate stop fuel start = some out) :
    ∫ t in Ioc (compactTick den start) (compactTick den stop), f t ≤ out.toReal := by
  induction fuel generalizing start out with
  | zero =>
    simp only [compactGridSum] at h
    split at h
    · rename_i he
      have he' : start = stop := by simpa using he
      subst start
      cases Option.some.inj h
      simp [SInt.toReal_zero]
    · contradiction
  | succ fuel ih =>
    rw [compactGridSum] at h
    split at h
    · rename_i he
      have he' : start = stop := by simpa using he
      subst start
      cases Option.some.inj h
      simp [SInt.toReal_zero]
    · rename_i he
      have hne : start ≠ stop := by simpa using he
      let y := min stop (start + max 1 (start / rate))
      have hxy : start < y := by dsimp [y]; omega
      have hyr : y ≤ stop := min_le_left _ _
      have hxa := compactTick_mono den hxy.le
      have hyr' := compactTick_mono den hyr
      have hleft := hf.mono_set (Ioc_subset_Ioc_right hyr')
      have hright := hf.mono_set (Ioc_subset_Ioc_left hxa)
      change (match panel ⟨start,den⟩ ⟨y,den⟩ with
        | none => none
        | some v => (compactGridSum panel den rate stop fuel y).map
            (fun s => SInt.add (compactPanelArea den start y v) s)) = some out at h
      cases hv : panel ⟨start,den⟩ ⟨y,den⟩ with
      | none => simp [hv] at h
      | some v =>
        rw [hv] at h
        cases hr : compactGridSum panel den rate stop fuel y with
        | none => simp [hr] at h
        | some s =>
          simp only [hr, Option.map_some, Option.some.injEq] at h
          subst out
          have htail := ih hyr hright (fun x z v hx => hp x z v (hxy.le.trans hx)) hr
          have hpart : (∫ t in Ioc (compactTick den start) (compactTick den y), f t) ≤
              (compactPanelArea den start y v).toReal := by
            rw [integral_Ioc_eq_integral_Ioo]
            rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hleft
            apply (setIntegral_mono_on hleft (integrableOn_const (by simp)) measurableSet_Ioo
              (hp start y v le_rfl hxy hyr hv)).trans
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hxa), smul_eq_mul]
            exact compactPanelArea_sound hd hxy.le v
          have hdisj : Disjoint (Ioc (compactTick den start) (compactTick den y))
              (Ioc (compactTick den y) (compactTick den stop)) :=
            Set.disjoint_left.mpr fun _ he1 he2 => (not_lt_of_ge he1.2) he2.1
          rw [← Ioc_union_Ioc_eq_Ioc hxa hyr', setIntegral_union hdisj measurableSet_Ioc hleft hright,
            SInt.toReal_add]
          exact add_le_add hpart htail

end BerryEsseen
