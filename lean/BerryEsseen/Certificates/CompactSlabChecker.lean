module

public import BerryEsseen.Certificates.CompactGridPanels
public import BerryEsseen.Certificates.CompactSlabBudget

/-! # Verifying the complete scalar bound on one parameter slab

The two quadratures use independent rates and fuel. Acceptance requires a
successful tail enclosure, two completed grids, and an outward-rounded
budget comparison. -/

@[expose] public section
namespace BerryEsseen

def compactSlabCheck (lo hi lowRate lowFuel highRate highFuel : Nat) : Bool :=
  if 0 < lo ∧ lo ≤ hi ∧ hi ≤ 80000 then
    match compactSlabLowSum lo hi lowRate lowFuel,
        compactSlabHighSum lo hi highRate highFuel, compactTailChecked (compactSlabBox lo hi) with
    | some low, some high, some tail => compactSlabBudget lo low high tail
    | _, _, _ => false
  else false

theorem compactSlabCheck_sound {lo hi lowRate lowFuel highRate highFuel : Nat}
    (h : compactSlabCheck lo hi lowRate lowFuel highRate highFuel = true) : CompactCapOn lo hi := by
  unfold compactSlabCheck at h
  split at h
  next hg =>
    obtain ⟨hlo,_,hhi⟩ := hg
    cases hL : compactSlabLowSum lo hi lowRate lowFuel with
    | none => simp [hL] at h
    | some L =>
      cases hH : compactSlabHighSum lo hi highRate highFuel with
      | none => simp [hL,hH] at h
      | some H =>
        cases hT : compactTailChecked (compactSlabBox lo hi) with
        | none => simp [hL,hH,hT] at h
        | some T =>
          simp [hL,hH,hT] at h
          intro a ha
          have hr : (hi:ℝ)/60000 ≤ 4/3 := by
            have hi' : (hi:ℝ) ≤ 80000 := by exact_mod_cast hhi
            linarith
          exact uniformPrawitzCap_le_of_slab (by positivity) ha.1 ha.2 hr
            (compactSlabLowSum_sound ha.1 ha.2 hlo hhi hL)
            (compactSlabHighSum_sound ha.1 ha.2 hlo hhi hH)
            (compactTailChecked_sound (compactSlabBox_mem ha.1 ha.2) hT)
            (compactSlabBudget_sound h)
  next => contradiction

end BerryEsseen
