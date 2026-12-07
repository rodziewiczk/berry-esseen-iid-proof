module

public import UniformTail.SignedProjectionBand
public import UniformTail.LowMomentCeiling
public import integration.FixedIndexWindow
public import Fifteen.Seed

/-! The shared moment grid contains the optimizer, so only one chain of
memberships is needed. A high band contradicts the moment cutoff. A lower
band either certifies an empty projection or retains the same law, signed
support and scaled defect in a live row. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.FixedIndex
namespace Sharp.UniformTail

abbrev RootSheet (r : RationalRange) (s : SignedBand) := (i : Fin 14) →
  {w : RootProjection // w.check (rootCell r s.beta s.gamma i) (manuscriptCeiling r.lo)}

inductive BandPlan (m : MomentBand) where
  | high (excluded : 3/2 ≤ m.rho.lo)
  | replay (positive : 0 < m.rho.lo) (sheets : (j : Fin m.signs.length) → RootSheet m.rho m.signs[j.val])

abbrev RootCatalog := (k : Fin Fifteen.Seed.bands.length) → BandPlan (Fifteen.Seed.bands[k.val]).val

def RootProjection.rows (w : RootProjection) (c : MomentCell) : List ProjectedCell :=
  match w.result with
  | .empty => []
  | .live row => [⟨c,w.left,w.right,row⟩]

def RootSheet.rows {r : RationalRange} {s : SignedBand} (sheet : RootSheet r s) : List ProjectedCell :=
  (List.finRange 14).flatMap fun i => (sheet i).val.rows (rootCell r s.beta s.gamma i)

def BandPlan.rows {m : MomentBand} : BandPlan m → List ProjectedCell
  | .high _ => []
  | .replay _ sheets => (List.finRange m.signs.length).flatMap fun j => (sheets j).rows

noncomputable def RootCatalog.rows (table : RootCatalog) : List ProjectedCell :=
  (List.finRange Fifteen.Seed.bands.length).flatMap fun k => (table k).rows

private theorem BandPlan.place {m : MomentBand} (plan : BandPlan m) {n : ℕ} (hn : 19 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (small : thirdAbsoluteMoment P < 3/2) {s : SignedBand} (mem : s ∈ m.signs)
    (i : Fin 14) (moments : (rootCell m.rho s.beta s.gamma i).Contains P) :
    ∃ a ∈ plan.rows, a.Contains P H ∧ (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ) := by
  have realLo : (m.rho.lo:ℝ) < 3/2 := moments.1.1.trans_lt small
  have lo : m.rho.lo < 3/2 := (Rat.cast_lt (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using realLo)
  cases plan with
  | high high => exact (lo.not_ge high).elim
  | replay positive sheets =>
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    let sg := sheets ⟨j,hj⟩
    let c := rootCell m.rho m.signs[j].beta m.signs[j].gamma i
    let w := (sg i).val
    have ⟨seed,projected⟩ := RootProjection.physical (sg i).property hn f bad moments
      (score_on_low_moments hn previous positive lo.le)
    change projectedAt w.result 19 n P H at projected
    cases eq : w.result with
    | empty => rw [eq] at projected; exact projected.elim
    | live row =>
      rw [eq] at projected
      let a : ProjectedCell := ⟨c,w.left,w.right,row⟩
      have leaf : a ∈ w.rows c := by simp [RootProjection.rows,eq,a]
      have within : a ∈ sg.rows := List.mem_flatMap.mpr ⟨i,List.mem_finRange i,leaf⟩
      exact ⟨a,List.mem_flatMap.mpr ⟨⟨j,hj⟩,List.mem_finRange _,within⟩,⟨seed,projected.1⟩,projected.2⟩

theorem RootCatalog.place (table : RootCatalog) {n : ℕ} (hn : 19 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (small : thirdAbsoluteMoment P < 3/2) :
    ∃ (i : Fin 840) (a : ProjectedCell), a ∈ table.rows.filter (fun r => r.meets (probabilityStrip i)) ∧
      a.Contains P H ∧ (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ) ∧
      (probabilityStrip i).Contains ((P:Measure ℝ).real (Ioi 0)) := by
  obtain ⟨m,hm,s,hs,j,rr,bb,gg⟩ := Fifteen.Seed.placement f.law (by linarith only [small])
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
  obtain ⟨a,placed,physical,scaled⟩ := (table ⟨k,hk⟩).place hn f previous bad small hs j ⟨rr,bb,gg⟩
  have member : a ∈ table.rows := List.mem_flatMap.mpr ⟨⟨k,hk⟩,List.mem_finRange _,placed⟩
  obtain ⟨i,mass,hit,_⟩ := strip_placement table.rows f.law member physical
  exact ⟨i,a,hit,physical,scaled,mass⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.RootCatalog.place
