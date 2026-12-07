module

public import integration.FixedIndexMoment
public import integration.FixedIndexWindow
public import Sharp.FixedIndexScore

/-! The moment cutoff is common to indices 15 through 19. The initial
grid, one-sided support radii and smoothing ceiling are data of the step.
Every stage retains the original optimizer and raw threshold. -/

@[expose] public section
open BerryEsseen MeasureTheory Set Sharp.FixedIndex Sharp.ConservationBudget
namespace Sharp.Jump

structure Step where
  ray : SupportRay.Envelope
  cap : ℚ
  valid : ray.valid
  lower : 15 ≤ ray.previous+1
  upper : ray.previous+1 ≤ 19
  price : ray.scoreBound ≤ cap

abbrev Step.n (i : Step) := i.ray.previous+1

theorem Step.large (i : Step) : 2 < i.n :=
  lt_of_lt_of_le (by decide : 2 < 15) i.lower

theorem Step.score (i : Step) (pred : optimalConstant i.ray.previous ≤ esseenConstant) :
    optimalConstant i.n ≤ (i.cap:ℝ) :=
  (SupportRay.Envelope.score_bound i.valid pred).trans ((Rat.cast_le (K:=ℝ)).mpr i.price)

abbrev Bands := List {m : MomentBand // m.check = true}

structure Grid (idx : Step) (bands : Bands) : Prop where
  cover : coversRange (fun m => m.val.rho) 1 (7361/4000) bands
  positive : bands.all fun m => decide (0 < m.val.rho.lo)
  sides : ∀ {m}, m ∈ bands → ∀ {s}, s ∈ m.val.signs →
    idx.ray.check false m.val.rho.hi (-s.beta.lo) s.leftRadius ∧
    idx.ray.check true m.val.rho.hi s.beta.hi s.rightRadius

variable {idx : Step} {bands : Bands}

theorem Grid.placement (grid : Grid idx bands) (pred : optimalConstant idx.ray.previous ≤ esseenConstant)
    (bad : esseenConstant < optimalConstant idx.n) :
    ∃ (P : ProbabilityMeasure ℝ) (H : ℝ), FirstViolation idx.n P H ∧
      thirdAbsoluteMoment P < 169/125 ∧
      ∃ m ∈ bands, ∃ s ∈ m.val.signs, ∃ i : Fin 14,
        SeedProjection ⟨m.val.rho,s.beta,s.gamma.fourteenth i⟩ P s.leftRadius s.rightRadius := by
  have prev : idx.n-1 = idx.ray.previous := Nat.add_sub_cancel _ _
  obtain ⟨P,H,f⟩ := exists_first_violation (n:=idx.n) ((by decide : 1 < 2).trans idx.large)
    (by rw [prev]; exact pred) bad
  have small := f.small_moment idx.lower idx.upper bad
  have cap : thirdAbsoluteMoment P ≤ 7361/4000 := by linarith only [small]
  obtain ⟨m,hm,s,hs,i,r,b,g⟩ := momentGrid_placement grid.cover f.law cap
  obtain ⟨left,right⟩ := grid.sides hm hs
  have coarse := f.support_radius idx.lower bad cap
  have rad := f.signed_support_from_rays idx.valid bad coarse r b left right
  have pos := of_decide_eq_true (List.all_eq_true.mp grid.positive m hm)
  have actual := MomentCell.project (c:=⟨m.val.rho,s.beta,s.gamma.fourteenth i⟩) f.law ⟨r,b,g⟩
  exact ⟨P,H,f,small,m,hm,s,hs,i,SeedProjection.of_radii f.law actual.moments pos.le rad⟩

def cell (rho : RationalRange) (s : SignedBand) (j : Fin 14) : MomentCell :=
  ⟨rho, s.beta, s.gamma.fourteenth j⟩

structure ProjectionRecord (idx : Step) where
  reason : ExitReason
  steps : List Bounds
  result : ProjectionResult

def ProjectionRecord.check (r : ProjectionRecord idx) (rho : RationalRange) (s : SignedBand) (j : Fin 14) : Bool :=
  decide (replayProjection idx.n idx.cap (cell rho s j) s.leftRadius s.rightRadius r.reason r.steps = some r.result)

abbrev SignedCertificate (idx : Step) (rho : RationalRange) (s : SignedBand) :=
  (j : Fin 14) → {r : ProjectionRecord idx // r.check rho s j}

abbrev BandCertificate (idx : Step) (m : MomentBand) :=
  (i : Fin m.signs.length) → SignedCertificate idx m.rho m.signs[i.val]

theorem ProjectionRecord.sound {r : ProjectionRecord idx} {rho : RationalRange} {s : SignedBand} {j : Fin 14}
    (ok : r.check rho s j) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FixedIndex.FirstViolation idx.n P H) (pred : optimalConstant idx.ray.previous ≤ esseenConstant)
    (bad : esseenConstant < optimalConstant idx.n)
    (actual : SeedProjection (cell rho s j) P s.leftRadius s.rightRadius) :
    r.result.Contains P H := by
  exact replayProjection_sound idx.large f bad actual (idx.score pred) (of_decide_eq_true ok)

inductive BandPlan (idx : Step) (m : MomentBand)
  | high (excluded : (169/125 : ℚ) ≤ m.rho.lo)
  | replay (cert : BandCertificate idx m)

abbrev Catalog (idx : Step) (bands : Bands) := (k : Fin bands.length) → BandPlan idx (bands[k.val]).val

def ProjectionRecord.rows (r : ProjectionRecord idx) (rho : RationalRange) (s : SignedBand) (j : Fin 14) :
    List ProjectedCell :=
  match r.result with
  | .empty => []
  | .live row => [⟨cell rho s j, s.leftRadius, s.rightRadius, row⟩]

def SignedCertificate.rows {rho : RationalRange} {s : SignedBand} (cert : SignedCertificate idx rho s) :
    List ProjectedCell :=
  (List.finRange 14).flatMap fun j => (cert j).val.rows rho s j

def BandPlan.rows {m : MomentBand} : BandPlan idx m → List ProjectedCell
  | .high _ => []
  | .replay cert => (List.finRange m.signs.length).flatMap fun i => (cert i).rows

noncomputable def Catalog.rows (table : Catalog idx bands) : List ProjectedCell :=
  (List.finRange bands.length).flatMap fun k => (table k).rows

theorem SignedCertificate.placement {rho : RationalRange} {s : SignedBand} (cert : SignedCertificate idx rho s)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation idx.n P H)
    (pred : optimalConstant idx.ray.previous ≤ esseenConstant) (bad : esseenConstant < optimalConstant idx.n)
    (j : Fin 14) (actual : SeedProjection (cell rho s j) P s.leftRadius s.rightRadius) :
    ∃ a ∈ cert.rows, a.Contains P H := by
  have h := ProjectionRecord.sound (cert j).property f pred bad actual
  cases eq : (cert j).val.result with
  | empty => rw [eq] at h; exact h.elim
  | live row =>
    rw [eq] at h
    let a : ProjectedCell := ⟨cell rho s j, s.leftRadius, s.rightRadius, row⟩
    have member : a ∈ (cert j).val.rows rho s j := by simp [ProjectionRecord.rows,eq,a]
    exact ⟨a, List.mem_flatMap.mpr ⟨j,List.mem_finRange j,member⟩, actual, h⟩

theorem BandPlan.placement {m : MomentBand} (band : BandPlan idx m) {s : SignedBand} (hs : s ∈ m.signs)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation idx.n P H)
    (pred : optimalConstant idx.ray.previous ≤ esseenConstant) (bad : esseenConstant < optimalConstant idx.n)
    (small : thirdAbsoluteMoment P < 169/125)
    (j : Fin 14) (actual : SeedProjection (cell m.rho s j) P s.leftRadius s.rightRadius) :
    ∃ a ∈ band.rows, a.Contains P H := by
  cases band with
  | high high =>
    have lower := (Rat.cast_le (K:=ℝ)).mpr high
    push_cast at lower
    exact (small.not_ge (lower.trans actual.firstMoments.moments.1.1)).elim
  | replay cert =>
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hs
    obtain ⟨a,member,physical⟩ := (cert ⟨i,hi⟩).placement f pred bad j actual
    exact ⟨a, List.mem_flatMap.mpr ⟨⟨i,hi⟩,List.mem_finRange _,member⟩, physical⟩

theorem Catalog.placement (table : Catalog idx bands) (grid : Grid idx bands) (pred : optimalConstant idx.ray.previous ≤ esseenConstant)
    (bad : esseenConstant < optimalConstant idx.n) :
    ∃ (P : ProbabilityMeasure ℝ) (H : ℝ), FirstViolation idx.n P H ∧
      ∃ (i : Fin 840) (a : ProjectedCell), a ∈ table.rows.filter (fun r => r.meets (probabilityStrip i)) ∧
        a.Contains P H ∧ (probabilityStrip i).Contains ((P : Measure ℝ).real (Ioi 0)) ∧
        totalCondVariance P ≤ (a.varianceCap (probabilityStrip i) : ℝ) := by
  obtain ⟨P,H,f,small,m,hm,s,hs,j,actual⟩ := grid.placement pred bad
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hm
  obtain ⟨a,belongs,physical⟩ := (table ⟨k,hk⟩).placement hs f pred bad small j actual
  have member : a ∈ table.rows := List.mem_flatMap.mpr ⟨⟨k,hk⟩,List.mem_finRange _,belongs⟩
  obtain ⟨i,mass,hit,variance⟩ := strip_placement table.rows f.law member physical
  exact ⟨P,H,f,i,a,hit,physical,mass,variance⟩

end Sharp.Jump
