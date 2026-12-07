module

public import UniformTail.WindowCover

/-! A single hull may cover several adjacent probability strips. We check
its raw-threshold cover only for rows whose certified window touches
the block. Closed ends preserve both choices at a shared boundary. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.UniformTail

def massBlock (lo hi : ℕ) : RationalRange := ⟨(lo:ℚ)/840, ((hi:ℚ)+1)/840⟩

def rowsTouching (table : List CertifiedWindow) (lo hi : ℕ) : List ProjectedCell :=
  (table.filter (fun w => decide (w.val.first ≤ hi ∧ lo ≤ w.val.last))).map (fun w => w.val.cell)

private theorem reach_block {table : List CertifiedWindow} {lo hi : ℕ} {t : StripProblem index19}
    (checked : (rowsTouching table lo hi).all (fun a => routesRow (massBlock lo hi) a [t]))
    {i : Fin 840} (left : lo ≤ i.val) (right : i.val ≤ hi) {a : ProjectedCell}
    (member : a ∈ stripRows table i) {n : ℕ} {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    (actual : a.Contains P H) (paid : (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ))
    (mass : (probabilityStrip i).Contains ((P:Measure ℝ).real (Ioi 0))) :
    t.p.Contains ((P:Measure ℝ).real (Ioi 0)) ∧ t.seed.Contains P H ∧
      (n:ℝ)*supportGapDefect P ≤ 19*(t.seed.bounds.defect:ℝ) := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
  obtain ⟨inside,admits⟩ := List.mem_filter.mp hw
  change decide (w.val.first ≤ i.val ∧ i.val ≤ w.val.last) = true at admits
  obtain ⟨first,last⟩ := of_decide_eq_true admits
  have touched : w.val.cell ∈ rowsTouching table lo hi :=
    List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨inside,decide_eq_true ⟨first.trans right,left.trans last⟩⟩,rfl⟩
  have route := List.all_eq_true.mp checked w.val.cell touched
  have prob : (massBlock lo hi).Contains ((P:Measure ℝ).real (Ioi 0)) := by
    change (((i.val:ℚ)/840:ℚ):ℝ) ≤ _ ∧ _ ≤ ((((i.val:ℚ)+1)/840:ℚ):ℝ) at mass
    change (((lo:ℚ)/840:ℚ):ℝ) ≤ _ ∧ _ ≤ ((((hi:ℚ)+1)/840:ℚ):ℝ)
    push_cast at mass ⊢
    have low : (lo:ℝ) ≤ i.val := by exact_mod_cast left
    have high : (i.val:ℝ) ≤ hi := by exact_mod_cast right
    constructor <;> linarith only [mass.1,mass.2,low,high]
  obtain ⟨branch,mem,same,hull,account⟩ := routed_member route law actual paid prob
  simp only [List.mem_singleton] at mem
  subst branch
  exact ⟨same,hull,account⟩

theorem block_excludes {table : List CertifiedWindow} {lo hi : ℕ} {t : StripProblem index19}
    (checked : (rowsTouching table lo hi).all (fun a => routesRow (massBlock lo hi) a [t]))
    (excluded : HullExcluded t) {i : Fin 840} (left : lo ≤ i.val) (right : i.val ≤ hi)
    {a : ProjectedCell} (member : a ∈ stripRows table i) : RowExcluded i a := by
  intro n hn P H f previous bad actual paid mass
  obtain ⟨same,hull,account⟩ := reach_block checked left right member f.law actual paid mass
  exact excluded hn f previous bad same hull account

def NoisyRowExcluded (i : Fin 840) (a : ProjectedCell) : Prop :=
  ∀ {n : ℕ}, 19 ≤ n → ∀ {P : ProbabilityMeasure ℝ} {H : ℝ}, FirstViolation n P H →
    optimalConstant (n-1) ≤ esseenConstant → esseenConstant < optimalConstant n →
    a.Contains P H → (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ) →
    (probabilityStrip i).Contains ((P:Measure ℝ).real (Ioi 0)) →
    0 < Sharp.lowerAmountAt n P + Sharp.upperAmountAt n P → False

theorem noisy_block_excludes {table : List CertifiedWindow} {lo hi : ℕ} {t : StripProblem index19}
    (checked : (rowsTouching table lo hi).all (fun a => routesRow (massBlock lo hi) a [t]))
    (excluded : NoisyHullExcluded t) {i : Fin 840} (left : lo ≤ i.val) (right : i.val ≤ hi)
    {a : ProjectedCell} (member : a ∈ stripRows table i) : NoisyRowExcluded i a := by
  intro n hn P H f previous bad actual paid mass noise
  obtain ⟨same,hull,account⟩ := reach_block checked left right member f.law actual paid mass
  exact excluded hn f previous bad same hull account noise

end Sharp.UniformTail
#print axioms Sharp.UniformTail.block_excludes
