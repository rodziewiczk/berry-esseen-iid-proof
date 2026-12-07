module

public import integration.JumpStrips

/-! Each live moment row carries two certified probability endpoints.
At a fixed probability strip the remaining variable is the raw threshold.
The list of chains must match the active rows in order, without omissions. -/

@[expose] public section
open BerryEsseen MeasureTheory Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.Jump

variable {idx : Step} {bands : Bands}

abbrev Window := {r : Fifteen.WindowRow // r.check}

def cells (windows : List Window) : List ProjectedCell :=
  windows.map fun r => r.val.cell

def active (i : Fin 840) (windows : List Window) : List ProjectedCell :=
  cells (windows.filter fun w => w.val.admits i)

def routes (p : RationalRange) : List ProjectedCell → List (List (ClosedBranch idx)) → Bool
  | [], [] => true
  | row :: rest, chain :: more =>
    coversRow p row (chain.map Subtype.val) && routes p rest more
  | _, _ => false

private theorem routes_sound {p : RationalRange} {rows : List ProjectedCell} {chains : List (List (ClosedBranch idx))}
    (ok : routes p rows chains) {r : ProjectedCell} (member : r ∈ rows) : ExcludedRow idx p r := by
  induction rows generalizing chains with
  | nil => simp at member
  | cons row rest ih =>
    cases chains with
    | nil => cases ok
    | cons chain more =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp member with rfl | mem
      · exact excluded_of_chain chain head
      · exact ih tail mem

def Covered (idx : Step) (i : Fin 840) (windows : List Window) : Prop :=
  ∀ r ∈ windows, r.val.admits i → ExcludedRow idx (probabilityStrip i) r.val.cell

theorem covered_of_routes {i : Fin 840} {windows : List Window} (chains : List (List (ClosedBranch idx)))
    (check : routes (probabilityStrip i) (active i windows) chains) : Covered idx i windows := by
  intro r member hit
  have placed : r.val.cell ∈ active i windows :=
    List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨member,hit⟩,rfl⟩
  intro P H f pred bad mass row
  exact routes_sound check placed f pred bad mass row

theorem covered_groups {i : Fin 840} (groups : List {w : List Window // Covered idx i w}) :
    Covered idx i (groups.map Subtype.val).flatten := by
  intro r member hit
  obtain ⟨g,group,mem⟩ := List.mem_flatten.mp member
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp group
  exact w.property r mem hit

def within (lo hi : ℕ) (w : Window) : Bool :=
  decide (lo ≤ w.val.first ∧ w.val.last ≤ hi)

/-- A hypothetical first violation reaches an original window in a covered
strip. The relevant chain excludes that very distribution and threshold. -/
theorem induction_of_routes (table : Catalog idx bands) (grid : Grid idx bands) (windows : List Window)
    (original : table.rows = cells windows) {lo hi : ℕ}
    (extent : windows.all (within lo hi))
    (covered : ∀ i : Fin 840, lo ≤ i.val → i.val ≤ hi → Covered idx i windows) :
    optimalConstant idx.ray.previous ≤ esseenConstant → optimalConstant idx.n ≤ esseenConstant := by
  intro pred
  by_contra! bad
  obtain ⟨P,H,f,i,a,occurs,actual,mass,_⟩ := table.placement grid pred bad
  have hit := (List.mem_filter.mp occurs).1
  rw [original] at hit
  obtain ⟨w,member,rfl⟩ := List.mem_map.mp hit
  have yes := w.val.admits_of_contains w.property f.law actual mass
  obtain ⟨l,r⟩ := of_decide_eq_true (List.all_eq_true.mp extent w member)
  obtain ⟨before,after⟩ := of_decide_eq_true yes
  exact covered i (l.trans before) (after.trans r) w member yes f pred bad mass actual

abbrev StripProof (idx : Step) (windows : List Window) := {i : Fin 840 // Covered idx i windows}

def stripIndices (lo hi : ℕ) : List (Fin 840) :=
  (List.finRange 840).filter fun i => decide (lo ≤ i.val ∧ i.val ≤ hi)

theorem induction_of_strips (table : Catalog idx bands) (grid : Grid idx bands) (windows : List Window)
    (original : table.rows = cells windows) {lo hi : ℕ}
    (extent : windows.all (within lo hi)) (strips : List (StripProof idx windows))
    (complete : strips.map Subtype.val = stripIndices lo hi) :
    optimalConstant idx.ray.previous ≤ esseenConstant → optimalConstant idx.n ≤ esseenConstant := by
  apply induction_of_routes table grid windows original extent
  intro i lower upper
  have member : i ∈ strips.map Subtype.val := by
    rw [complete]
    exact List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ⟨lower,upper⟩⟩
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp member
  exact s.property

end Sharp.Jump
