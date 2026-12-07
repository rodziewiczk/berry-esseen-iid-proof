module

public import BerryEsseen.Certificates.PrawitzCellData
public import BerryEsseen.Analysis.FourierClosedRouteActual

/-!
# Cell-Level Real Majorants and Support-Free Strip Coverage (`formalize/finite-fourier-n20`)

This module establishes the real-analytic and support-free probability majorant
theorems on actual `StandardizedLaw P` required to connect finite Prawitz
quadrature certificates (`PrawitzCellData`) to `normalizedScore P n`:

1. **Contiguous closed-interval (`Set.Icc`) and half-open (`Set.Ioc`) covers:**
   - Computable `URat` contiguous cover and ordered panel checkers using only
     kernel `Bool` and `Nat` primitives (`checkContiguousURatChain`,
     `checkContiguousURatCover`, `checkOrderedURatPanels`).
   - Real cover lemmas `mem_some_of_contiguous_Icc` (`List (ℝ × ℝ)`),
     `mem_some_of_contiguous_Icc_by` (`List α`), `mem_some_of_contiguous_Icc_hCells`
     (`List PrawitzHCellSpec`), and `mem_some_of_contiguous_Icc_rhoStrips`
     (`List PrawitzRhoStripSpec`), plus additive `Set.Ioc` integral splitting
     across ordered contiguous panel lists.

2. **Support-free `Hstar` strip coverage and `surrogateB` lower-rounding:**
   - Algebraic lower-rounding certificate `le_surrogateB_of_quad`
     (`bLo ^ 2 + r * bLo ≤ 2 → bLo ≤ surrogateB r`), pilot inequality
     `surrogateB_pilot_601_500 : (935619 / 1000000 : ℝ) ≤ surrogateB (601 / 500)`,
     `surrogateB_one : surrogateB 1 = 1`, and
     `StandardizedLaw.Hstar_mem_Icc_surrogateB_one` proving
     `max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc bLo 1`
     with zero bounded-support, higher-moment, or no-zero-atom assumptions.

3. **Global cubic-cosine line and curved profile modulus bounds:**
   - `StandardizedLaw.norm_marginalCharFun_sq_le_line`:
     `‖marginalCharFun P u‖ ^ 2 ≤ 1 - u ^ 2 + 2 * fourierProfileKappa * D * u ^ 3`
     for all `u ≥ 0` under `thirdAbsoluteMoment P + surrogateEta P ≤ D`.
   - `StandardizedLaw.norm_marginalCharFun_sq_le_curve`:
     `‖marginalCharFun P u‖ ^ 2 ≤ 1 - 2 * scaleLo * (1 - Real.cos (D * u)) / D ^ 2`
     for `D * u ∈ Set.Icc 4 (2 * Real.pi)` and `0 ≤ scaleLo ≤ fourierProfileA0`.

4. **Cell-level surrogate and imaginary-part `prawitzCellJsquare` bounds:**
   - `prawitzCellJsquare r zetaLo = min ((r - 1) * (r + 5 / 3)) (r ^ 2 - zetaLo ^ 2) / 36`,
     `StandardizedLaw.im_marginalCharFun_sq_le_cellJsquare`, and
     `StandardizedLaw.surrogateEta_add_le_of_Hstar_mem`
     (`thirdAbsoluteMoment P + surrogateEta P ≤ r + hHi`), preserving full
     generality when `P {0} > 0` (`Hstar ≥ hLo` does not assume `absFirstMoment P ≥ hLo`).

5. **`SqChoiceMode` squared-interval bounds, divided-`u^3` sign transfer,
   coordinate-disk bounds on `[0, π]`, and monotone `n`-th power difference wrappers:**
   - `sq_le_of_mem_Icc_of_sum_nonpos`, `sq_le_of_mem_Icc_of_sum_nonneg`,
     `sq_le_of_mem_Icc_of_sq_le`, `cosSubGaussian_sum_eq_cube_mul`, and sign-transfer
     corollaries.
   - Coordinate-disk bounds for `‖marginalCharFun P u‖` and
     `‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖` on `Set.Icc 0 Real.pi`.
   - Division-free `geom` and `triangle` wrappers around
     `norm_marginalCharFun_pow_sub_exp_le_min`, plus squared score finalizers
     eliminating `√n` rounding loss.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace BerryEsseen

/-! ## 1. Computable `URat` Contiguous Cover Checkers -/

/-- Computable boolean check that every element of `xs` has valid `URat`
endpoints `(lo x).valid && (hi x).valid` and adjacent elements touch
`URat.eqVal (hi x) (lo y)`. Uses only `Bool` and `Nat` primitives. -/
def checkContiguousURatChain {α : Type*} (lo hi : α → URat) : List α → Bool
  | [] => true
  | [x] => (lo x).valid && (hi x).valid
  | x :: y :: rest =>
      (lo x).valid && (hi x).valid && URat.eqVal (hi x) (lo y) &&
        checkContiguousURatChain lo hi (y :: rest)

/-- Computable boolean check that `xs` is nonempty, forms a valid contiguous
`URat` chain, starts at or below `start`, and ends at or above `finish`. -/
def checkContiguousURatCover {α : Type*} (lo hi : α → URat)
    (start finish : URat) (xs : List α) : Bool :=
  match xs with
  | [] => false
  | head :: tail =>
      URat.leVal (lo head) start &&
        URat.leVal finish (hi ((head :: tail).getLast (List.cons_ne_nil head tail))) &&
        checkContiguousURatChain lo hi (head :: tail)

/-- Computable boolean check for an ordered contiguous `URat` panel partition:
every panel has valid endpoints with `lo ≤ hi`, adjacent panels satisfy
`hi x == lo y`, the first starts at `start`, and the last ends at `finish`. -/
def checkOrderedURatChain {α : Type*} (lo hi : α → URat) : List α → Bool
  | [] => true
  | [x] => (lo x).valid && (hi x).valid && URat.leVal (lo x) (hi x)
  | x :: y :: rest =>
      (lo x).valid && (hi x).valid && URat.leVal (lo x) (hi x) &&
        URat.eqVal (hi x) (lo y) && checkOrderedURatChain lo hi (y :: rest)

/-- Computable boolean check that `xs` is a nonempty ordered contiguous `URat`
partition of `[start, finish]` (`lo head == start` and `hi last == finish`). -/
def checkOrderedURatPanels {α : Type*} (lo hi : α → URat)
    (start finish : URat) (xs : List α) : Bool :=
  match xs with
  | [] => false
  | head :: tail =>
      URat.eqVal (lo head) start &&
        URat.eqVal (hi ((head :: tail).getLast (List.cons_ne_nil head tail))) finish &&
        checkOrderedURatChain lo hi (head :: tail)

noncomputable section

/-! ## 2. Contiguous Closed-Interval (`Set.Icc`) and Half-Open (`Set.Ioc`) Covers -/

/-- Adjacent elements of `xs` satisfy `hi x = lo y`. -/
def ContiguousIccChain {α : Type*} (lo hi : α → ℝ) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => hi x = lo y ∧ ContiguousIccChain lo hi (y :: rest)

/-- Adjacent elements of `xs` overlap or touch (`lo y ≤ hi x`). -/
def OverlappingIccChain {α : Type*} (lo hi : α → ℝ) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => lo y ≤ hi x ∧ OverlappingIccChain lo hi (y :: rest)

/-- Every contiguous chain (`hi x = lo y`) is an overlapping chain (`lo y ≤ hi x`). -/
theorem ContiguousIccChain.overlapping {α : Type*} {lo hi : α → ℝ} {xs : List α}
    (h : ContiguousIccChain lo hi xs) : OverlappingIccChain lo hi xs := by
  induction xs with
  | nil => trivial
  | cons x tail ih =>
    cases tail with
    | nil => trivial
    | cons y rest =>
      exact ⟨h.1.ge, ih h.2⟩

/-- Index-based characterization of `ContiguousIccChain`. -/
theorem contiguousIccChain_of_getElem {α : Type*} (lo hi : α → ℝ) {xs : List α}
    (hadj : ∀ (i : ℕ) (hi_idx : i + 1 < xs.length),
      hi (xs[i]'(Nat.lt_of_succ_lt hi_idx)) = lo (xs[i + 1]'hi_idx)) :
    ContiguousIccChain lo hi xs := by
  induction xs with
  | nil => trivial
  | cons x tail ih =>
    cases tail with
    | nil => trivial
    | cons y rest =>
      refine ⟨?_, ih fun i hi_idx => ?_⟩
      · simpa using hadj 0 (by simp)
      · simpa using hadj (i + 1) (Nat.succ_lt_succ hi_idx)

/-- General overlapping closed-interval cover lemma on `List α`: if `xs` is
nonempty, `lo head ≤ Lo`, `Hi ≤ hi last`, and `lo y ≤ hi x` for adjacent items,
then every `x ∈ Set.Icc Lo Hi` lies in `Set.Icc (lo item) (hi item)` for some
`item ∈ xs`. -/
theorem mem_some_of_overlapping_Icc_by {α : Type*} (lo hi : α → ℝ)
    {xs : List α} (hne : xs ≠ []) {Lo Hi x : ℝ}
    (hlo : lo (xs.head hne) ≤ Lo)
    (hhi : Hi ≤ hi (xs.getLast hne))
    (hchain : OverlappingIccChain lo hi xs)
    (hx : x ∈ Set.Icc Lo Hi) :
    ∃ item ∈ xs, x ∈ Set.Icc (lo item) (hi item) := by
  induction xs generalizing Lo with
  | nil => exact absurd rfl hne
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      exact ⟨a, by simp, hlo.trans hx.1, hx.2.trans hhi⟩
    | cons b rest =>
      simp only [List.head_cons] at hlo
      rcases le_total x (hi a) with hxa | hax
      · exact ⟨a, by simp, hlo.trans hx.1, hxa⟩
      · have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
        have hlast : (a :: b :: rest).getLast hne = (b :: rest).getLast hne' :=
          List.getLast_cons hne'
        rw [hlast] at hhi
        have hb_le_x : lo ((b :: rest).head hne') ≤ x := by
          simp only [List.head_cons]
          exact hchain.1.trans hax
        obtain ⟨item, hmem, hIcc⟩ :=
          ih hne' hb_le_x hhi hchain.2 ⟨le_rfl, hx.2⟩
        exact ⟨item, List.mem_cons_of_mem a hmem, hIcc⟩

/-- General contiguous closed-interval cover lemma on `List α` (`hi x = lo y` at
adjacent elements). -/
theorem mem_some_of_contiguous_Icc_by {α : Type*} (lo hi : α → ℝ)
    {xs : List α} (hne : xs ≠ []) {Lo Hi x : ℝ}
    (hlo : lo (xs.head hne) ≤ Lo)
    (hhi : Hi ≤ hi (xs.getLast hne))
    (hchain : ContiguousIccChain lo hi xs)
    (hx : x ∈ Set.Icc Lo Hi) :
    ∃ item ∈ xs, x ∈ Set.Icc (lo item) (hi item) :=
  mem_some_of_overlapping_Icc_by lo hi hne hlo hhi hchain.overlapping hx

/-- **Contiguous interval cover (`List (ℝ × ℝ)`):** if a nonempty list of pairs
`[(a_0, b_0), ..., (a_k, b_k)]` satisfies `a_0 ≤ Lo`, `Hi ≤ b_k`, and
`b_i = a_{i+1}`, then every `x ∈ Set.Icc Lo Hi` belongs to `Set.Icc a_i b_i` for
some `(a_i, b_i)` in the list. -/
theorem mem_some_of_contiguous_Icc
    {pairs : List (ℝ × ℝ)} (hne : pairs ≠ []) {Lo Hi x : ℝ}
    (hlo : (pairs.head hne).1 ≤ Lo)
    (hhi : Hi ≤ (pairs.getLast hne).2)
    (hchain : ContiguousIccChain Prod.fst Prod.snd pairs)
    (hx : x ∈ Set.Icc Lo Hi) :
    ∃ p ∈ pairs, x ∈ Set.Icc p.1 p.2 :=
  mem_some_of_contiguous_Icc_by Prod.fst Prod.snd hne hlo hhi hchain hx

/-- Index-based (`getElem`) form of `mem_some_of_contiguous_Icc`. -/
theorem mem_some_of_contiguous_Icc_getElem
    {pairs : List (ℝ × ℝ)} (hne : pairs ≠ []) {Lo Hi x : ℝ}
    (hlo : (pairs.head hne).1 ≤ Lo)
    (hhi : Hi ≤ (pairs.getLast hne).2)
    (hadj : ∀ (i : ℕ) (hi_idx : i + 1 < pairs.length),
      (pairs[i]'(Nat.lt_of_succ_lt hi_idx)).2 = (pairs[i + 1]'hi_idx).1)
    (hx : x ∈ Set.Icc Lo Hi) :
    ∃ p ∈ pairs, x ∈ Set.Icc p.1 p.2 :=
  mem_some_of_contiguous_Icc hne hlo hhi
    (contiguousIccChain_of_getElem Prod.fst Prod.snd hadj) hx

/-- **`Hstar`-cell contiguous cover specialization (`List PrawitzHCellSpec`):**
every `x ∈ Set.Icc Lo Hi` belongs to `Set.Icc cell.hLo.toReal cell.hHi.toReal`
for some `cell ∈ cells`. -/
theorem mem_some_of_contiguous_Icc_hCells
    {cells : List PrawitzHCellSpec} (hne : cells ≠ []) {Lo Hi x : ℝ}
    (hlo : (cells.head hne).hLo.toReal ≤ Lo)
    (hhi : Hi ≤ (cells.getLast hne).hHi.toReal)
    (hchain : ContiguousIccChain (fun c => c.hLo.toReal) (fun c => c.hHi.toReal) cells)
    (hx : x ∈ Set.Icc Lo Hi) :
    ∃ cell ∈ cells, x ∈ Set.Icc cell.hLo.toReal cell.hHi.toReal :=
  mem_some_of_contiguous_Icc_by (fun c => c.hLo.toReal) (fun c => c.hHi.toReal)
    hne hlo hhi hchain hx

/-- **`ρ`-strip contiguous cover specialization (`List PrawitzRhoStripSpec`):**
every `x ∈ Set.Icc Lo Hi` belongs to `Set.Icc strip.rhoLo.toReal strip.rhoHi.toReal`
for some `strip ∈ strips`. -/
theorem mem_some_of_contiguous_Icc_rhoStrips
    {strips : List PrawitzRhoStripSpec} (hne : strips ≠ []) {Lo Hi x : ℝ}
    (hlo : (strips.head hne).rhoLo.toReal ≤ Lo)
    (hhi : Hi ≤ (strips.getLast hne).rhoHi.toReal)
    (hchain : ContiguousIccChain (fun s => s.rhoLo.toReal) (fun s => s.rhoHi.toReal) strips)
    (hx : x ∈ Set.Icc Lo Hi) :
    ∃ strip ∈ strips, x ∈ Set.Icc strip.rhoLo.toReal strip.rhoHi.toReal :=
  mem_some_of_contiguous_Icc_by (fun s => s.rhoLo.toReal) (fun s => s.rhoHi.toReal)
    hne hlo hhi hchain hx

/-- Soundness of `checkContiguousURatChain`: yields `URat.valid` on all items
and `ContiguousIccChain` on their real projections. -/
theorem valid_and_contiguous_of_checkContiguousURatChain {α : Type*} (lo hi : α → URat)
    {xs : List α} (hok : checkContiguousURatChain lo hi xs = true) :
    (∀ item ∈ xs, (lo item).valid = true ∧ (hi item).valid = true) ∧
      ContiguousIccChain (fun a => (lo a).toReal) (fun a => (hi a).toReal) xs := by
  induction xs with
  | nil => exact ⟨(fun _ h => nomatch h), trivial⟩
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [checkContiguousURatChain, Bool.and_eq_true] at hok
      refine ⟨fun item hmem => ?_, trivial⟩
      rcases List.mem_singleton.mp hmem with rfl
      exact hok
    | cons b rest =>
      simp only [checkContiguousURatChain, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨haL, haR⟩, heq⟩, htail⟩
      obtain ⟨hval_tail, hchain_tail⟩ := ih htail
      have hb_val : (lo b).valid = true ∧ (hi b).valid = true :=
        hval_tail b (by simp)
      refine ⟨fun item hmem => ?_,
        ⟨URat.toReal_eq_of_eqVal haR hb_val.1 heq, hchain_tail⟩⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨haL, haR⟩
      · exact hval_tail item hmem'

/-- Soundness of `checkContiguousURatCover`: if `start` and `finish` are valid
and `checkContiguousURatCover lo hi start finish xs = true`, every
`x ∈ Set.Icc start.toReal finish.toReal` belongs to a valid cell in `xs`. -/
theorem mem_some_of_checkContiguousURatCover {α : Type*} (lo hi : α → URat)
    {start finish : URat} {xs : List α}
    (hstart : start.valid = true) (hfinish : finish.valid = true)
    (hok : checkContiguousURatCover lo hi start finish xs = true)
    {x : ℝ} (hx : x ∈ Set.Icc start.toReal finish.toReal) :
    ∃ item ∈ xs,
      (lo item).valid = true ∧ (hi item).valid = true ∧
        x ∈ Set.Icc (lo item).toReal (hi item).toReal := by
  cases xs with
  | nil => simp [checkContiguousURatCover] at hok
  | cons head tail =>
    simp only [checkContiguousURatCover, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hlo_le, hhi_le⟩, hchain_ok⟩
    obtain ⟨hval, hchain⟩ :=
      valid_and_contiguous_of_checkContiguousURatChain lo hi hchain_ok
    have hne : head :: tail ≠ [] := List.cons_ne_nil head tail
    have hhead_val := hval head (by simp)
    have hlast_val := hval ((head :: tail).getLast hne) (List.getLast_mem hne)
    have hlo_real : (lo ((head :: tail).head hne)).toReal ≤ start.toReal := by
      simp only [List.head_cons]
      exact URat.toReal_le_of_leVal hhead_val.1 hstart hlo_le
    have hhi_real : finish.toReal ≤ (hi ((head :: tail).getLast hne)).toReal :=
      URat.toReal_le_of_leVal hfinish hlast_val.2 hhi_le
    obtain ⟨item, hmem, hIcc⟩ :=
      mem_some_of_contiguous_Icc_by (fun a => (lo a).toReal) (fun a => (hi a).toReal)
        hne hlo_real hhi_real hchain hx
    obtain ⟨hL, hR⟩ := hval item hmem
    exact ⟨item, hmem, hL, hR, hIcc⟩

/-- Ordered contiguous `Prop` predicate (`lo x ≤ hi x` and adjacent `hi x = lo y`). -/
def OrderedContiguousChain {α : Type*} (lo hi : α → ℝ) : List α → Prop
  | [] => True
  | [x] => lo x ≤ hi x
  | x :: y :: rest => lo x ≤ hi x ∧ hi x = lo y ∧ OrderedContiguousChain lo hi (y :: rest)

/-- Soundness of `checkOrderedURatChain`. -/
theorem valid_and_ordered_of_checkOrderedURatChain {α : Type*} (lo hi : α → URat)
    {xs : List α} (hok : checkOrderedURatChain lo hi xs = true) :
    (∀ item ∈ xs, (lo item).valid = true ∧ (hi item).valid = true ∧
        (lo item).toReal ≤ (hi item).toReal) ∧
      OrderedContiguousChain (fun a => (lo a).toReal) (fun a => (hi a).toReal) xs := by
  induction xs with
  | nil => exact ⟨(fun _ h => nomatch h), trivial⟩
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [checkOrderedURatChain, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨haL, haR⟩, hle⟩
      have ha_le := URat.toReal_le_of_leVal haL haR hle
      refine ⟨fun item hmem => ?_, ha_le⟩
      rcases List.mem_singleton.mp hmem with rfl
      exact ⟨haL, haR, ha_le⟩
    | cons b rest =>
      simp only [checkOrderedURatChain, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨⟨haL, haR⟩, hle⟩, heq⟩, htail⟩
      obtain ⟨hval_tail, hord_tail⟩ := ih htail
      have ha_le := URat.toReal_le_of_leVal haL haR hle
      have hb_val := hval_tail b (by simp)
      refine ⟨fun item hmem => ?_,
        ⟨ha_le, URat.toReal_eq_of_eqVal haR hb_val.1 heq, hord_tail⟩⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨haL, haR, ha_le⟩
      · exact hval_tail item hmem'

/-- In any nonempty `OrderedContiguousChain`, `lo head ≤ hi last` and every item
satisfies `Set.Icc (lo item) (hi item) ⊆ Set.Icc (lo head) (hi last)`. -/
theorem OrderedContiguousChain.Icc_subset {α : Type*} {lo hi : α → ℝ}
    {xs : List α} (hne : xs ≠ []) (hord : OrderedContiguousChain lo hi xs) :
    lo (xs.head hne) ≤ hi (xs.getLast hne) ∧
      ∀ item ∈ xs, Set.Icc (lo item) (hi item) ⊆
        Set.Icc (lo (xs.head hne)) (hi (xs.getLast hne)) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [OrderedContiguousChain] at hord
      simp only [List.head_cons, List.getLast_singleton]
      refine ⟨hord, fun item hmem => ?_⟩
      rcases List.mem_singleton.mp hmem with rfl
      exact Subset.rfl
    | cons b rest =>
      rcases hord with ⟨ha_le, hab_eq, htail⟩
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      obtain ⟨htail_le, htail_sub⟩ := ih hne' htail
      have hlast : (a :: b :: rest).getLast hne = (b :: rest).getLast hne' :=
        List.getLast_cons hne'
      simp only [List.head_cons, hlast]
      simp only [List.head_cons] at htail_le htail_sub
      have hall_le : lo a ≤ hi ((b :: rest).getLast hne') :=
        ha_le.trans (hab_eq.le.trans htail_le)
      refine ⟨hall_le, fun item hmem t ht => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨ht.1, ht.2.trans (hab_eq.le.trans htail_le)⟩
      · have ht' := htail_sub item hmem' ht
        exact ⟨ha_le.trans (hab_eq.le.trans ht'.1), ht'.2⟩

/-- Additive `Set.Ioc` integral upper bound across a nonempty ordered contiguous
list of panels `xs` partitioning `[A, B]`. -/
theorem setIntegral_Ioc_le_sum_of_orderedContiguous {α : Type*} (lo hi : α → ℝ)
    {xs : List α} (hne : xs ≠ []) {A B : ℝ} {F : ℝ → ℝ} {bound : α → ℝ}
    (hA : lo (xs.head hne) = A)
    (hB : hi (xs.getLast hne) = B)
    (hord : OrderedContiguousChain lo hi xs)
    (hint : IntegrableOn F (Set.Ioc A B))
    (hpanel : ∀ item ∈ xs, (∫ t in Set.Ioc (lo item) (hi item), F t) ≤ bound item) :
    (∫ t in Set.Ioc A B, F t) ≤ (xs.map bound).sum := by
  induction xs generalizing A with
  | nil => exact absurd rfl hne
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hA hB
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← hA, ← hB]
      exact hpanel a (by simp)
    | cons b rest =>
      rcases hord with ⟨ha_le, hab_eq, htail⟩
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      have hlast : (a :: b :: rest).getLast hne = (b :: rest).getLast hne' :=
        List.getLast_cons hne'
      simp only [List.head_cons] at hA
      rw [hlast] at hB
      obtain ⟨htail_le, _⟩ := htail.Icc_subset hne'
      simp only [List.head_cons] at htail_le
      have hA_le_ha : A ≤ hi a := hA ▸ ha_le
      have hha_le_B : hi a ≤ B := by
        rw [hab_eq, ← hB]
        exact htail_le
      have hdisj : Disjoint (Set.Ioc A (hi a)) (Set.Ioc (hi a) B) :=
        Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
      have hunion : Set.Ioc A B = Set.Ioc A (hi a) ∪ Set.Ioc (hi a) B :=
        (Set.Ioc_union_Ioc_eq_Ioc hA_le_ha hha_le_B).symm
      have hintL : IntegrableOn F (Set.Ioc A (hi a)) :=
        hint.mono_set (Set.Ioc_subset_Ioc_right hha_le_B)
      have hintR : IntegrableOn F (Set.Ioc (hi a) B) :=
        hint.mono_set (Set.Ioc_subset_Ioc_left hA_le_ha)
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hintL hintR]
      simp only [List.map_cons, List.sum_cons]
      have hleft : (∫ t in Set.Ioc A (hi a), F t) ≤ bound a := by
        rw [← hA]
        exact hpanel a (by simp)
      have hright : (∫ t in Set.Ioc (hi a) B, F t) ≤ ((b :: rest).map bound).sum := by
        refine ih hne' (by simp [hab_eq]) hB htail hintR fun item hmem => ?_
        exact hpanel item (List.mem_cons_of_mem a hmem)
      exact add_le_add hleft hright

/-! ## 3. Support-Free `Hstar` Strip Coverage & `surrogateB` Lower-Rounding -/

/-- **Quadratic lower-rounding certificate for `surrogateB`:**
for `0 ≤ r` and `0 ≤ bLo`, `bLo ^ 2 + r * bLo ≤ 2` implies `bLo ≤ surrogateB r`
with zero square-root evaluation required. -/
theorem le_surrogateB_of_quad {r bLo : ℝ} (hr : 0 ≤ r) (hb0 : 0 ≤ bLo)
    (hquad : bLo ^ 2 + r * bLo ≤ 2) : bLo ≤ surrogateB r := by
  have hb_pos : 0 < surrogateB r := surrogateB_pos r
  have hb_eq : surrogateB r * (r + surrogateB r) = 2 := surrogateB_mul_add r
  have hsum_pos : 0 < surrogateB r + bLo + r := by linarith
  have hprod_nn : 0 ≤ (surrogateB r - bLo) * (surrogateB r + bLo + r) := by
    have hid :
        (surrogateB r - bLo) * (surrogateB r + bLo + r) =
          surrogateB r * (r + surrogateB r) - (bLo ^ 2 + r * bLo) := by ring
    rw [hid, hb_eq]
    linarith
  have hdiff_nn : 0 ≤ surrogateB r - bLo :=
    nonneg_of_mul_nonneg_left hprod_nn hsum_pos
  linarith

/-- Exact `URat` cross-multiplied form of `le_surrogateB_of_quad`:
if `r.valid`, `bLo.valid`, and
`bLo.num^2 * r.den + r.num * bLo.num * bLo.den ≤ 2 * bLo.den^2 * r.den`, then
`bLo.toReal ≤ surrogateB r.toReal`. -/
theorem URat.toReal_le_surrogateB_of_quad {r bLo : URat}
    (hr : r.valid = true) (hb : bLo.valid = true)
    (hquad :
      Nat.ble
        (Nat.add (Nat.mul (Nat.mul bLo.num bLo.num) r.den)
          (Nat.mul (Nat.mul r.num bLo.num) bLo.den))
        (Nat.mul (Nat.mul 2 (Nat.mul bLo.den bLo.den)) r.den) = true) :
    bLo.toReal ≤ surrogateB r.toReal := by
  refine le_surrogateB_of_quad r.toReal_nonneg bLo.toReal_nonneg ?_
  have hnat :
      bLo.num * bLo.num * r.den + r.num * bLo.num * bLo.den ≤
        2 * (bLo.den * bLo.den) * r.den :=
    Nat.le_of_ble_eq_true hquad
  have hreal :
      (bLo.num : ℝ) * (bLo.num : ℝ) * (r.den : ℝ) +
          (r.num : ℝ) * (bLo.num : ℝ) * (bLo.den : ℝ) ≤
        2 * ((bLo.den : ℝ) * (bLo.den : ℝ)) * (r.den : ℝ) := by
    exact_mod_cast hnat
  have hrd : 0 < (r.den : ℝ) := r.den_pos_of_valid hr
  have hbd : 0 < (bLo.den : ℝ) := bLo.den_pos_of_valid hb
  have hden_pos : 0 < (bLo.den : ℝ) ^ 2 * (r.den : ℝ) := by positivity
  unfold URat.toReal
  rw [← le_sub_iff_add_le] at *
  have hrew :
      2 - ((bLo.num : ℝ) / (bLo.den : ℝ)) ^ 2 -
          ((r.num : ℝ) / (r.den : ℝ)) * ((bLo.num : ℝ) / (bLo.den : ℝ)) =
        (2 * ((bLo.den : ℝ) * (bLo.den : ℝ)) * (r.den : ℝ) -
          ((bLo.num : ℝ) * (bLo.num : ℝ) * (r.den : ℝ) +
            (r.num : ℝ) * (bLo.num : ℝ) * (bLo.den : ℝ))) /
          ((bLo.den : ℝ) ^ 2 * (r.den : ℝ)) := by
    field_simp [hrd.ne', hbd.ne']
    ring
  have hnn : 0 ≤ 2 - ((bLo.num : ℝ) / (bLo.den : ℝ)) ^ 2 -
      ((r.num : ℝ) / (r.den : ℝ)) * ((bLo.num : ℝ) / (bLo.den : ℝ)) := by
    rw [hrew]
    exact div_nonneg (by linarith) hden_pos.le
  linarith

/-- Exact evaluation `surrogateB 1 = 1` (`b(1) = (√9 - 1) / 2 = 1`). -/
@[simp]
theorem surrogateB_one : surrogateB 1 = 1 := by
  unfold surrogateB
  rw [show (1 : ℝ) ^ 2 + 8 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- Upper bound `surrogateB r ≤ 1` for all `1 ≤ r`. -/
theorem surrogateB_le_one_of_one_le {r : ℝ} (hr : 1 ≤ r) : surrogateB r ≤ 1 := by
  rw [← surrogateB_one]
  exact antitone_surrogateB hr

/-- **Support-free `Hstar` strip enclosure:** for EVERY `StandardizedLaw P`
(including laws with an atom at `0` or unbounded support) satisfying
`thirdAbsoluteMoment P ∈ Set.Icc ℓ r` and `bLo ≤ surrogateB r`, the common
surrogate `Hstar = max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P))`
lies in `Set.Icc bLo 1`. -/
theorem StandardizedLaw.Hstar_mem_Icc_surrogateB_one
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {ℓ r bLo : ℝ} (hr : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hb : bLo ≤ surrogateB r) :
    max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc bLo 1 := by
  let _ := ℓ
  have hlo : bLo ≤ max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) :=
    (hb.trans (antitone_surrogateB hr.2)).trans (le_max_right _ _)
  have hhi : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ≤ 1 :=
    max_le hP.absFirstMoment_le_one
      (surrogateB_le_one_of_one_le hP.thirdAbsoluteMoment_ge_one)
  exact ⟨hlo, hhi⟩

/-- Explicit pilot lower bound `935619 / 1000000 ≤ surrogateB (601 / 500)` for the
first `n = 20` substrip `ρ ∈ [6 / 5, 601 / 500]` in `PLAN.json`. -/
theorem surrogateB_pilot_601_500 :
    (935619 / 1000000 : ℝ) ≤ surrogateB (601 / 500) :=
  le_surrogateB_of_quad (by norm_num) (by norm_num) (by norm_num)

/-- Every `StandardizedLaw P` in the pilot substrip
`thirdAbsoluteMoment P ∈ [6 / 5, 601 / 500]` falls in at least one cell of
`prawitzPilotN20SubstripParams`. -/
theorem StandardizedLaw.exists_mem_pilotN20Substrip
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (601 / 500)) :
    ∃ p ∈ prawitzPilotN20SubstripParams,
      max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈
        Set.Icc p.hLo.toReal p.hHi.toReal := by
  have hH_raw := hP.Hstar_mem_Icc_surrogateB_one hρ surrogateB_pilot_601_500
  have hH :
      max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈
        Set.Icc (URat.mk 935619 1000000).toReal (URat.mk 1 1).toReal := by
    simpa [URat.toReal] using hH_raw
  have hcov :
      checkContiguousURatCover PrawitzPilotCellParams.hLo PrawitzPilotCellParams.hHi
        ⟨935619, 1000000⟩ ⟨1, 1⟩ prawitzPilotN20SubstripParams = true := rfl
  obtain ⟨p, hp_mem, _, _, hp_Icc⟩ :=
    mem_some_of_checkContiguousURatCover PrawitzPilotCellParams.hLo PrawitzPilotCellParams.hHi
      rfl rfl hcov hH
  exact ⟨p, hp_mem, hp_Icc⟩

/-! ## 4. Global Cubic-Cosine Line and Curved Profile Modulus Bounds -/

/-- Exact pair-law cubic-cosine line bound (`u ≥ 0`):
`‖marginalCharFun P u‖^2 ≤ 1 - u^2 + 2 κ (ρ + η) u^3`. -/
theorem StandardizedLaw.norm_marginalCharFun_sq_le_line_exact
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {u : ℝ} (hu : 0 ≤ u) :
    ‖marginalCharFun P u‖ ^ 2 ≤
      1 - u ^ 2 + 2 * fourierProfileKappa * (thirdAbsoluteMoment P + surrogateEta P) * u ^ 3 := by
  rw [norm_marginalCharFun_sq_eq_integral_cos]
  have hi_cos : Integrable (fun p : ℝ × ℝ => Real.cos (u * (p.1 - p.2))) (pairLaw P) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hi_0 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (pairLaw P) := integrable_const 1
  have hi_2 : Integrable (fun p : ℝ × ℝ => (-u ^ 2 / 2) * (p.1 - p.2) ^ 2) (pairLaw P) :=
    hP.integrable_pairLaw_sub_sq.const_mul _
  have hi_3 :
      Integrable (fun p : ℝ × ℝ => (fourierProfileKappa * u ^ 3) * |p.1 - p.2| ^ 3) (pairLaw P) :=
    hP.integrable_abs_sub_cube_pairLaw.const_mul _
  have hi_maj :
      Integrable
        (fun p : ℝ × ℝ =>
          1 + (-u ^ 2 / 2) * (p.1 - p.2) ^ 2 +
            (fourierProfileKappa * u ^ 3) * |p.1 - p.2| ^ 3)
        (pairLaw P) :=
    (hi_0.fun_add hi_2).fun_add hi_3
  have hmono :
      (∫ p : ℝ × ℝ, Real.cos (u * (p.1 - p.2)) ∂pairLaw P) ≤
        ∫ p : ℝ × ℝ,
          (1 + (-u ^ 2 / 2) * (p.1 - p.2) ^ 2 +
            (fourierProfileKappa * u ^ 3) * |p.1 - p.2| ^ 3) ∂pairLaw P := by
    refine integral_mono hi_cos hi_maj fun p => ?_
    have hc := cos_le_one_sub_sq_div_two_add_fourierProfileKappa_abs_cube (u * (p.1 - p.2))
    rw [abs_mul, abs_of_nonneg hu, mul_pow] at hc
    linarith [show 1 - (u * (p.1 - p.2)) ^ 2 / 2 + fourierProfileKappa * (u ^ 3 * |p.1 - p.2| ^ 3) =
      1 + (-u ^ 2 / 2) * (p.1 - p.2) ^ 2 + (fourierProfileKappa * u ^ 3) * |p.1 - p.2| ^ 3 by ring]
  have hval :
      (∫ p : ℝ × ℝ,
          (1 + (-u ^ 2 / 2) * (p.1 - p.2) ^ 2 +
            (fourierProfileKappa * u ^ 3) * |p.1 - p.2| ^ 3) ∂pairLaw P) =
        1 - u ^ 2 + 2 * fourierProfileKappa * (thirdAbsoluteMoment P + surrogateEta P) * u ^ 3 := by
    rw [integral_add (hi_0.fun_add hi_2) hi_3, integral_add hi_0 hi_2,
      integral_const_mul, integral_const_mul,
      hP.integral_pairLaw_sub_sq, hP.integral_abs_sub_cube_pairLaw]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  linarith

/-- **Global cubic-cosine line modulus bound (`u ≥ 0`, no `D * u ≤ 4` restriction):**
integrates `cos(u (X - X')) ≤ 1 - u^2 (X - X')^2 / 2 + κ u^3 |X - X'|^3` over
`pairLaw P`. -/
theorem StandardizedLaw.norm_marginalCharFun_sq_le_line
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {D u : ℝ} (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D) (hu : 0 ≤ u) :
    ‖marginalCharFun P u‖ ^ 2 ≤ 1 - u ^ 2 + 2 * fourierProfileKappa * D * u ^ 3 := by
  have hbase := hP.norm_marginalCharFun_sq_le_line_exact hu
  have hκ_nn : 0 ≤ fourierProfileKappa := by unfold fourierProfileKappa; norm_num
  have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg hu 3
  have hmul :
      2 * fourierProfileKappa * (thirdAbsoluteMoment P + surrogateEta P) * u ^ 3 ≤
        2 * fourierProfileKappa * D * u ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ hu3_nn
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  linarith

/-- Square-root modulus form of `StandardizedLaw.norm_marginalCharFun_sq_le_line`. -/
theorem StandardizedLaw.norm_marginalCharFun_le_sqrt_line
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {D u : ℝ} (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D) (hu : 0 ≤ u) :
    ‖marginalCharFun P u‖ ≤ Real.sqrt (1 - u ^ 2 + 2 * fourierProfileKappa * D * u ^ 3) := by
  rw [← Real.sqrt_sq (norm_nonneg (marginalCharFun P u))]
  exact Real.sqrt_le_sqrt (hP.norm_marginalCharFun_sq_le_line hD hu)

/-- **Curved modulus profile bound (`D * u ∈ [4, 2π]`):**
for `0 < D`, `thirdAbsoluteMoment P + surrogateEta P ≤ D`, and any outward lower
bound `0 ≤ scaleLo ≤ fourierProfileA0`,
`‖marginalCharFun P u‖^2 ≤ 1 - 2 * scaleLo * (1 - cos(D u)) / D^2`. -/
theorem StandardizedLaw.norm_marginalCharFun_sq_le_curve
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {D scaleLo u : ℝ} (hD_pos : 0 < D)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hscale0 : 0 ≤ scaleLo) (hscale : scaleLo ≤ fourierProfileA0)
    (hu0 : 0 ≤ u) (hDu4 : 4 ≤ D * u) (hDu2pi : D * u ≤ 2 * Real.pi) :
    ‖marginalCharFun P u‖ ^ 2 ≤ 1 - 2 * scaleLo * (1 - Real.cos (D * u)) / D ^ 2 := by
  let _ := hscale0
  have hbase := hP.norm_marginalCharFun_sq_le_fourierProfileQ_of_le hD u
  rw [abs_of_nonneg hu0, fourierProfileQ_eq_mid_on_Icc ⟨hDu4, hDu2pi⟩] at hbase
  have hu_ne : u ≠ 0 := by
    intro hu_eq
    rw [hu_eq, mul_zero] at hDu4
    linarith
  have hcancel :
      2 * u ^ 2 * (fourierProfileA0 * (1 - Real.cos (D * u)) / (D * u) ^ 2) =
        2 * fourierProfileA0 * (1 - Real.cos (D * u)) / D ^ 2 := by
    field_simp [hD_pos.ne', hu_ne]
  rw [hcancel] at hbase
  have h1cos : 0 ≤ 1 - Real.cos (D * u) := sub_nonneg.mpr (Real.cos_le_one _)
  have hmono :
      2 * scaleLo * (1 - Real.cos (D * u)) / D ^ 2 ≤
        2 * fourierProfileA0 * (1 - Real.cos (D * u)) / D ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale zero_le_two) h1cos
  linarith

/-- Square-root modulus form of `StandardizedLaw.norm_marginalCharFun_sq_le_curve`. -/
theorem StandardizedLaw.norm_marginalCharFun_le_sqrt_curve
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {D scaleLo u : ℝ} (hD_pos : 0 < D)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hscale0 : 0 ≤ scaleLo) (hscale : scaleLo ≤ fourierProfileA0)
    (hu0 : 0 ≤ u) (hDu4 : 4 ≤ D * u) (hDu2pi : D * u ≤ 2 * Real.pi) :
    ‖marginalCharFun P u‖ ≤
      Real.sqrt (1 - 2 * scaleLo * (1 - Real.cos (D * u)) / D ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (marginalCharFun P u))]
  exact Real.sqrt_le_sqrt
    (hP.norm_marginalCharFun_sq_le_curve hD_pos hD hscale0 hscale hu0 hDu4 hDu2pi)

/-! ## 5. Cell-Level Surrogate and Imaginary-Part `prawitzCellJsquare` Bounds -/

/-- Cell-level squared imaginary-part coefficient
`min ((r - 1) * (r + 5 / 3)) (r ^ 2 - zetaLo ^ 2) / 36` (`sections/fourier.tex`,
lines 1779, 1808, 1837). -/
def prawitzCellJsquare (r zetaLo : ℝ) : ℝ :=
  min ((r - 1) * (r + 5 / 3)) (r ^ 2 - zetaLo ^ 2) / 36

/-- Relation `prawitzCellJsquare r zetaLo = compensatedSkewCapG r zetaLo / 36`. -/
theorem prawitzCellJsquare_eq_compensatedSkewCapG_div (r zetaLo : ℝ) :
    prawitzCellJsquare r zetaLo = compensatedSkewCapG r zetaLo / 36 := rfl

/-- Nonnegativity `0 ≤ prawitzCellJsquare r zetaLo` when `1 ≤ r` and `0 ≤ zetaLo ≤ r`. -/
theorem prawitzCellJsquare_nonneg {r zetaLo : ℝ}
    (hr1 : 1 ≤ r) (hzeta0 : 0 ≤ zetaLo) (hzeta_r : zetaLo ≤ r) :
    0 ≤ prawitzCellJsquare r zetaLo := by
  unfold prawitzCellJsquare
  refine div_nonneg (le_min ?_ ?_) (by norm_num)
  · exact mul_nonneg (by linarith) (by linarith)
  · have hsq : zetaLo ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hzeta0 hzeta_r 2
    linarith

/-- Automatic nonnegativity of `prawitzCellJsquare r zetaLo` on any nonempty cell
containing a `StandardizedLaw P` with `thirdAbsoluteMoment P ∈ Set.Icc ℓ r` and
`0 ≤ zetaLo ≤ r`. -/
theorem StandardizedLaw.prawitzCellJsquare_nonneg_of_mem
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {ℓ r zetaLo : ℝ} (hr : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hzeta0 : 0 ≤ zetaLo) (hzeta_r : zetaLo ≤ r) :
    0 ≤ prawitzCellJsquare r zetaLo :=
  prawitzCellJsquare_nonneg (hP.thirdAbsoluteMoment_ge_one.trans hr.2) hzeta0 hzeta_r

/-- Unconditional inequality `max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ≤ surrogateZeta P`
valid even when `P {0} > 0`. -/
theorem StandardizedLaw.Hstar_le_surrogateZeta
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ≤ surrogateZeta P :=
  max_le hP.absFirstMoment_le_surrogateZeta hP.surrogateB_le_surrogateZeta

/-- **Support-free cell `D`-ceiling (`thirdAbsoluteMoment P + surrogateEta P ≤ r + hHi`):**
uses ONLY `StandardizedLaw P`, `thirdAbsoluteMoment P ∈ [ℓ, r]`, and
`max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ [hLo, hHi]`
(preserving full zero-atom generality). -/
theorem StandardizedLaw.surrogateEta_add_le_of_Hstar_mem
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {ℓ r hLo hHi : ℝ}
    (hr : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc hLo hHi) :
    thirdAbsoluteMoment P + surrogateEta P ≤ r + hHi := by
  have hη : surrogateEta P ≤ hHi := (hP.surrogate_cell_bounds hH hr).1
  linarith [hr.2]

/-- Root-namespace alias of `StandardizedLaw.surrogateEta_add_le_of_Hstar_mem`. -/
theorem surrogateEta_add_le_of_Hstar_mem
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {ℓ r hLo hHi : ℝ}
    (hr : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc hLo hHi) :
    thirdAbsoluteMoment P + surrogateEta P ≤ r + hHi :=
  hP.surrogateEta_add_le_of_Hstar_mem hr hH

/-- Cell-level lower bound `zetaLo ≤ surrogateZeta P` from
`zetaLo ≤ max hLo (max (2 / hHi - r) betaR)` and `betaR ≤ surrogateB r`
(valid with arbitrary zero-atom mass `P {0} ≥ 0`, without claiming
`hLo ≤ absFirstMoment P`). -/
theorem StandardizedLaw.zetaLo_le_surrogateZeta_of_cell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {ℓ r hLo hHi betaR zetaLo : ℝ}
    (hr : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc hLo hHi)
    (hbeta : betaR ≤ surrogateB r)
    (hzeta_bound : zetaLo ≤ max hLo (max (2 / hHi - r) betaR)) :
    zetaLo ≤ surrogateZeta P := by
  have hcell_zeta := (hP.surrogate_cell_bounds hH hr).2
  have hmono :
      max hLo (max (2 / hHi - r) betaR) ≤
        max hLo (max (2 / hHi - r) (surrogateB r)) :=
    max_le_max le_rfl (max_le_max le_rfl hbeta)
  exact (hzeta_bound.trans hmono).trans hcell_zeta

/-- Minimal-premise imaginary-part square bound from `thirdAbsoluteMoment P ≤ r`
and `0 ≤ zetaLo ≤ surrogateZeta P`. -/
theorem StandardizedLaw.im_marginalCharFun_sq_le_cellJsquare_of_zeta_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r zetaLo : ℝ} (hr : thirdAbsoluteMoment P ≤ r)
    (hzeta0 : 0 ≤ zetaLo) (hzeta : zetaLo ≤ surrogateZeta P) (u : ℝ) :
    (marginalCharFun P u).im ^ 2 ≤ prawitzCellJsquare r zetaLo * u ^ 6 := by
  rw [prawitzCellJsquare_eq_compensatedSkewCapG_div]
  exact (hP.im_marginalCharFun_sq_le_compensatedSkewCapG hr hzeta0 hzeta u).trans_eq (by ring)

/-- **Cell-level imaginary-part `jsquare` bound:**
uses ONLY `StandardizedLaw P`, `thirdAbsoluteMoment P ∈ [ℓ, r]`, and
`max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ [hLo, hHi]`, with
zero bounded-support, higher-moment, or no-zero-atom premises. -/
theorem StandardizedLaw.im_marginalCharFun_sq_le_cellJsquare
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {ℓ r hLo hHi betaR zetaLo : ℝ}
    (hr : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc hLo hHi)
    (hhLo_pos : 0 < hLo) (hhLo_hi : hLo ≤ hHi)
    (hbeta0 : 0 ≤ betaR) (hbeta : betaR ≤ surrogateB r)
    (hzeta0 : 0 ≤ zetaLo) (hzeta_r : zetaLo ≤ r)
    (hzeta_bound : zetaLo ≤ max hLo (max (2 / hHi - r) betaR)) (u : ℝ) :
    (marginalCharFun P u).im ^ 2 ≤ prawitzCellJsquare r zetaLo * u ^ 6 := by
  have _ := hhLo_pos
  have _ := hhLo_hi
  have _ := hbeta0
  have _ := hzeta_r
  exact hP.im_marginalCharFun_sq_le_cellJsquare_of_zeta_le hr.2 hzeta0
    (hP.zetaLo_le_surrogateZeta_of_cell hr hH hbeta hzeta_bound) u

/-! ## 6. `SqChoiceMode` Mathematics and Divided-`u^3` Sign Transfer -/

/-- **`SqChoiceMode.left`:** if `x ∈ [a, b]` and `a + b ≤ 0`, then `x^2 ≤ a^2`. -/
theorem sq_le_of_mem_Icc_of_sum_nonpos {a b x : ℝ}
    (hx : x ∈ Set.Icc a b) (hsum : a + b ≤ 0) : x ^ 2 ≤ a ^ 2 := by
  have h1 : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have h2 : 0 ≤ -(x + a) := by linarith [hx.2]
  nlinarith [mul_nonneg h1 h2]

/-- **`SqChoiceMode.right`:** if `x ∈ [a, b]` and `0 ≤ a + b`, then `x^2 ≤ b^2`. -/
theorem sq_le_of_mem_Icc_of_sum_nonneg {a b x : ℝ}
    (hx : x ∈ Set.Icc a b) (hsum : 0 ≤ a + b) : x ^ 2 ≤ b ^ 2 := by
  have h1 : 0 ≤ b - x := sub_nonneg.mpr hx.2
  have h2 : 0 ≤ x + b := by linarith [hx.1]
  nlinarith [mul_nonneg h1 h2]

/-- **`SqChoiceMode.const`:** if `x ∈ [a, b]`, `a^2 ≤ C`, and `b^2 ≤ C`, then `x^2 ≤ C`. -/
theorem sq_le_of_mem_Icc_of_sq_le {a b x C : ℝ}
    (hx : x ∈ Set.Icc a b) (ha : a ^ 2 ≤ C) (hb : b ^ 2 ≤ C) : x ^ 2 ≤ C := by
  rcases le_total (a + b) 0 with hsum | hsum
  · exact (sq_le_of_mem_Icc_of_sum_nonpos hx hsum).trans ha
  · exact (sq_le_of_mem_Icc_of_sum_nonneg hx hsum).trans hb

/-- Convex-hull endpoint bound `x^2 ≤ max (a^2) (b^2)` for `x ∈ [a, b]`. -/
theorem sq_le_max_sq_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    x ^ 2 ≤ max (a ^ 2) (b ^ 2) :=
  sq_le_of_mem_Icc_of_sq_le hx (le_max_left _ _) (le_max_right _ _)

/-- Real value selected by `mode : SqChoiceMode` for endpoints `(a, b)`. -/
def sqChoiceReal (mode : SqChoiceMode) (a b : ℝ) : ℝ :=
  match mode with
  | .left => a ^ 2
  | .right => b ^ 2
  | .const cap => cap.toReal

/-- Nonnegativity of `sqChoiceReal mode a b`. -/
theorem sqChoiceReal_nonneg (mode : SqChoiceMode) (a b : ℝ) :
    0 ≤ sqChoiceReal mode a b := by
  cases mode with
  | left => exact sq_nonneg a
  | right => exact sq_nonneg b
  | const cap => exact cap.toReal_nonneg

/-- Exact `u^3`-factorization `diff + (diff + (r - 1) u^3 / 6) = u^3 * (2 * diff / u^3 + (r - 1) / 6)`
for `u ≠ 0` (`sections/fourier.tex`, line 1988). -/
theorem add_shift_cube_eq {diff r u : ℝ} (hu : u ≠ 0) :
    diff + (diff + (r - 1) * u ^ 3 / 6) =
      u ^ 3 * (2 * diff / u ^ 3 + (r - 1) / 6) := by
  field_simp [hu]
  ring

/-- Divided-`u^3` sign transfer (`≤ 0`): for `0 < u`,
`2 * diff / u^3 + (r - 1) / 6 ≤ 0` implies `diff + (diff + (r - 1) u^3 / 6) ≤ 0`. -/
theorem add_shift_cube_nonpos_of_div_nonpos {diff r u : ℝ} (hu : 0 < u)
    (hdiv : 2 * diff / u ^ 3 + (r - 1) / 6 ≤ 0) :
    diff + (diff + (r - 1) * u ^ 3 / 6) ≤ 0 := by
  rw [add_shift_cube_eq hu.ne']
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hu.le 3) hdiv

/-- Divided-`u^3` sign transfer (`≥ 0`): for `0 < u`,
`0 ≤ 2 * diff / u^3 + (r - 1) / 6` implies `0 ≤ diff + (diff + (r - 1) u^3 / 6)`. -/
theorem add_shift_cube_nonneg_of_div_nonneg {diff r u : ℝ} (hu : 0 < u)
    (hdiv : 0 ≤ 2 * diff / u ^ 3 + (r - 1) / 6) :
    0 ≤ diff + (diff + (r - 1) * u ^ 3 / 6) := by
  rw [add_shift_cube_eq hu.ne']
  exact mul_nonneg (pow_nonneg hu.le 3) hdiv

/-- Specialization of `add_shift_cube_eq` to `diff = cos u - exp(-u^2 / 2)`. -/
theorem cosSubGaussian_sum_eq_cube_mul {r u : ℝ} (hu : u ≠ 0) :
    (Real.cos u - Real.exp (-u ^ 2 / 2)) +
        ((Real.cos u - Real.exp (-u ^ 2 / 2)) + (r - 1) * u ^ 3 / 6) =
      u ^ 3 * (2 * (Real.cos u - Real.exp (-u ^ 2 / 2)) / u ^ 3 + (r - 1) / 6) :=
  add_shift_cube_eq hu

/-- Specialization of `add_shift_cube_nonpos_of_div_nonpos` to
`diff = cos u - exp(-u^2 / 2)` (`SqChoiceMode.left` sign gate for `E_0`). -/
theorem cosSubGaussian_sum_nonpos_of_div_nonpos {r u : ℝ} (hu : 0 < u)
    (hdiv : 2 * (Real.cos u - Real.exp (-u ^ 2 / 2)) / u ^ 3 + (r - 1) / 6 ≤ 0) :
    (Real.cos u - Real.exp (-u ^ 2 / 2)) +
      ((Real.cos u - Real.exp (-u ^ 2 / 2)) + (r - 1) * u ^ 3 / 6) ≤ 0 :=
  add_shift_cube_nonpos_of_div_nonpos hu hdiv

/-- Specialization of `add_shift_cube_nonneg_of_div_nonneg` to
`diff = cos u - exp(-u^2 / 2)` (`SqChoiceMode.right` sign gate for `E_0`). -/
theorem cosSubGaussian_sum_nonneg_of_div_nonneg {r u : ℝ} (hu : 0 < u)
    (hdiv : 0 ≤ 2 * (Real.cos u - Real.exp (-u ^ 2 / 2)) / u ^ 3 + (r - 1) / 6) :
    0 ≤ (Real.cos u - Real.exp (-u ^ 2 / 2)) +
      ((Real.cos u - Real.exp (-u ^ 2 / 2)) + (r - 1) * u ^ 3 / 6) :=
  add_shift_cube_nonneg_of_div_nonneg hu hdiv

/-! ## 7. Coordinate-Disk Modulus and Uncompensated Gaussian Difference (`u ∈ [0, π]`) -/

/-- Two-sided real-part enclosure on `u ∈ [0, π]` under `thirdAbsoluteMoment P ≤ r`:
`cos u ≤ (marginalCharFun P u).re ≤ cos u + (r - 1) * u^3 / 6`. -/
theorem StandardizedLaw.re_marginalCharFun_mem_Icc
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) (hr : thirdAbsoluteMoment P ≤ r) :
    (marginalCharFun P u).re ∈
      Set.Icc (Real.cos u) (Real.cos u + (r - 1) * u ^ 3 / 6) := by
  refine ⟨hP.re_marginalCharFun_ge_cos hu, ?_⟩
  have h1 := hP.re_marginalCharFun_le_cos_add hu
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu.1 3
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hr 1) hu3
  linarith

/-- Two-sided real-part Gaussian difference enclosure on `u ∈ [0, π]` under
`thirdAbsoluteMoment P ≤ r`:
`cos u - exp(-u^2 / 2) ≤ (marginalCharFun P u - exp(-u^2 / 2)).re ≤ (cos u - exp(-u^2 / 2)) + (r - 1) * u^3 / 6`. -/
theorem StandardizedLaw.re_marginalCharFun_sub_exp_mem_Icc
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) (hr : thirdAbsoluteMoment P ≤ r) :
    (marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)).re ∈
      Set.Icc (Real.cos u - Real.exp (-u ^ 2 / 2))
        ((Real.cos u - Real.exp (-u ^ 2 / 2)) + (r - 1) * u ^ 3 / 6) := by
  obtain ⟨hlo, hhi⟩ := hP.re_marginalCharFun_mem_Icc hu hr
  simp only [Complex.sub_re, Complex.ofReal_re, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- General complex norm bound `‖z‖ ≤ √(sqRe + sqIm)` from `z.re^2 ≤ sqRe` and `z.im^2 ≤ sqIm`. -/
theorem norm_complex_le_sqrt_of_sq_le {z : ℂ} {sqRe sqIm : ℝ}
    (hre : z.re ^ 2 ≤ sqRe) (him : z.im ^ 2 ≤ sqIm) :
    ‖z‖ ≤ Real.sqrt (sqRe + sqIm) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_sqrt (add_le_add hre him)

/-- Coordinate-disk modulus bound `‖marginalCharFun P u‖ ≤ √(sqRe + jsq * u^6)`
whenever `(marginalCharFun P u).re^2 ≤ sqRe` and `(marginalCharFun P u).im^2 ≤ jsq * u^6`. -/
theorem norm_marginalCharFun_le_sqrt_of_sq_le
    (P : ProbabilityMeasure ℝ) {u sqRe jsq : ℝ}
    (hre : (marginalCharFun P u).re ^ 2 ≤ sqRe)
    (him : (marginalCharFun P u).im ^ 2 ≤ jsq * u ^ 6) :
    ‖marginalCharFun P u‖ ≤ Real.sqrt (sqRe + jsq * u ^ 6) :=
  norm_complex_le_sqrt_of_sq_le hre him

/-- Uncompensated Gaussian-difference coordinate bound
`‖marginalCharFun P u - exp(-u^2 / 2)‖ ≤ √(sqErr + jsq * u^6)` whenever
`((marginalCharFun P u).re - exp(-u^2 / 2))^2 ≤ sqErr` and
`(marginalCharFun P u).im^2 ≤ jsq * u^6`. -/
theorem norm_marginalCharFun_sub_exp_le_sqrt_of_sq_le
    (P : ProbabilityMeasure ℝ) {u sqErr jsq : ℝ}
    (hre : ((marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)) ^ 2 ≤ sqErr)
    (him : (marginalCharFun P u).im ^ 2 ≤ jsq * u ^ 6) :
    ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤
      Real.sqrt (sqErr + jsq * u ^ 6) := by
  refine norm_complex_le_sqrt_of_sq_le ?_ ?_
  · simpa only [Complex.sub_re, Complex.ofReal_re] using hre
  · simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using him

/-- Complex-`re` variant of `norm_marginalCharFun_sub_exp_le_sqrt_of_sq_le`. -/
theorem norm_marginalCharFun_sub_exp_le_sqrt_of_re_sq_le
    (P : ProbabilityMeasure ℝ) {u sqErr jsq : ℝ}
    (hre : (marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)).re ^ 2 ≤ sqErr)
    (him : (marginalCharFun P u).im ^ 2 ≤ jsq * u ^ 6) :
    ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤
      Real.sqrt (sqErr + jsq * u ^ 6) :=
  norm_marginalCharFun_sub_exp_le_sqrt_of_sq_le P
    (by simpa only [Complex.sub_re, Complex.ofReal_re] using hre) him

/-- Anchored coordinate-disk bound on `u ∈ [0, π]` for any `StandardizedLaw P` with
`thirdAbsoluteMoment P ≤ r`: reduces `‖marginalCharFun P u‖ ≤ √(sqRe + jsq * u^6)` to
`(marginalCharFun P u).im^2 ≤ jsq * u^6` and `x^2 ≤ sqRe` on
`[cos u, cos u + (r - 1) u^3 / 6]`. -/
theorem StandardizedLaw.norm_marginalCharFun_le_coord
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r sqRe jsq u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hre : ∀ x ∈ Set.Icc (Real.cos u) (Real.cos u + (r - 1) * u ^ 3 / 6), x ^ 2 ≤ sqRe)
    (him : (marginalCharFun P u).im ^ 2 ≤ jsq * u ^ 6) :
    ‖marginalCharFun P u‖ ≤ Real.sqrt (sqRe + jsq * u ^ 6) :=
  norm_marginalCharFun_le_sqrt_of_sq_le P
    (hre _ (hP.re_marginalCharFun_mem_Icc hu hr)) him

/-- Anchored uncompensated Gaussian-difference bound on `u ∈ [0, π]` for any
`StandardizedLaw P` with `thirdAbsoluteMoment P ≤ r`: reduces
`‖marginalCharFun P u - exp(-u^2 / 2)‖ ≤ √(sqErr + jsq * u^6)` to
`(marginalCharFun P u).im^2 ≤ jsq * u^6` and `x^2 ≤ sqErr` on
`[cos u - exp(-u^2 / 2), (cos u - exp(-u^2 / 2)) + (r - 1) u^3 / 6]`. -/
theorem StandardizedLaw.norm_marginalCharFun_sub_exp_le_coord
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r sqErr jsq u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hre : ∀ x ∈ Set.Icc (Real.cos u - Real.exp (-u ^ 2 / 2))
      ((Real.cos u - Real.exp (-u ^ 2 / 2)) + (r - 1) * u ^ 3 / 6), x ^ 2 ≤ sqErr)
    (him : (marginalCharFun P u).im ^ 2 ≤ jsq * u ^ 6) :
    ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤
      Real.sqrt (sqErr + jsq * u ^ 6) :=
  norm_marginalCharFun_sub_exp_le_sqrt_of_re_sq_le P
    (hre _ (hP.re_marginalCharFun_sub_exp_mem_Icc hu hr)) him

/-- `SqChoiceMode.left` uncompensated Gaussian-difference bound on `u ∈ (0, π]`
via the divided-`u^3` sign gate `2 * (cos u - exp(-u^2 / 2)) / u^3 + (r - 1) / 6 ≤ 0`. -/
theorem StandardizedLaw.norm_marginalCharFun_sub_exp_le_coord_left
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r jsq u : ℝ} (hu0 : 0 < u) (hupi : u ≤ Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hdiv : 2 * (Real.cos u - Real.exp (-u ^ 2 / 2)) / u ^ 3 + (r - 1) / 6 ≤ 0)
    (him : (marginalCharFun P u).im ^ 2 ≤ jsq * u ^ 6) :
    ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤
      Real.sqrt ((Real.cos u - Real.exp (-u ^ 2 / 2)) ^ 2 + jsq * u ^ 6) :=
  hP.norm_marginalCharFun_sub_exp_le_coord ⟨hu0.le, hupi⟩ hr
    (fun _ hx => sq_le_of_mem_Icc_of_sum_nonpos hx
      (cosSubGaussian_sum_nonpos_of_div_nonpos hu0 hdiv))
    him

/-- `SqChoiceMode.right` uncompensated Gaussian-difference bound on `u ∈ (0, π]`
via the divided-`u^3` sign gate `0 ≤ 2 * (cos u - exp(-u^2 / 2)) / u^3 + (r - 1) / 6`. -/
theorem StandardizedLaw.norm_marginalCharFun_sub_exp_le_coord_right
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r jsq u : ℝ} (hu0 : 0 < u) (hupi : u ≤ Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hdiv : 0 ≤ 2 * (Real.cos u - Real.exp (-u ^ 2 / 2)) / u ^ 3 + (r - 1) / 6)
    (him : (marginalCharFun P u).im ^ 2 ≤ jsq * u ^ 6) :
    ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤
      Real.sqrt
        (((Real.cos u - Real.exp (-u ^ 2 / 2)) + (r - 1) * u ^ 3 / 6) ^ 2 + jsq * u ^ 6) :=
  hP.norm_marginalCharFun_sub_exp_le_coord ⟨hu0.le, hupi⟩ hr
    (fun _ hx => sq_le_of_mem_Icc_of_sum_nonneg hx
      (cosSubGaussian_sum_nonneg_of_div_nonneg hu0 hdiv))
    him

/-! ## 8. Uncompensated `n`-th Power Difference (`geom` & `triangle`) and Score Finalizers -/

/-- Division-free finite geometric sum `∑_{j = 0}^{n - 1} m^j g^(n - 1 - j)`
appearing in `norm_pow_sub_ofReal_pow_le_min` (`sections/fourier.tex`, line 1959). -/
def prawitzGeomSum (n : ℕ) (m g : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, m ^ j * g ^ (n - 1 - j)

/-- Nonnegativity `0 ≤ prawitzGeomSum n m g` for `0 ≤ m` and `0 ≤ g`. -/
theorem prawitzGeomSum_nonneg {m g : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g) (n : ℕ) :
    0 ≤ prawitzGeomSum n m g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hm _) (pow_nonneg hg _)

/-- Monotonicity of `prawitzGeomSum n m g` in `0 ≤ m₁ ≤ m₂` and `0 ≤ g₁ ≤ g₂`. -/
theorem prawitzGeomSum_mono {m₁ m₂ g₁ g₂ : ℝ}
    (hm0 : 0 ≤ m₁) (hm : m₁ ≤ m₂) (hg0 : 0 ≤ g₁) (hg : g₁ ≤ g₂) (n : ℕ) :
    prawitzGeomSum n m₁ g₁ ≤ prawitzGeomSum n m₂ g₂ := by
  unfold prawitzGeomSum
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul (pow_le_pow_left₀ hm0 hm j) (pow_le_pow_left₀ hg0 hg (n - 1 - j))
    (pow_nonneg hg0 _) (pow_nonneg (hm0.trans hm) _)

/-- Division-free `geom` branch of `norm_pow_sub_ofReal_pow_le_min`:
`‖f^n - g^n‖ ≤ E₀ * ∑_{j < n} m^j G^(n - 1 - j)` whenever `0 ≤ g ≤ G`, `‖f‖ ≤ m`,
and `‖f - g‖ ≤ E₀`. -/
theorem norm_pow_sub_ofReal_pow_le_geom (f : ℂ) {g G m E₀ : ℝ}
    (hg0 : 0 ≤ g) (hg : g ≤ G) (hf : ‖f‖ ≤ m) (hfg : ‖f - (g : ℂ)‖ ≤ E₀) (n : ℕ) :
    ‖f ^ n - (g : ℂ) ^ n‖ ≤
      E₀ * ∑ j ∈ Finset.range n, m ^ j * G ^ (n - 1 - j) := by
  have hm0 : 0 ≤ m := (norm_nonneg f).trans hf
  have hE0 : 0 ≤ E₀ := (norm_nonneg _).trans hfg
  have hmin := (norm_pow_sub_ofReal_pow_le_min f hg0 hf hfg n).trans (min_le_left _ _)
  have hsum :
      (∑ j ∈ Finset.range n, m ^ j * g ^ (n - 1 - j)) ≤
        ∑ j ∈ Finset.range n, m ^ j * G ^ (n - 1 - j) :=
    prawitzGeomSum_mono hm0 le_rfl hg0 hg n
  exact hmin.trans (mul_le_mul_of_nonneg_left hsum hE0)

/-- `triangle` branch of `norm_pow_sub_ofReal_pow_le_min`:
`‖f^n - g^n‖ ≤ m^n + G^n` whenever `0 ≤ g ≤ G` and `‖f‖ ≤ m`. -/
theorem norm_pow_sub_ofReal_pow_le_triangle (f : ℂ) {g G m : ℝ}
    (hg0 : 0 ≤ g) (hg : g ≤ G) (hf : ‖f‖ ≤ m) (n : ℕ) :
    ‖f ^ n - (g : ℂ) ^ n‖ ≤ m ^ n + G ^ n := by
  have hmin :=
    (norm_pow_sub_ofReal_pow_le_min f hg0 hf le_rfl n).trans (min_le_right _ _)
  exact hmin.trans (add_le_add le_rfl (pow_le_pow_left₀ hg0 hg n))

/-- **Uncompensated `geom` `n`-th power difference bound** (`sections/fourier.tex`,
line 1959, division-free finite sum without `1 / (m - g)`):
for any `m` with `‖marginalCharFun P u‖ ≤ m` and `E₀` with
`‖marginalCharFun P u - exp(-u^2 / 2)‖ ≤ E₀`,
`‖marginalCharFun P u ^ n - exp(-n u^2 / 2)‖ ≤ E₀ * ∑_{j < n} m^j exp(-u^2 / 2)^(n - 1 - j)`. -/
theorem norm_marginalCharFun_pow_sub_exp_le_geom
    (P : ProbabilityMeasure ℝ) (n : ℕ) (u : ℝ)
    {m E₀ : ℝ} (hm : ‖marginalCharFun P u‖ ≤ m)
    (hE : ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤ E₀) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      E₀ * ∑ j ∈ Finset.range n, m ^ j * Real.exp (-u ^ 2 / 2) ^ (n - 1 - j) :=
  (norm_marginalCharFun_pow_sub_exp_le_min P n u hm hE).trans (min_le_left _ _)

/-- **Uncompensated `triangle` `n`-th power difference bound** (`sections/fourier.tex`,
line 1959): for any `m` with `‖marginalCharFun P u‖ ≤ m`,
`‖marginalCharFun P u ^ n - exp(-n u^2 / 2)‖ ≤ m^n + exp(-u^2 / 2)^n`. -/
theorem norm_marginalCharFun_pow_sub_exp_le_triangle
    (P : ProbabilityMeasure ℝ) (n : ℕ) (u : ℝ)
    {m : ℝ} (hm : ‖marginalCharFun P u‖ ≤ m) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      m ^ n + Real.exp (-u ^ 2 / 2) ^ n :=
  (norm_marginalCharFun_pow_sub_exp_le_min P n u hm le_rfl).trans (min_le_right _ _)

/-- Monotone upper-envelope `geom` wrapper allowing an outward upper bound
`Real.exp (-u^2 / 2) ≤ G` (for Darboux interval enclosures). -/
theorem norm_marginalCharFun_pow_sub_exp_le_geom_of_exp_le
    (P : ProbabilityMeasure ℝ) (n : ℕ) (u : ℝ)
    {m E₀ G : ℝ} (hm : ‖marginalCharFun P u‖ ≤ m)
    (hE : ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤ E₀)
    (hG : Real.exp (-u ^ 2 / 2) ≤ G) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      E₀ * ∑ j ∈ Finset.range n, m ^ j * G ^ (n - 1 - j) := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  have hE0 : 0 ≤ E₀ := (norm_nonneg _).trans hE
  have hsum :
      (∑ j ∈ Finset.range n, m ^ j * Real.exp (-u ^ 2 / 2) ^ (n - 1 - j)) ≤
        ∑ j ∈ Finset.range n, m ^ j * G ^ (n - 1 - j) :=
    prawitzGeomSum_mono hm0 le_rfl (Real.exp_pos _).le hG n
  exact (norm_marginalCharFun_pow_sub_exp_le_geom P n u hm hE).trans
    (mul_le_mul_of_nonneg_left hsum hE0)

/-- Monotone upper-envelope `triangle` wrapper allowing an outward upper bound
`Real.exp (-u^2 / 2) ≤ G`. -/
theorem norm_marginalCharFun_pow_sub_exp_le_triangle_of_exp_le
    (P : ProbabilityMeasure ℝ) (n : ℕ) (u : ℝ)
    {m G : ℝ} (hm : ‖marginalCharFun P u‖ ≤ m)
    (hG : Real.exp (-u ^ 2 / 2) ≤ G) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      m ^ n + G ^ n :=
  (norm_marginalCharFun_pow_sub_exp_le_triangle P n u hm).trans
    (add_le_add le_rfl (pow_le_pow_left₀ (Real.exp_pos _).le hG n))

/-- Dot-notation alias on `StandardizedLaw` for `norm_marginalCharFun_pow_sub_exp_le_geom`. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_sub_exp_le_geom
    {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P) (n : ℕ) (u : ℝ)
    {m E₀ : ℝ} (hm : ‖marginalCharFun P u‖ ≤ m)
    (hE : ‖marginalCharFun P u - (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤ E₀) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      E₀ * ∑ j ∈ Finset.range n, m ^ j * Real.exp (-u ^ 2 / 2) ^ (n - 1 - j) :=
  BerryEsseen.norm_marginalCharFun_pow_sub_exp_le_geom P n u hm hE

/-- Dot-notation alias on `StandardizedLaw` for `norm_marginalCharFun_pow_sub_exp_le_triangle`. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_sub_exp_le_triangle
    {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P) (n : ℕ) (u : ℝ)
    {m : ℝ} (hm : ‖marginalCharFun P u‖ ≤ m) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      m ^ n + Real.exp (-u ^ 2 / 2) ^ n :=
  BerryEsseen.norm_marginalCharFun_pow_sub_exp_le_triangle P n u hm

/-- Scaled `u = c * t` form of `norm_marginalCharFun_pow_sub_exp_le_geom`, matching
the exact `-(n : ℝ) * c^2 * t^2 / 2` exponent in `prawitzEndpointSplitBound`. -/
theorem norm_marginalCharFun_mul_pow_sub_exp_le_geom
    (P : ProbabilityMeasure ℝ) (n : ℕ) (c t : ℝ)
    {m E₀ : ℝ} (hm : ‖marginalCharFun P (c * t)‖ ≤ m)
    (hE : ‖marginalCharFun P (c * t) - (Real.exp (-(c * t) ^ 2 / 2) : ℂ)‖ ≤ E₀) :
    ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ ≤
      E₀ * ∑ j ∈ Finset.range n, m ^ j * Real.exp (-(c * t) ^ 2 / 2) ^ (n - 1 - j) := by
  have hexp : -(n : ℝ) * c ^ 2 * t ^ 2 / 2 = -(n : ℝ) * (c * t) ^ 2 / 2 := by ring
  rw [hexp]
  exact norm_marginalCharFun_pow_sub_exp_le_geom P n (c * t) hm hE

/-- Scaled `u = c * t` form of `norm_marginalCharFun_pow_sub_exp_le_triangle`, matching
the exact `-(n : ℝ) * c^2 * t^2 / 2` exponent in `prawitzEndpointSplitBound`. -/
theorem norm_marginalCharFun_mul_pow_sub_exp_le_triangle
    (P : ProbabilityMeasure ℝ) (n : ℕ) (c t : ℝ)
    {m : ℝ} (hm : ‖marginalCharFun P (c * t)‖ ≤ m) :
    ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ ≤
      m ^ n + Real.exp (-(c * t) ^ 2 / 2) ^ n := by
  have hexp : -(n : ℝ) * c ^ 2 * t ^ 2 / 2 = -(n : ℝ) * (c * t) ^ 2 / 2 := by ring
  rw [hexp]
  exact norm_marginalCharFun_pow_sub_exp_le_triangle P n (c * t) hm

/-- Scaled `u = c * t` form of `norm_marginalCharFun_pow_sub_exp_le_geom_of_exp_le`. -/
theorem norm_marginalCharFun_mul_pow_sub_exp_le_geom_of_exp_le
    (P : ProbabilityMeasure ℝ) (n : ℕ) (c t : ℝ)
    {m E₀ G : ℝ} (hm : ‖marginalCharFun P (c * t)‖ ≤ m)
    (hE : ‖marginalCharFun P (c * t) - (Real.exp (-(c * t) ^ 2 / 2) : ℂ)‖ ≤ E₀)
    (hG : Real.exp (-(c * t) ^ 2 / 2) ≤ G) :
    ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ ≤
      E₀ * ∑ j ∈ Finset.range n, m ^ j * G ^ (n - 1 - j) := by
  have hexp : -(n : ℝ) * c ^ 2 * t ^ 2 / 2 = -(n : ℝ) * (c * t) ^ 2 / 2 := by ring
  rw [hexp]
  exact norm_marginalCharFun_pow_sub_exp_le_geom_of_exp_le P n (c * t) hm hE hG

/-- Scaled `u = c * t` form of `norm_marginalCharFun_pow_sub_exp_le_triangle_of_exp_le`. -/
theorem norm_marginalCharFun_mul_pow_sub_exp_le_triangle_of_exp_le
    (P : ProbabilityMeasure ℝ) (n : ℕ) (c t : ℝ)
    {m G : ℝ} (hm : ‖marginalCharFun P (c * t)‖ ≤ m)
    (hG : Real.exp (-(c * t) ^ 2 / 2) ≤ G) :
    ‖marginalCharFun P (c * t) ^ n - (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ ≤
      m ^ n + G ^ n := by
  have hexp : -(n : ℝ) * c ^ 2 * t ^ 2 / 2 = -(n : ℝ) * (c * t) ^ 2 / 2 := by ring
  rw [hexp]
  exact norm_marginalCharFun_pow_sub_exp_le_triangle_of_exp_le P n (c * t) hm hG

/-- Nonnegativity `0 ≤ prawitzEndpointSplitBound P n r c τ ε_L ε_H` under the
endpoint-split hypotheses (inherited from `0 ≤ prawitzFourTermBound P n c τ`). -/
theorem StandardizedLaw.prawitzEndpointSplitBound_nonneg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {r c τ ε_L ε_H : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r) (hc : 0 < c) (hτ : τ ∈ Set.Ioc 0 1)
    (hεL0 : 0 ≤ ε_L) (hεL_τ : ε_L ≤ τ) (hεL_pi : Real.pi * ε_L ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1) :
    0 ≤ prawitzEndpointSplitBound P n r c τ ε_L ε_H :=
  (prawitzFourTermBound_nonneg P n c τ).trans
    (hP.prawitzFourTermBound_le_endpointSplit hn hr hc hτ hεL0 hεL_τ hεL_pi hεH0 hτ_εH hεH_pi)

/-- Direct strict score bound `normalizedScore P n < target` from
`prawitzEndpointSplitBound P n r c τ ε_L ε_H ≤ total` and `(√n / ℓ) * total < target`. -/
theorem StandardizedLaw.normalizedScore_lt_of_endpointSplit_lt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {ℓ r c τ ε_L ε_H total target : ℝ}
    (hℓ_pos : 0 < ℓ) (hℓ : ℓ ≤ thirdAbsoluteMoment P)
    (hr : thirdAbsoluteMoment P ≤ r) (hc : 0 < c) (hτ : τ ∈ Set.Ioc 0 1)
    (hεL0 : 0 ≤ ε_L) (hεL_τ : ε_L ≤ τ) (hεL_pi : Real.pi * ε_L ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1)
    (htotal : prawitzEndpointSplitBound P n r c τ ε_L ε_H ≤ total)
    (hlt : (Real.sqrt (n : ℝ) / ℓ) * total < target) :
    normalizedScore P n < target := by
  have hcap := hP.normalizedScore_le_prawitzEndpointSplitStripCap
    hn hℓ_pos hℓ hr hc hτ hεL0 hεL_τ hεL_pi hεH0 hτ_εH hεH_pi
  have hmul :
      (Real.sqrt (n : ℝ) / ℓ) * prawitzEndpointSplitBound P n r c τ ε_L ε_H ≤
        (Real.sqrt (n : ℝ) / ℓ) * total :=
    mul_le_mul_of_nonneg_left htotal (by positivity)
  exact (hcap.trans hmul).trans_lt hlt

/-- Exact squared strict score finalizer (`c3_interface_spec.md` §4):
from `prawitzEndpointSplitBound P n r c τ ε_L ε_H ≤ total`, `0 < target`, and
`(n : ℝ) * total^2 < (target * ℓ)^2`, deduces `normalizedScore P n < target`
without any `√n` rounding loss (`0 ≤ total` is derived automatically!). -/
theorem StandardizedLaw.normalizedScore_lt_of_endpointSplit_sq_lt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {ℓ r c τ ε_L ε_H total target : ℝ}
    (hℓ_pos : 0 < ℓ) (hℓ : ℓ ≤ thirdAbsoluteMoment P)
    (hr : thirdAbsoluteMoment P ≤ r) (hc : 0 < c) (hτ : τ ∈ Set.Ioc 0 1)
    (hεL0 : 0 ≤ ε_L) (hεL_τ : ε_L ≤ τ) (hεL_pi : Real.pi * ε_L ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1)
    (htotal : prawitzEndpointSplitBound P n r c τ ε_L ε_H ≤ total)
    (htarget_pos : 0 < target)
    (hsq : (n : ℝ) * total ^ 2 < (target * ℓ) ^ 2) :
    normalizedScore P n < target := by
  refine hP.normalizedScore_lt_of_endpointSplit_lt
    hn hℓ_pos hℓ hr hc hτ hεL0 hεL_τ hεL_pi hεH0 hτ_εH hεH_pi htotal ?_
  have htotal_nn : 0 ≤ total :=
    (hP.prawitzEndpointSplitBound_nonneg hn hr hc hτ hεL0 hεL_τ hεL_pi hεH0 hτ_εH hεH_pi).trans
      htotal
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hprod_sq : (Real.sqrt (n : ℝ) * total) ^ 2 < (target * ℓ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn_nn]
    exact hsq
  have hprod_lt : Real.sqrt (n : ℝ) * total < target * ℓ := by
    by_contra hge
    have hle : target * ℓ ≤ Real.sqrt (n : ℝ) * total := not_lt.mp hge
    have hsq_ge : (target * ℓ) ^ 2 ≤ (Real.sqrt (n : ℝ) * total) ^ 2 :=
      pow_le_pow_left₀ (mul_pos htarget_pos hℓ_pos).le hle 2
    linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hℓ_pos]
  exact hprod_lt

end

end BerryEsseen
