module

public import BerryEsseen.Analysis.CompactPrawitzEndpoint

/-! # A sufficient quadrature budget on a closed parameter interval

The two quadratures overlap between the smallest and largest possible split.
Positivity pays for that overlap, so every parameter uses the same two
frequency grids. The left parameter endpoint also gives the smallest
denominator in the normalized estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

theorem uniformPrawitzCap_le_of_slab {l a r L H T : ℝ}
    (hl : 0 < l) (hla : l ≤ a) (har : a ≤ r) (hr : r ≤ 4/3)
    (hlo : (∫ t in Ioc (l/64) (uniformPrawitzTau r), compactLowIntegrand a t) ≤ L)
    (hhi : (∫ t in Ioc (uniformPrawitzTau l) 1, compactHighIntegrand a t) ≤ H)
    (htail : uniformPrawitzTail a ≤ T)
    (hbudget : (1001/64000)*l + L + H + T ≤ (4097/10000)*l) :
    uniformPrawitzCap a ≤ 4097/10000 := by
  have ha := hl.trans_le hla
  have hr0 := ha.trans_le har
  have hτl := uniformPrawitzTau_mem hl (hla.trans (har.trans hr))
  have hτa := uniformPrawitzTau_mem ha (har.trans hr)
  have hτr := uniformPrawitzTau_mem hr0 hr
  have hτla : uniformPrawitzTau l ≤ uniformPrawitzTau a := by
    unfold uniformPrawitzTau
    linarith
  have hτar : uniformPrawitzTau a ≤ uniformPrawitzTau r := by
    unfold uniformPrawitzTau
    linarith
  have he : 0 ≤ l/64 := by positivity
  have heτ : l/64 ≤ uniformPrawitzTau r := by
    unfold uniformPrawitzTau
    linarith
  have hlow : (∫ t in Ioc 0 (uniformPrawitzTau a), compactLowIntegrand a t) ≤
      ∫ t in Ioc 0 (uniformPrawitzTau r), compactLowIntegrand a t := by
    refine setIntegral_mono_set (integrableOn_compactLow hτr) ?_
      (Ioc_subset_Ioc_right hτar).eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact compactLowIntegrand_nonneg ht.1.le a
  have hhigh : (∫ t in Ioc (uniformPrawitzTau a) 1, compactHighIntegrand a t) ≤ H := by
    apply le_trans ?_ hhi
    refine setIntegral_mono_set (integrableOn_uniformPrawitzHigh hτl) ?_
      (Ioc_subset_Ioc_left hτla).eventuallyLE
    exact Filter.Eventually.of_forall (compactHighIntegrand_nonneg a)
  have hdisj : Disjoint (Ioc 0 (l/64)) (Ioc (l/64) (uniformPrawitzTau r)) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy.1
  rw [← Ioc_union_Ioc_eq_Ioc he heτ,
    setIntegral_union hdisj measurableSet_Ioc
      ((integrableOn_compactLow hτr).mono_set (Ioc_subset_Ioc_right heτ))
      ((integrableOn_compactLow hτr).mono_set (Ioc_subset_Ioc_left he))] at hlow
  have hz := compact_endpoint_reserve hl hla (har.trans hr)
  unfold compactLowIntegrand at hlow
  rw [integral_add (integrableOn_uniformPrawitzLow hτa)
    (integrableOn_uniformPrawitzNormal hτa)] at hlow
  unfold uniformPrawitzCap
  apply (div_le_iff₀ ha).mpr
  change (∫ t in Ioc (uniformPrawitzTau a) 1,
    ‖prawitzKernelK2 t‖ * uniformPrawitzModulus a t) ≤ H at hhigh
  unfold compactLowIntegrand at hlo hz
  linarith

end BerryEsseen
