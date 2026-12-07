module

public import UniformTail.WindowBlock

/-! A short list of hull indices describes the successive threshold
windows covering one projected row. The length check is part of the
recursion, including rows with an empty proposed path. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.UniformTail

def pathChecks {m : ℕ} (i : Fin 840) (problem : Fin m → StripProblem index19) :
    List ProjectedCell → List (List (Fin m)) → Bool
  | [], [] => true
  | a::rows, path::paths => routesRow (probabilityStrip i) a (path.map problem) && pathChecks i problem rows paths
  | _, _ => false

theorem excluded_by_paths {m : ℕ} {i : Fin 840} {problem : Fin m → StripProblem index19}
    (exclude : ∀ j, NoisyHullExcluded (problem j)) {rows : List ProjectedCell} {paths : List (List (Fin m))}
    (passed : pathChecks i problem rows paths) : ∀ a ∈ rows, NoisyRowExcluded i a := by
  induction rows generalizing paths with
  | nil => simp
  | cons a rest ih =>
    cases paths with
    | nil => contradiction
    | cons path ps =>
      obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp passed
      intro b member
      rcases List.mem_cons.mp member with rfl | later
      · intro n hn P H f previous bad actual paid mass noise
        obtain ⟨t,mem,same,hull,account⟩ := routed_member step f.law actual paid mass
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
        exact exclude j hn f previous bad same hull account noise
      · exact ih tail b later

theorem noisy_of_excluded {t : StripProblem index19} (excluded : HullExcluded t) : NoisyHullExcluded t := by
  intro n hn P H f previous bad mass hull paid _
  exact excluded hn f previous bad mass hull paid

theorem excludes_from_bands {bands : List (List CertifiedWindow)} {i : Fin 840}
    (each : ∀ band ∈ bands, ∀ row ∈ stripRows band i, NoisyRowExcluded i row)
    {row : ProjectedCell} (member : row ∈ stripRows bands.flatten i) : NoisyRowExcluded i row := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
  obtain ⟨inside,admitted⟩ := List.mem_filter.mp hw
  obtain ⟨band,has,found⟩ := List.mem_flatten.mp inside
  exact each band has w.val.cell (List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨found,admitted⟩,rfl⟩)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.excluded_by_paths
