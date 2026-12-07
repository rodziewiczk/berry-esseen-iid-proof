module

public import UniformTail.NormalizedMass
public import Mathlib.Analysis.Calculus.Taylor

/-! Quadratic remainder for Bernoulli relative entropy, including equality
of the two probabilities. It uses Taylor's theorem on the actual segment. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Sharp.UniformTail

private def slope (x p : ℝ) : ℝ :=
  Real.log (x/p) - Real.log ((1-x)/(1-p))

private theorem first_derivative {x p : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => entropy t p) (slope x p) x := by
  have b := sub_pos.mpr hx.2
  have q := sub_pos.mpr hp.2
  have direct := (hasDerivAt_id x).div_const p
  have comp := ((hasDerivAt_id x).const_sub 1).div_const (1-p)
  apply (((hasDerivAt_id x).mul (direct.log (div_pos hx.1 hp.1).ne')).add
    (((hasDerivAt_id x).const_sub 1).mul (comp.log (div_pos b q).ne'))).congr_deriv
  simp only [slope,id_eq]
  field_simp [hx.1.ne', hp.1.ne', b.ne', q.ne']
  ring

private theorem second_derivative {x p : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => slope t p) (1/(x*(1-x))) x := by
  have b := sub_pos.mpr hx.2
  have q := sub_pos.mpr hp.2
  have direct := (hasDerivAt_id x).div_const p
  have comp := ((hasDerivAt_id x).const_sub 1).div_const (1-p)
  apply ((direct.log (div_pos hx.1 hp.1).ne').sub (comp.log (div_pos b q).ne')).congr_deriv
  simp only [id_eq]
  field_simp [hx.1.ne', hp.1.ne', b.ne', q.ne']
  ring

theorem entropy_taylor {p r : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ ξ ∈ uIcc p r, entropy r p = (r-p)^2/(2*(ξ*(1-ξ))) := by
  have same : entropy p p = 0 := by simp [entropy, hp.1.ne', (sub_pos.mpr hp.2).ne']
  by_cases eq : p = r
  · subst r
    exact ⟨p,left_mem_uIcc,by simp [same]⟩
  let f := fun t => entropy t p
  have inside {x : ℝ} (h : x ∈ uIcc p r) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨(lt_min hp.1 hr.1).trans_le h.1, h.2.trans_lt (max_lt hp.2 hr.2)⟩
  have smooth : ContDiffOn ℝ (1+1:ℕ) f (uIcc p r) := by
    intro x h
    apply ContDiffAt.contDiffWithinAt
    have hx := inside h
    have q := sub_pos.mpr hp.2
    have b := sub_pos.mpr hx.2
    unfold f entropy
    fun_prop (disch := first | exact (div_pos hx.1 hp.1).ne' | exact (div_pos b q).ne' | positivity)
  have pd := (first_derivative hp hp).hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc eq) p left_mem_uIcc)
  have zero : derivWithin f (uIcc p r) p = 0 := by
    simpa [f,slope,hp.1.ne',(sub_pos.mpr hp.2).ne'] using pd
  obtain ⟨ξ, interior, expansion⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) eq smooth
  have member := uIoo_subset_uIcc_self interior
  have hξ := inside member
  have eqSlope : deriv f =ᶠ[𝓝 ξ] (fun t => slope t p) := by
    filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with t ht
    exact (first_derivative ht hp).deriv
  have deriv2 : iteratedDeriv 2 f ξ = 1/(ξ*(1-ξ)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, eqSlope.deriv_eq]
    exact (second_derivative hξ hp).deriv
  have linear : taylorWithinEval f 1 (uIcc p r) p r = 0 := by
    rw [show (1:ℕ) = 0+1 by rfl, taylorWithinEval_succ,taylor_within_zero_eval]
    simp [iteratedDerivWithin_one,zero,f,same]
  rw [linear,sub_zero,deriv2] at expansion
  refine ⟨ξ,member,?_⟩
  change f r = _
  rw [expansion]
  norm_num [Nat.factorial]
  field_simp [hξ.1.ne',(sub_pos.mpr hξ.2).ne']

end Sharp.UniformTail
#print axioms Sharp.UniformTail.entropy_taylor
