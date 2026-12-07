module

public import UniformTail.DensityCell

/-! Soundness of the uniform density window. Every estimate refers to the same
sample size, probability, variance, phase and integer count. -/

@[expose] public section
open Real Set
namespace Sharp.UniformTail.DensityCell

theorem sound {c : DensityCell} (ok : c.check) (massOk : c.binomial.check) {n k : ℕ}
    (hn : c.binomial.floor ≤ n) {p w u : ℝ} (prob : c.binomial.probability.Contains p)
    (hu : c.phase.Contains u) (hd : c.binomial.delta.Contains ((k:ℝ)-(n:ℝ)*p))
    (extra : 0 ≤ w-p*(1-p)) (noise : (n:ℝ)*(w-p*(1-p)) ≤ (c.noise:ℝ)) :
    c.densityRange.Contains (relativeDensity n k p w ((k:ℝ)-(n:ℝ)*p) u) := by
  let m := c.binomial
  let d := (k:ℝ)-(n:ℝ)*p
  let r := (k:ℝ)/n
  obtain ⟨floor,lo,hi,var,_,_,_,_⟩ := of_decide_eq_true massOk
  obtain ⟨wPos,ratioLo,ratioHi,central,Lneg,Upos,cap,positive⟩ := of_decide_eq_true ok
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (floor.trans_le hn)
  have w₀ : (0:ℝ) < c.baseVariance := by exact_mod_cast wPos
  have v₀ : (0:ℝ) < m.vmin := by exact_mod_cast var
  have wMin : (c.baseVariance:ℝ) ≤ w := (varianceMin_sound prob).trans (sub_nonneg.mp extra)
  have wpos := w₀.trans_le wMin
  have ⟨hk,hkn,_⟩ := c.binomial.sound massOk hn prob hd
  have segment := segment_all floor hn prob hd
  have floorVar (x : ℝ) (hx : x ∈ uIcc p r) : (m.vmin:ℝ) ≤ x*(1-x) :=
    varianceMin_sound (segment x hx)
  have original := segment p left_mem_uIcc
  have hp : p ∈ Ioo (0:ℝ) 1 :=
    ⟨(show (0:ℝ) < m.frequency.lo by exact_mod_cast lo).trans_le original.1,
     original.2.trans_lt (by exact_mod_cast hi)⟩
  have radius : |d| ≤ (m.radius:ℝ) := RationalRange.abs_le_maxAbs hd
  have error : |(n:ℝ)^2*entropy r p-d^2/(2*w)| ≤ (c.errorBound:ℝ) := by
    unfold errorBound
    push_cast
    exact entropy_variance_error floor hn hk hkn hp w₀ wMin v₀ floorVar
      (fun x hx => derivative_mem (segment x hx)) radius extra noise
  have core (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (d+t*u)^2 ≤ (n:ℝ)*w := by
    have hu' := RationalRange.abs_le_maxAbs hu
    have tr : |t*u| ≤ |u| := by
      rw [abs_mul,abs_of_nonneg ht.1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (abs_nonneg u)
    have width := (abs_add_le d (t*u)).trans (add_le_add radius (tr.trans hu'))
    have sq := pow_le_pow_left₀ (abs_nonneg _) width 2
    rw [sq_abs] at sq
    have first := (Rat.cast_le (K:=ℝ)).mpr central
    push_cast at first
    exact (sq.trans first).trans (mul_le_mul (by exact_mod_cast hn) wMin w₀.le npos.le)
  have exponential := density_exponents hk hkn wpos v₀ (floorVar r right_mem_uIcc) error core
  have factor : c.ratioRange.Contains (r*(1-r)/w) := by
    change (((1+_/_):ℚ):ℝ) ≤ _ ∧ _ ≤ (((1+_/_):ℚ):ℝ)
    push_cast
    exact variance_ratio floor hn prob hd radius w₀ wMin extra noise
  have roundedLo := (RationalRoot.real_bounds (le_of_lt ratioLo)).1.trans (sqrt_le_sqrt factor.1)
  have roundedHi := (sqrt_le_sqrt factor.2).trans (RationalRoot.real_bounds ratioHi).2
  have lowCross := term_mem hd hu 3
  have hiCross := term_mem hd hu 4
  have wScale : (2*(c.baseVariance:ℝ)) ≤ 2*w := by linarith only [wMin]
  have lowBound : u*(d+u/3)/(2*w) ≤ max 0 ((c.phaseTerm 3).hi:ℝ)/(2*(c.baseVariance:ℝ)) := by
    exact (variable_denominator (by positivity) wScale lowCross.1 lowCross.2).2
  have highBound : min 0 ((c.phaseTerm 4).lo:ℝ)/(2*(c.baseVariance:ℝ)) ≤ u*(d+u/4)/(2*w) := by
    exact (variable_denominator (by positivity) wScale hiCross.1 hiCross.2).1
  have low : (c.logRange.lo:ℝ) ≤ -(c.errorBound:ℝ)-u*(d+u/3)/(2*w) := by
    change (((-_ - _/_):ℚ):ℝ) ≤ _
    push_cast
    exact sub_le_sub_left lowBound _
  have high : (c.errorBound:ℝ)+1/(12*(m.vmin:ℝ))-u*(d+u/4)/(2*w) ≤ (c.logRange.hi:ℝ) := by
    change _ ≤ (((_-_/_+1/(12*_)):ℚ):ℝ)
    push_cast
    linarith only [highBound]
  have posR : (0:ℝ) ≤ (RationalRoot.lower c.ratioRange.lo:ℝ) := by
    exact_mod_cast (RationalRoot.brackets ratioLo.le).1
  have floorOk := (Rat.cast_le (K:=ℝ)).mpr positive
  push_cast at floorOk
  have bound := rounded_density floor hn exponential ⟨roundedLo,roundedHi⟩ posR low
    (by exact_mod_cast Lneg) high (by exact_mod_cast Upos) (by exact_mod_cast cap) floorOk
  change (((_*(1+_/_)):ℚ):ℝ) ≤ _ ∧ _ ≤ (((_/(1-_/_)):ℚ):ℝ)
  push_cast
  exact bound

end Sharp.UniformTail.DensityCell
#print axioms Sharp.UniformTail.DensityCell.sound
