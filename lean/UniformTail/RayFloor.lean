module

public import Sharp.SignedSeed

/-! The Gaussian contact bound uses an upper bound on the normalization
scale and a lower bound on the square root of the preceding sample size.
The same pair of numbers works when the actual sample size increases. -/

@[expose] public section
noncomputable section
open Real BerryEsseen Sharp.SupportRay
namespace Sharp.UniformTail

def liftRay (e : Envelope) (m : ℕ) : Envelope := ⟨m,e.scale,e.root⟩

theorem ray_valid {e : Envelope} (valid : e.valid) {m : ℕ} (hm : e.previous ≤ m) : (liftRay e m).valid := by
  obtain ⟨p,r,root,s,dilation,excess⟩ := of_decide_eq_true valid
  have cmp : (e.previous:ℚ) ≤ m := by exact_mod_cast hm
  have oneSq : (1:ℚ) < e.scale^2 := by
    by_contra! h
    linarith only [dilation,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℚ) e.previous)]
  have one : (1:ℚ) ≤ e.scale := by
    by_contra! h
    exact (not_le_of_gt oneSq) ((pow_le_pow_left₀ s h.le 2).trans_eq (one_pow 2))
  apply decide_eq_true
  refine ⟨p.trans_le hm,r,root.trans cmp,s,?_,?_⟩
  · have := mul_nonneg (sub_nonneg.mpr cmp) (sub_nonneg.mpr oneSq.le)
    change (m:ℚ)+1 ≤ e.scale^2*m
    nlinarith only [this,dilation]
  · change 0 ≤ ((m:ℚ)+1)*(e.scale-1)-1/2
    exact excess.trans (sub_le_sub_right (mul_le_mul_of_nonneg_right (add_le_add cmp le_rfl) (sub_nonneg.mpr one)) _)

private theorem excess_formula {x : ℝ} (hx : 1 < x) :
    supportScaleExcess x = (supportScale x)^2/(supportScale x+1)-1/2 := by
  have sq := (eq_div_iff (sub_pos.mpr hx).ne').mp (supportScale_sq hx)
  have pos := supportScale_pos hx
  unfold supportScaleExcess
  congr 1
  apply (eq_div_iff (by positivity : 0 < supportScale x+1).ne').mpr
  nlinarith only [sq]

theorem excess_at_floor {e : Envelope} (valid : e.valid) {m : ℕ} (hm : e.previous ≤ m) :
    supportScaleExcess ((m:ℝ)+1) ≤ (e.excess:ℝ) := by
  have p := (Envelope.parameters valid).1
  have cmp : (e.previous:ℝ) ≤ m := by exact_mod_cast hm
  have m0 := p.trans_le cmp
  have q : ((m:ℝ)+1)/m ≤ ((e.previous:ℝ)+1)/e.previous :=
    (div_le_div_iff₀ m0 p).mpr (by nlinarith only [cmp])
  have order : supportScale ((m:ℝ)+1) ≤ supportScale ((e.previous:ℝ)+1) := by
    simpa only [supportScale,add_sub_cancel_right] using Real.sqrt_le_sqrt q
  let u := supportScale ((m:ℝ)+1)
  let v := supportScale ((e.previous:ℝ)+1)
  have u₀ : 0 < u := supportScale_pos (by linarith)
  have v₀ : 0 < v := supportScale_pos (by linarith)
  have mono : u^2/(u+1) ≤ v^2/(v+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show u ≤ v from order)) (by positivity : 0 ≤ u*v+u+v)]
  apply _root_.le_trans _ (Envelope.excess_bound valid)
  rw [excess_formula (show 1 < (m:ℝ)+1 by linarith),excess_formula (show 1 < (e.previous:ℝ)+1 by linarith)]
  exact sub_le_sub_right mono _

theorem gaussian_ray_at_floor {e : Envelope} (valid : e.valid) {m : ℕ} (hm : e.previous ≤ m)
    (sg : Bool) {x : ℝ} (hx : 1 ≤ x) (H : ℝ) :
    predecessorGaussianTerm (m+1) H ((direction sg:ℝ)*x) ≤ e.gaussianCap sg x := by
  have v := ray_valid valid hm
  have gaussian := Envelope.gaussian_bound v sg hx H
  have p := (Envelope.parameters valid).1
  have r := (Envelope.parameters valid).2.1
  have ord : (e.previous:ℝ) ≤ m := by exact_mod_cast hm
  have err1 : ((liftRay e m).fifthError:ℝ) ≤ (e.fifthError:ℝ) := by
    unfold Envelope.fifthError; push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left ord (by norm_num))
  have err2 : ((liftRay e m).varianceError:ℝ) ≤ (e.varianceError:ℝ) := by
    unfold Envelope.varianceError; push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ord (by norm_num)) r.le)
  have x0 : 0 ≤ x := by linarith
  have w : 0 ≤ 3*x^2-2 := by nlinarith only [hx,sq_nonneg (x-1)]
  apply gaussian.trans
  unfold Envelope.gaussianCap
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ((Rat.cast_nonneg (K:=ℝ)).mpr (of_decide_eq_true valid).2.2.2.1) 3)
  unfold Envelope.inner
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right err1 (by positivity)))
    (mul_le_mul_of_nonneg_right err2 w)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.gaussian_ray_at_floor
