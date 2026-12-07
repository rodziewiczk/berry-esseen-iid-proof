module

public import UniformTail.FrequencySegment

/-! Error made when the entropy's intermediate variance is replaced by the
physical variance. The sample size stays symbolic throughout the cell. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.UniformTail

/-- On a probability interval with |1-2x|≤L, the Bernoulli variance
changes by at most L times the displacement of the probability. -/
private theorem variance_lipschitz {p x L : ℝ} (left : |1-2*p| ≤ L) (right : |1-2*x| ≤ L) :
    |x*(1-x)-p*(1-p)| ≤ |x-p| * L := by
  rw [show x*(1-x)-p*(1-p) = (x-p)*(1-x-p) by ring, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le] at left right ⊢
  constructor <;> linarith only [left.1,left.2,right.1,right.2]

theorem entropy_variance_error {N n k : ℕ} (hN : 0 < N) (hn : N ≤ n)
    (hk : 0 < k) (hkn : k < n) {p w D L V w₀ U : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (wv : 0 < w₀) (lowW : w₀ ≤ w) (vpos : 0 < V)
    (variance : ∀ x ∈ uIcc p ((k:ℝ)/n), V ≤ x*(1-x))
    (lip : ∀ x ∈ uIcc p ((k:ℝ)/n), |1-2*x| ≤ L)
    (radius : |(k:ℝ)-(n:ℝ)*p| ≤ D)
    (extra : 0 ≤ w-p*(1-p)) (noise : (n:ℝ)*(w-p*(1-p)) ≤ U) :
    let r := (k:ℝ)/n
    |(n:ℝ)^2*entropy r p - ((k:ℝ)-(n:ℝ)*p)^2/(2*w)| ≤
      D^2*(U+L*D)/(2*N*w₀*V) := by
  let r := (k:ℝ)/n
  let d := (k:ℝ)-(n:ℝ)*p
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have Dpos := (abs_nonneg _).trans radius
  have Lpos := (abs_nonneg _).trans (lip _ left_mem_uIcc)
  have Upos := (mul_nonneg npos.le extra).trans noise
  obtain ⟨x,seg,e⟩ := entropy_at_frequency hk hkn hp
  let v := x*(1-x)
  have vmin : V ≤ v := variance x seg
  have xpos : 0 < v := vpos.trans_le vmin
  have wpos := wv.trans_le lowW
  have dist : |x-p| ≤ |r-p| := by
    rcases (le_total p r) with h | h
    · rw [uIcc_of_le h] at seg
      rw [abs_of_nonneg (sub_nonneg.mpr seg.1),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [seg.2]
    · rw [uIcc_of_ge h] at seg
      rw [abs_of_nonpos (sub_nonpos.mpr seg.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [seg.1]
  have span : |r-p| ≤ D/n := by
    rw [show r-p=d/n by dsimp [r,d]; field_simp, abs_div, abs_of_pos npos]
    exact div_le_div_of_nonneg_right radius npos.le
  have shift : |v-p*(1-p)| ≤ D/(n:ℝ)*L :=
    (variance_lipschitz (lip _ left_mem_uIcc) (lip _ seg)).trans
      (mul_le_mul_of_nonneg_right (dist.trans span) Lpos)
  have delta : |w-v| ≤ (U+L*D)/n := calc
    _ ≤ |w-p*(1-p)| + |p*(1-p)-v| := abs_sub_le _ _ _
    _ ≤ U/n+(D/n)*L := by
      rw [abs_of_nonneg extra, abs_sub_comm (p*(1-p)) v]
      exact add_le_add ((le_div_iff₀ npos).mpr (by linarith only [noise])) shift
    _ = _ := by ring
  have square : d^2 ≤ D^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) Dpos).mpr radius
  have eq : d^2/(2*v)-d^2/(2*w) = d^2*(w-v)/(2*w*v) := by field_simp
  change |(n:ℝ)^2 * entropy r p - d^2/(2*w)| ≤ _
  rw [e,eq,abs_div,abs_of_pos (show 0<2*w*v by positivity),abs_mul,abs_of_nonneg (sq_nonneg d)]
  calc
    _ ≤ D^2*((U+L*D)/n)/(2*w*v) :=
      div_le_div_of_nonneg_right (mul_le_mul square delta (abs_nonneg _) (sq_nonneg _)) (by positivity)
    _ = D^2*(U+L*D)/(2*((n:ℝ)*w)*v) := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have t := mul_le_mul (by exact_mod_cast hn : (N:ℝ) ≤ n) lowW wv.le npos.le
      linarith only [mul_le_mul t vmin vpos.le (mul_pos npos wpos).le]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.entropy_variance_error
