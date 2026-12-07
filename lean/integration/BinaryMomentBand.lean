module

public import integration.ClusterMomentPrice

/-! Certify the interval supplied for a standardized Bernoulli moment.
Its extrema require only the two probability endpoints and, for the
unsigned moments, the largest Bernoulli variance in the strip. Comparing
rational squares preserves equality at the symmetric Bernoulli law. -/

@[expose] public section
open BerryEsseen Set
namespace Sharp.ClusterSide

inductive MomentKind where
  | beta | rho | gamma | fourth
  deriving DecidableEq

def MomentKind.degree : MomentKind → Degree
  | .beta => .two | .rho => .three | .gamma => .three | .fourth => .four

noncomputable def skew (p : ℝ) := (1-2*p)/Real.sqrt (p*(1-p))

noncomputable def MomentKind.reference (k : MomentKind) (p : ℝ) := match k with
  | .beta => 1-2*p | .rho => rhoB p | .gamma => skew p | .fourth => m4Binary (p*(1-p))

private theorem skew_left {x y : ℝ} (pos : 0 < x) (le : x ≤ y) (half : y ≤ 1/2) : skew y ≤ skew x := by
  unfold skew
  have vx : 0 < x*(1-x) := mul_pos pos (by linarith only [le,half])
  apply div_le_div₀ (by linarith only [le,half]) (by linarith only [le]) (Real.sqrt_pos.mpr vx)
  exact Real.sqrt_le_sqrt (mul_one_sub_mono_of_le_half le half)

private theorem skew_compl (p : ℝ) : skew (1-p) = -skew p := by
  unfold skew; rw [sub_sub_cancel,mul_comm (1-p) p]; ring

theorem skew_antitone {x y : ℝ} (pos : 0 < x) (le : x ≤ y) (top : y < 1) : skew y ≤ skew x := by
  by_cases left : y ≤ 1/2
  · exact skew_left pos le left
  by_cases right : 1/2 ≤ x
  · have h := skew_left (sub_pos.mpr top) (sub_le_sub_left le 1)
      (by linarith only [right] : 1-x ≤ 1/2)
    rw [skew_compl,skew_compl] at h; linarith only [h]
  · unfold skew
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith only [left]) (Real.sqrt_nonneg _)).trans
      (div_nonneg (by linarith only [right]) (Real.sqrt_nonneg _))

/-- Decide a/sqrt(v) ≤ b using rational comparisons. The caller proves v>0. -/
def ratioLE (a b v : ℚ) : Bool := if a ≤ 0 then decide (0 ≤ b ∨ b^2*v ≤ a^2)
  else decide (0 ≤ b ∧ a^2 ≤ b^2*v)

theorem ratioLE_sound {a b v : ℚ} (hv : 0 < v) (test : ratioLE a b v) :
    (a:ℝ)/Real.sqrt (v:ℝ) ≤ (b:ℝ) := by
  have r := Real.sqrt_pos.mpr (by exact_mod_cast hv : (0:ℝ) < v)
  have sq := Real.sq_sqrt (by exact_mod_cast hv.le : (0:ℝ) ≤ v)
  apply (div_le_iff₀ r).mpr
  have prod : ((b:ℝ)*Real.sqrt (v:ℝ))^2 = (b:ℝ)^2*v := by rw [mul_pow,sq]
  unfold ratioLE at test
  split at test
  · rename_i negative
    have a0 : (a:ℝ) ≤ 0 := by exact_mod_cast negative
    obtain h | h := of_decide_eq_true test
    · exact a0.trans (mul_nonneg (by exact_mod_cast h) r.le)
    · by_cases s : (0:ℝ) ≤ b
      · exact a0.trans (mul_nonneg s r.le)
      have order : (b:ℝ)^2*v ≤ (a:ℝ)^2 := by exact_mod_cast h
      have p0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge s) r.le
      have := (sq_le_sq₀ (neg_nonneg.mpr p0) (neg_nonneg.mpr a0)).mp
        (by simpa only [neg_sq,prod] using order : (-((b:ℝ)*Real.sqrt v))^2 ≤ (-(a:ℝ))^2)
      linarith only [this]
  · obtain ⟨hb,h⟩ := of_decide_eq_true test
    have h' : (a:ℝ)^2 ≤ (b:ℝ)^2*v := by exact_mod_cast h
    exact (sq_le_sq₀ (by exact_mod_cast (le_of_not_ge ‹¬a ≤ 0›) : (0:ℝ) ≤ a)
      (mul_nonneg (by exact_mod_cast hb) r.le)).mp (h'.trans_eq prod.symm)

def MomentKind.valid (k : MomentKind) (p b : RationalRange) : Bool :=
  let v := p.bernoulliVariance
  match k with
  | .beta => decide (b.lo ≤ 1-2*p.hi ∧ 1-2*p.lo ≤ b.hi)
  | .gamma => ratioLE (-(1-2*p.hi)) (-b.lo) (p.hi*(1-p.hi)) &&
              ratioLE (1-2*p.lo) b.hi (p.lo*(1-p.lo))
  | .rho => ratioLE (-(1-2*v.hi)) (-b.lo) v.hi && ratioLE (1-2*v.lo) b.hi v.lo
  | .fourth => decide (b.lo ≤ 1/v.hi-3 ∧ 1/v.lo-3 ≤ b.hi)

private theorem ratio_lower {a b v : ℚ} (hv : 0 < v) (test : ratioLE (-a) (-b) v) :
    (b:ℝ) ≤ (a:ℝ)/Real.sqrt v := by
  have h := ratioLE_sound hv test
  rw [Rat.cast_neg,Rat.cast_neg,neg_div] at h; exact neg_le_neg_iff.mp h

theorem MomentKind.reference_sound (k : MomentKind) {p b : RationalRange} {x : ℝ}
    (l : 0 < p.lo) (r : p.hi < 1) (mass : p.Contains x) (ok : k.valid p b) :
    b.Contains (k.reference x) := by
  have order : p.lo ≤ p.hi := by exact_mod_cast mass.1.trans mass.2
  have v1 := mul_pos l (sub_pos.mpr (order.trans_lt r))
  have v2 := mul_pos (l.trans_le order) (sub_pos.mpr r)
  have v0 : 0 < p.bernoulliVariance.lo := lt_min v1 v2
  let w := x*(1-x)
  have lv : (0:ℝ) < p.lo := by exact_mod_cast l
  have rv : (p.hi:ℝ) < 1 := by exact_mod_cast r
  have wp : 0 < w := mul_pos (lv.trans_le mass.1) (sub_pos.mpr (mass.2.trans_lt rv))
  have v := RationalRange.bernoulli_sound mass
  have top : 0 < p.bernoulliVariance.hi := by exact_mod_cast wp.trans_le v.2
  cases k with
  | beta =>
    obtain ⟨a,c⟩ := of_decide_eq_true ok
    have lb : (b.lo:ℝ) ≤ 1-2*p.hi := by exact_mod_cast a
    have ub : 1-2*(p.lo:ℝ) ≤ b.hi := by exact_mod_cast c
    exact ⟨by change _ ≤ 1-2*x; linarith only [lb,mass.2],by change 1-2*x ≤ _; linarith only [ub,mass.1]⟩
  | gamma =>
    obtain ⟨lb,ub⟩ := Bool.and_eq_true_iff.mp ok
    have low := ratio_lower v2 lb
    have high := ratioLE_sound v1 ub
    push_cast at low high
    exact ⟨low.trans (skew_antitone (lv.trans_le mass.1) mass.2 rv),
      (skew_antitone lv mass.1 (mass.2.trans_lt rv)).trans high⟩
  | fourth =>
    obtain ⟨a,c⟩ := of_decide_eq_true ok
    have lower : (b.lo:ℝ) ≤ 1/(p.bernoulliVariance.hi:ℝ)-3 := by exact_mod_cast a
    have upper : 1/(p.bernoulliVariance.lo:ℝ)-3 ≤ b.hi := by exact_mod_cast c
    exact ⟨lower.trans (sub_le_sub_right (one_div_le_one_div_of_le wp v.2) 3),
      (sub_le_sub_right (one_div_le_one_div_of_le (by exact_mod_cast v0) v.1) 3).trans upper⟩
  | rho =>
    obtain ⟨lb,ub⟩ := Bool.and_eq_true_iff.mp ok
    have low := ratio_lower top lb
    have high := ratioLE_sound v0 ub
    push_cast at low high
    have n0 : 0 ≤ 1-2*w := by dsimp [w]; linarith only [one_sub_two_mul_self_sub_pos x]
    have n1 : 0 ≤ 1-2*(p.bernoulliVariance.lo:ℝ) := by linarith only [v.1,n0]
    have formula : rhoB x = (1-2*w)/Real.sqrt w := by unfold rhoB w; ring
    change (b.lo:ℝ) ≤ rhoB x ∧ rhoB x ≤ (b.hi:ℝ)
    rw [formula]
    exact ⟨low.trans (div_le_div₀ n0 (by linarith only [v.2]) (Real.sqrt_pos.mpr wp) (Real.sqrt_le_sqrt v.2)),
      (div_le_div₀ n1 (by linarith only [v.1]) (Real.sqrt_pos.mpr (by exact_mod_cast v0))
        (Real.sqrt_le_sqrt v.1)).trans high⟩

end Sharp.ClusterSide
