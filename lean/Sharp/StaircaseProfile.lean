module

public import Sharp.Quartic
public import Sharp.CountStaircase

/-! Check a polynomial above the incoming and outgoing count steps. All tests
are on closed intervals, with the larger value included at a jump. Outside
[-3,3] the ordinary coefficients on each ray suffice. -/

@[expose] public section
namespace Sharp
namespace Quartic

def addLinear (p : Quartic ℚ) (constant slope : ℚ) : Quartic ℚ :=
  {p with c₀ := p.c₀+constant, c₁ := p.c₁+slope}

theorem addLinear_eval (p : Quartic ℚ) (c m : ℚ) (x : ℝ) :
    (p.addLinear c m).real.eval x = p.real.eval x+c+m*x := by
  dsimp [addLinear,real,eval]; push_cast; ring

def pieceCheck (p : Quartic ℚ) (last : ℚ) : ℚ → List ℚ → Bool
  | first, [] => p.nonnegativeOn first last
  | first, mid::rest => p.nonnegativeOn first mid && pieceCheck p last mid rest

theorem pieceCheck_sound {p : Quartic ℚ} {a b : ℚ} {cuts : List ℚ} {x : ℝ}
    (h : pieceCheck p b a cuts = true) (hx : x ∈ Set.Icc (a:ℝ) b) : 0 ≤ p.real.eval x := by
  induction cuts generalizing a with
  | nil => exact nonnegativeOn_sound h hx
  | cons c cs ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases hc : x ≤ (c:ℝ)
    · exact nonnegativeOn_sound hl ⟨hx.1,hc⟩
    · exact ih hr ⟨le_of_not_ge hc,hx.2⟩

def rayCheck (p : Quartic ℚ) (a dir : ℚ) : Bool :=
  let q := p.affine a dir
  decide (0 ≤ q.c₀ ∧ 0 ≤ q.c₁ ∧ 0 ≤ q.c₂ ∧ 0 ≤ q.c₃ ∧ 0 ≤ q.c₄)

theorem rayCheck_sound {p : Quartic ℚ} {a d : ℚ} (h : rayCheck p a d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ p.real.eval (a+d*t) := by
  let q := p.affine a d
  have eq : p.real.eval (a+d*t) = q.real.eval t := by
    dsimp [q,affine,real,eval]; push_cast; ring
  have ⟨h₀,h₁,h₂,h₃,h₄⟩ :
      0 ≤ q.c₀ ∧ 0 ≤ q.c₁ ∧ 0 ≤ q.c₂ ∧ 0 ≤ q.c₃ ∧ 0 ≤ q.c₄ := of_decide_eq_true h
  rw [eq]
  change 0 ≤ (q.c₀:ℝ)+t*((q.c₁:ℝ)+t*((q.c₂:ℝ)+t*((q.c₃:ℝ)+t*(q.c₄:ℝ))))
  have : 0 ≤ (q.c₀:ℝ) := by exact_mod_cast h₀
  have : 0 ≤ (q.c₁:ℝ) := by exact_mod_cast h₁
  have : 0 ≤ (q.c₂:ℝ) := by exact_mod_cast h₂
  have : 0 ≤ (q.c₃:ℝ) := by exact_mod_cast h₃
  have : 0 ≤ (q.c₄:ℝ) := by exact_mod_cast h₄
  positivity

end Quartic

/-- Local subdivision points of the four polynomial inequalities. The
checker itself fixes all four intervals, both rays and the step heights. -/
structure ProfileCuts where
  left : List ℚ
  one : List ℚ
  zero : List ℚ
  right : List ℚ

def staircaseCheck (p : Quartic ℚ) (R : ℚ) (cuts : ProfileCuts) : Bool :=
  let left := p.addLinear 0 R
  let right := p.addLinear 1 0
  decide (0 ≤ R) &&
    (left.rayCheck (-3) (-1) && left.pieceCheck (-2) (-3) cuts.left) &&
    (p.addLinear (-R) 0).pieceCheck (-1) (-2) cuts.one &&
    p.pieceCheck 0 (-1) cuts.zero &&
    (right.pieceCheck 3 0 cuts.right && right.rayCheck 3 1)

theorem staircaseCheck_sound {p : Quartic ℚ} {R : ℚ} {cuts : ProfileCuts}
    (h : staircaseCheck p R cuts = true) (x : ℝ) :
    -(if 0 < x then (1:ℝ) else 0) + R*max 0 (Int.floor (-x):ℝ) ≤ p.real.eval x := by
  simp only [staircaseCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, hleft, hseg⟩, hone⟩, hzero⟩, hright, htail⟩ := h
  have hR : 0 ≤ (R:ℝ) := by exact_mod_cast hr
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, max_eq_left ((Int.floor_le (-x)).trans (by linarith)), mul_zero, add_zero]
    have hp : 0 ≤ (p.addLinear 1 0).real.eval x := by
      by_cases h3 : x ≤ 3
      · exact Quartic.pieceCheck_sound hright ⟨by norm_num; linarith, by simpa using h3⟩
      · have ht := Quartic.rayCheck_sound htail (t := x-3) (by linarith)
        simpa using ht
    rw [Quartic.addLinear_eval] at hp; norm_num at hp; linarith
  rw [ite_eq_right hx, neg_zero, zero_add]
  have hn : 0 ≤ -x := by linarith
  have hf : 0 ≤ (Int.floor (-x):ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hn
  rw [max_eq_right hf]
  by_cases h₂ : x ≤ -2
  · have hp : 0 ≤ (p.addLinear 0 R).real.eval x := by
      by_cases h3 : -3 ≤ x
      · exact Quartic.pieceCheck_sound hseg ⟨by simpa using h3, by simpa using h₂⟩
      · have ht := Quartic.rayCheck_sound hleft (t := -3-x) (by linarith)
        norm_num at ht
        convert ht using 2
    rw [Quartic.addLinear_eval] at hp; push_cast at hp
    linarith only [hp, mul_le_mul_of_nonneg_left (Int.floor_le (-x)) hR]
  by_cases h₁ : x ≤ -1
  · have hp := Quartic.pieceCheck_sound hone (x := x)
      ⟨by norm_num; linarith, by simpa using h₁⟩
    have hf' : Int.floor (-x) ≤ 1 := by
      have : Int.floor (-x) < 2 := Int.floor_lt.mpr (by push_cast; linarith)
      omega
    have hfR : (Int.floor (-x):ℝ) ≤ 1 := by exact_mod_cast hf'
    rw [Quartic.addLinear_eval] at hp
    push_cast at hp
    linarith only [hp,mul_le_mul_of_nonneg_left hfR hR]
  have hfloor := Int.floor_eq_zero_iff.mpr (show -x ∈ Set.Ico (0:ℝ) 1 from ⟨hn,by linarith⟩)
  rw [hfloor,Int.cast_zero,mul_zero]
  exact Quartic.pieceCheck_sound hzero ⟨by norm_num; linarith, by norm_num; linarith⟩

end Sharp
