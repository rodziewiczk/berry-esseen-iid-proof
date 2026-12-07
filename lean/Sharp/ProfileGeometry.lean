module

public import Sharp.IidProfile

/-! Data needed to apply one of the exported profiles. A profile certificate
checks the four plateaus and both rays. A separate binomial row checks all
incoming masses at the upper endpoint of a probability strip. -/

@[expose] public section
namespace Sharp

structure Profile where
  ratio : ℚ
  poly : Quartic ℚ
  contacts : List ℚ

def Profile.insertCut (x : ℚ) : List ℚ → List ℚ
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::Profile.insertCut x ys

def Profile.cuts (r : Profile) : ProfileCuts :=
  let mesh : List ℚ := [-(5/2), -(3/2), -(1/2), 1/2, 1, 3/2, 2, 5/2]
  let ordered := r.contacts.foldr insertCut mesh
  let interior (a b : ℚ) := ordered.filter (fun x => a < x && x < b)
  ⟨interior (-3) (-2), interior (-2) (-1), interior (-1) 0, interior 0 3⟩

def Profile.check (r : Profile) : Bool := staircaseCheck r.poly r.ratio r.cuts

structure VerifiedProfiles where
  rows : List Profile
  checked : ∀ r ∈ rows, r.check = true

structure IncomingRow where
  count : ℕ
  hi : ℚ
  ratio : ℚ

/-- At a rational endpoint all masses have the same denominator. Cancelling
it once avoids reducing intermediate fractions in every comparison. -/
def IncomingRow.massNumerator (n j : ℕ) (h : ℚ) : ℤ :=
  n.choose j * h.num^j * ((h.den:ℤ)-h.num)^(n-j)

theorem IncomingRow.massNumerator_real {n j : ℕ} (hj : j ≤ n) (h : ℚ) :
    (massNumerator n j h:ℝ) = binomialMass n j h * (h.den:ℝ)^n := by
  have hd : (h.den:ℝ) ≠ 0 := by exact_mod_cast h.den_nz
  have hq : 1-(h:ℝ) = ((h.den:ℝ)-h.num)/h.den := by
    rw [Rat.cast_def]; field_simp
  unfold massNumerator binomialMass
  push_cast
  rw [hq, Rat.cast_def, show (h.den:ℝ)^n = (h.den:ℝ)^j*(h.den:ℝ)^(n-j) by
    rw [← pow_add]; congr 1; omega,div_pow,div_pow]
  field_simp

def IncomingRow.check (r : IncomingRow) (n : ℕ) : Bool :=
  decide (0 < r.hi ∧ r.hi < 1 ∧ r.count < n) &&
    (List.range (n+1)).all (fun j =>
      decide (j ≤ r.count ∨ r.ratio.den*massNumerator n j r.hi ≤ r.ratio.num * massNumerator n r.count r.hi))

theorem IncomingRow.endpoint {r : IncomingRow} {n : ℕ} (h : r.check n = true) {j : ℕ}
    (hj : r.count < j) (hn : j ≤ n) :
    binomialMass n j r.hi ≤ r.ratio * binomialMass n r.count r.hi := by
  obtain ⟨bounds,hall⟩ := Bool.and_eq_true_iff.mp h
  have hk := (of_decide_eq_true bounds).2.2.le
  have hr := of_decide_eq_true (List.all_eq_true.mp hall j (List.mem_range.mpr (by omega))) |>.resolve_left hj.not_ge
  have hreal := (Int.cast_le (R := ℝ)).mpr hr
  push_cast at hreal
  rw [massNumerator_real hn, massNumerator_real hk] at hreal
  have D : (0:ℝ) < r.hi.den := by exact_mod_cast r.hi.den_pos
  have d : (0:ℝ) < r.ratio.den := by exact_mod_cast r.ratio.den_pos
  have raw : (r.ratio.den:ℝ)*binomialMass n j r.hi ≤ (r.ratio.num:ℝ)*binomialMass n r.count r.hi := by
    apply (mul_le_mul_iff_left₀ (pow_pos D n)).mp
    linarith only [hreal]
  apply (mul_le_mul_iff_right₀ d).mp
  rw [Rat.cast_def r.ratio]
  field_simp
  linarith only [raw]

end Sharp
