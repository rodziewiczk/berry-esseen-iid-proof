module

public import Sharp.RationalRange
public import Sharp.RationalRoot
public import Mathlib.Tactic.Linarith

/-! Each sign of the raw threshold gives a concave quadratic in its
magnitude. Enclose its nonnegative set and maximize on the resulting
closed interval, as in `budget.nonnegative_part`. An upper limit on the
threshold is available only after the first conservation estimate. -/

@[expose] public section
namespace Sharp

structure ThresholdQuadratic where
  intercept : ℚ
  slope : ℚ
  curvature : ℚ

namespace ThresholdQuadratic

def value (q : ThresholdQuadratic) (x : ℝ) : ℝ :=
  q.intercept + x * (q.slope - q.curvature * x)

def discriminant (q : ThresholdQuadratic) : ℚ :=
  q.slope^2 + 4*q.curvature*q.intercept

structure Enclosure where
  range : RationalRange
  peak : ℚ

def candidate (q : ThresholdQuadratic) (lo : ℚ) (hi : Option ℚ) : Enclosure :=
  let radical := RationalRoot.upper q.discriminant
  let left := max lo ((q.slope-radical)/(2*q.curvature))
  let rightRoot := (q.slope+radical)/(2*q.curvature)
  let right := hi.elim rightRoot (min rightRoot)
  let vertex := min right (max left (q.slope/(2*q.curvature)))
  ⟨⟨left,right⟩, q.intercept+vertex*(q.slope-q.curvature*vertex)⟩

def nonnegativePart (q : ThresholdQuadratic) (lo : ℚ) (hi : Option ℚ) : Option Enclosure :=
  if q.discriminant < 0 then none else
    let b := candidate q lo hi
    if b.range.lo ≤ b.range.hi ∧ 0 ≤ b.peak then some b else none

/-- The point of a closed interval nearest the vertex maximizes the quadratic. -/
theorem peak_le {s c l r x : ℝ} (hc : 0 < c) (hx : x ∈ Set.Icc l r) :
    let v := min r (max l (s/(2*c)))
    x*(s-c*x) ≤ v*(s-c*v) := by
  dsimp only
  have hr := hx.1.trans hx.2
  by_cases left : s/(2*c) ≤ l
  · rw [max_eq_left left,min_eq_right hr]
    have deriv := (div_le_iff₀ (by positivity : 0 < 2*c)).mp left
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (show 0 ≤ c*(l+x)-s by
      nlinarith only [deriv,mul_nonneg hc.le (sub_nonneg.mpr hx.1)])]
  rw [max_eq_right (le_of_not_ge left)]
  by_cases right : r ≤ s/(2*c)
  · rw [min_eq_left right]
    have deriv := (le_div_iff₀ (by positivity : 0 < 2*c)).mp right
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ s-c*(r+x) by
      nlinarith only [deriv,mul_nonneg hc.le (sub_nonneg.mpr hx.2)])]
  rw [min_eq_right (le_of_not_ge right)]
  have vert : s/(2*c)*(2*c) = s := div_mul_cancel₀ _ (by positivity)
  nlinarith only [mul_nonneg hc.le (sq_nonneg (x-s/(2*c))),
    congrArg (fun z : ℝ => z*x) vert, congrArg (fun z : ℝ => z*(s/(2*c))) vert]

/-- A real admissible threshold prevents every empty return. Both its
location and its available budget survive the rational root rounding. -/
theorem sound (q : ThresholdQuadratic) (lo : ℚ) (hi : Option ℚ) {x : ℝ}
    (hc : 0 < q.curvature) (low : (lo:ℝ) ≤ x)
    (high : ∀ h ∈ hi, x ≤ (h:ℝ)) (positive : 0 ≤ q.value x) :
    ∃ b, q.nonnegativePart lo hi = some b ∧ b.range.Contains x ∧ q.value x ≤ (b.peak:ℝ) := by
  have cpos := (Rat.cast_lt (K := ℝ)).mpr hc
  have c : (0:ℝ) < q.curvature := by simpa using cpos
  have square : (2*(q.curvature:ℝ)*x-q.slope)^2 ≤ (q.discriminant:ℝ) := by
    unfold discriminant
    push_cast
    unfold value at positive
    nlinarith only [mul_nonneg c.le positive]
  have dis : 0 ≤ q.discriminant := by
    exact_mod_cast (sq_nonneg _).trans square
  have root := RationalRoot.brackets dis
  set rad := RationalRoot.upper q.discriminant
  have rp : (0:ℝ) < rad := by exact_mod_cast root.2.2.1
  have approx : (q.discriminant:ℝ) < (rad:ℝ)^2 := by exact_mod_cast root.2.2.2
  have inside := abs_lt_of_sq_lt_sq (square.trans_lt approx) rp.le
  obtain ⟨neg,pos⟩ := abs_lt.mp inside
  let b := candidate q lo hi
  have region : b.range.Contains x := by
    dsimp [b,candidate,RationalRange.Contains]
    push_cast
    refine ⟨max_le low ((div_le_iff₀ (by positivity)).mpr (by linarith)), ?_⟩
    have upper : x ≤ ((q.slope:ℝ)+rad)/(2*q.curvature) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    cases hi with
    | none => simpa using upper
    | some h => simpa using le_min upper (high h (by simp))
  have peak : q.value x ≤ (b.peak:ℝ) := by
    have maximal := peak_le (s := (q.slope:ℝ)) c region
    change (q.intercept:ℝ) + _ ≤ _
    dsimp [b,candidate] at maximal ⊢
    push_cast at maximal ⊢
    linarith only [maximal]
  have order : b.range.lo ≤ b.range.hi := (Rat.cast_le (K := ℝ)).mp (region.1.trans region.2)
  have paid : 0 ≤ b.peak := by exact_mod_cast positive.trans peak
  refine ⟨b,?_,region,peak⟩
  unfold nonnegativePart
  rw [ite_eq_right (not_lt.mpr dis)]
  exact ite_eq_left ⟨order,paid⟩

end ThresholdQuadratic
end Sharp
