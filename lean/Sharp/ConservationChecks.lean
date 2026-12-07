module

public import Sharp.ThresholdQuadratic
public import Sharp.ConservationCore

/-! Certification of the first conservation pass. Each surviving
quadratic contributes an interval of raw thresholds and an upper
bound on the physical defect. An empty quadratic contributes neither. -/

@[expose] public section
namespace Sharp.ConservationBudget

structure Bounds where
  defect : ℚ
  minus : ℚ
  plus : ℚ
  deriving DecidableEq

def Bounds.Contains (b : Bounds) (D H : ℝ) : Prop :=
  D ≤ (b.defect:ℝ) ∧ -(b.minus:ℝ) ≤ H ∧ H ≤ (b.plus:ℝ)

def Bounds.checkFirstAt (b : Bounds) (n : ℕ) (rhoLo : ℚ) (negative : Bool) (q : ThresholdQuadratic) : Bool :=
  decide (0 < q.curvature) && match q.nonnegativePart 0 none with
  | none => true
  | some box =>
    let left := if negative then -box.range.hi else box.range.lo
    let right := if negative then -box.range.lo else box.range.hi
    decide (-b.minus ≤ left ∧ right ≤ b.plus ∧ box.peak < (4095/10000)*rhoLo*n ∧
      box.peak ≤ (997/15000)*(n:ℚ)*b.defect)

theorem Bounds.first_at {n : ℕ} {b : Bounds} {q : ThresholdQuadratic} {C CE ρ phi D H remainder loss : ℝ}
    (bal : BalanceAt n C CE ρ phi D H remainder loss) {rhoLo : ℚ} (lo : 0 ≤ rhoLo) (rho : (rhoLo:ℝ) ≤ ρ)
    (dominates : remainder ≤ q.value |H|) (checked : b.checkFirstAt n rhoLo (decide (H<0)) q) :
    b.Contains D H := by
  obtain ⟨curvature,check⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨box,accepted,interval,maximal⟩ := q.sound 0 none (of_decide_eq_true curvature)
    (by simp) (by simp) (bal.remainder_nonneg.trans dominates)
  rw [accepted] at check
  have specs := of_decide_eq_true check
  have peak := dominates.trans maximal
  have score := bal.esseen.trans bal.score
  have moment := mul_le_mul score rho (by exact_mod_cast lo) ((by norm_num : (0:ℝ) ≤ 4095/10000).trans score)
  have tiny := (Rat.cast_lt (K:=ℝ)).mpr specs.2.2.1
  push_cast at tiny
  have small : remainder < (n:ℝ)*C*ρ := by
    linarith only [peak,tiny,mul_le_mul_of_nonneg_right moment bal.index_pos.le]
  have amount := (Rat.cast_le (K:=ℝ)).mpr specs.2.2.2
  push_cast at amount
  have bound : D ≤ (b.defect:ℝ) := by
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < (997/15000)*(n:ℝ) from mul_pos (by norm_num) bal.index_pos)).mp
    exact (bal.first small).trans (peak.trans amount)
  rcases lt_or_ge H 0 with neg|pos
  · simp only [decide_eq_true neg,ite_true] at specs
    rw [abs_of_neg neg] at interval
    have a : -(b.minus:ℝ) ≤ -(box.range.hi:ℝ) := by exact_mod_cast specs.1
    have z : -(box.range.lo:ℝ) ≤ b.plus := by exact_mod_cast specs.2.1
    exact ⟨bound,by linarith only [a,interval.2],by linarith only [z,interval.1]⟩
  · simp only [decide_eq_false (not_lt.mpr pos),Bool.false_eq_true,ite_false] at specs
    rw [abs_of_nonneg pos] at interval
    exact ⟨bound,(by exact_mod_cast specs.1 : -(b.minus:ℝ) ≤ box.range.lo).trans interval.1,
      interval.2.trans (by exact_mod_cast specs.2.1)⟩

def Bounds.factorAt (b : Bounds) (n : ℕ) : ℚ := max 0 (1-(max b.minus b.plus)^2/(2*(n:ℚ)))

def Bounds.correctionAt (b : Bounds) (n : ℕ) (r : ℚ) : ℚ :=
  let cost := 4095/10000*r-b.defect/15
  if 0 ≤ cost then b.factorAt n*cost else cost

theorem Bounds.abs_le {b : Bounds} {D H : ℝ} (h : b.Contains D H) :
    |H| ≤ ((max b.minus b.plus:ℚ):ℝ) := by
  rw [Rat.cast_max]; exact _root_.abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans h.2.1,h.2.2.trans (le_max_right ..)⟩

theorem Bounds.factorAt_cast (b : Bounds) (n : ℕ) : (b.factorAt n:ℝ) = densityFloorAt n ((max b.minus b.plus:ℚ):ℝ) := by
  dsimp only [factorAt,densityFloorAt]; push_cast; rfl

theorem Bounds.correctionAt_cast (b : Bounds) (n : ℕ) (r : ℚ) :
    (b.correctionAt n r:ℝ) = feedback (b.factorAt n:ℝ) r b.defect := by
  unfold correctionAt feedback
  dsimp only
  by_cases h : 0 ≤ 4095/10000*r-b.defect/15
  · rw [ite_eq_left h,ite_eq_left (by simpa using (Rat.cast_nonneg (K:=ℝ)).mpr h),Rat.cast_mul]
    push_cast; rfl
  · have neg := (Rat.cast_lt (K:=ℝ)).mpr (lt_of_not_ge h)
    rw [ite_eq_right h,ite_eq_right (by push_cast at neg; exact not_le.mpr neg)]
    push_cast; rfl

def Bounds.magnitudeRange (b : Bounds) (negative : Bool) : RationalRange :=
  if negative then ⟨max 0 (-b.plus),b.minus⟩ else ⟨max 0 (-b.minus),b.plus⟩

def Bounds.checkNextAt (b : Bounds) (n : ℕ) (previous : Bounds) (negative : Bool) (q : ThresholdQuadratic) : Bool :=
  let span := previous.magnitudeRange negative
  decide (0 < q.curvature) && match q.nonnegativePart span.lo (some span.hi) with
  | none => true
  | some box =>
    let left := if negative then -box.range.hi else box.range.lo
    let right := if negative then -box.range.lo else box.range.hi
    decide (-b.minus ≤ left ∧ right ≤ b.plus ∧
      (previous.defect ≤ b.defect ∨ box.peak ≤ (997/15000)*(n:ℚ)*b.defect))

theorem Bounds.next_at {n : ℕ} (hn : 0 < n) {b previous : Bounds} {q : ThresholdQuadratic} {D H : ℝ}
    (old : previous.Contains D H) (hD : 0 ≤ D) (charge : (997/15000)*(n:ℝ)*D ≤ q.value |H|)
    (checked : b.checkNextAt n previous (decide (H<0)) q) : b.Contains D H := by
  let neg := decide (H<0)
  let span := previous.magnitudeRange neg
  have inside : span.Contains |H| := by
    rcases lt_or_ge H 0 with hn|hp
    · simp [span,neg,magnitudeRange,hn,RationalRange.Contains,abs_of_neg hn]
      exact ⟨⟨by linarith,by linarith only [old.2.2]⟩,by linarith only [old.2.1]⟩
    · simp [span,neg,magnitudeRange,not_lt.mpr hp,RationalRange.Contains,abs_of_nonneg hp]
      exact ⟨⟨hp,old.2.1⟩,old.2.2⟩
  obtain ⟨curv,test⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨box,accepted,interval,maximal⟩ := q.sound span.lo (some span.hi) (of_decide_eq_true curv)
    inside.1 (by simpa using inside.2) ((by positivity : 0 ≤ (997/15000:ℝ)*(n:ℝ)*D).trans charge)
  rw [accepted] at test
  have specs := of_decide_eq_true test
  have defect : D ≤ (b.defect:ℝ) := by
    rcases specs.2.2 with prev|peak
    · exact old.1.trans (by exact_mod_cast prev)
    · have h := (Rat.cast_le (K:=ℝ)).mpr peak
      push_cast at h
      exact (mul_le_mul_iff_right₀ (show (0:ℝ) < (997/15000)*(n:ℝ) by positivity)).mp
        (charge.trans (maximal.trans h))
  rcases lt_or_ge H 0 with hn|hp
  · simp only [decide_eq_true hn,ite_true] at specs
    rw [abs_of_neg hn] at interval
    have a : -(b.minus:ℝ) ≤ -(box.range.hi:ℝ) := by exact_mod_cast specs.1
    have z : -(box.range.lo:ℝ) ≤ b.plus := by exact_mod_cast specs.2.1
    exact ⟨defect,by linarith only [a,interval.2],by linarith only [z,interval.1]⟩
  · simp only [decide_eq_false (not_lt.mpr hp),Bool.false_eq_true,ite_false] at specs
    rw [abs_of_nonneg hp] at interval
    exact ⟨defect,(by exact_mod_cast specs.1 : -(b.minus:ℝ) ≤ box.range.lo).trans interval.1,
      interval.2.trans (by exact_mod_cast specs.2.1)⟩

end Sharp.ConservationBudget
