module

public import UniformTail.PrincipalFloor
public import UniformTail.ArcFloor
public import UniformTail.FourierFloor

/-! A separated-pair event controls the whole high-frequency integral.
Each optional arc split is used only when its constituent uniform decay
bounds have been checked. The Gaussian term is included once. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set BerryEsseen Sharp.HighFrequency Sharp.LowFrequency
namespace Sharp.UniformTail

def splitCheck (N : ℕ) (α d M stop : ℚ) : Bool :=
  match firstArcAt N (up M 16) stop with
  | none => true
  | some _ => arcChecks N (up M 16) stop && principalCheck N α d stop

def wholeCheck (N : ℕ) (α d M : ℚ) : Bool :=
  decide (decayFloorCheck N (cutoff^2/2) ∧ decayFloorCheck N (α/2) ∧
    principalCheck N α d cutoff ∧ ([3/2,2,5/2] : List ℚ).all (splitCheck N α d M))

theorem whole_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {E : Set (ℝ × ℝ)} {α S d M : ℚ}
    (ev : PairBounds P E α S d) (four : fourthMoment P ≤ (M:ℝ)) (safe : wholeCheck N α d M) :
    Real.sqrt (n:ℝ)*LowFrequency.highIntegralAt n P ≤ (wholePeriodsAt N α S d M:ℝ) := by
  obtain ⟨gauss,pSafe,bSafe,stopsSafe⟩ := of_decide_eq_true safe
  let b := LowFrequency.cutoff
  have b₀ : 0 < b := by norm_num [b,LowFrequency.cutoff]
  let stops : List ℚ := [3/2,2,5/2]
  let refineAt := refinePeriodPriceAt N α S d M
  have rounded : fourthMoment P ≤ (up M 16:ℝ) := four.trans (by exact_mod_cast le_up M (by decide : 0 < 16))
  have valid (s : List ℚ) (ok : ∀ t ∈ s, b ≤ t ∧ splitCheck N α d M t) (v : ℚ)
      (hv : scaledMarginalTailAt n P b ≤ (v:ℝ)) :
      scaledMarginalTailAt n P b ≤ ((s.foldl refineAt v:ℚ):ℝ) := by
    induction s generalizing v with
    | nil => exact hv
    | cons t ts ih =>
      apply ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
      obtain ⟨bt,st⟩ := ok t (by simp)
      unfold refineAt refinePeriodPriceAt
      split
      · exact hv
      · rename_i A ha
        simp only [splitCheck,ha,Bool.and_eq_true] at st
        have start := first_arc_at_floor hN hn law h4 rounded bt ha st.1
        have rest := from_cutoff_at_floor hN hn law ev (b₀.trans_le bt) pSafe st.2
        have upRest : scaledMarginalTailAt n P t ≤ (up (periodsFromAt N α S d t) (10^9):ℝ) :=
          rest.trans (by exact_mod_cast le_up _ (by decide : 0 < 10^9))
        push_cast
        exact le_min hv (start.trans (add_le_add_right upRest _))
  have options : ∀ t ∈ stops, b ≤ t := by norm_num [b,LowFrequency.cutoff,stops]
  have best := valid stops (fun t ht => ⟨options t ht,List.all_eq_true.mp stopsSafe t ht⟩)
    _ (from_cutoff_at_floor hN hn law ev b₀ pSafe bSafe)
  let price := stops.foldl refineAt (periodsFromAt N α S d b)
  have marginal : scaledMarginalTailAt n P b ≤ (up price (10^9):ℝ) :=
    best.trans (by exact_mod_cast le_up price (by decide : 0 < 10^9))
  have sum := mul_le_mul_of_nonneg_left (high_le_sum (hN.trans_le hn) P) (Real.sqrt_nonneg (n:ℝ))
  rw [mul_add] at sum
  apply sum.trans
  change _ ≤ ((up price (10^9)+gaussianAt N M:ℚ):ℝ)
  rw [Rat.cast_add]
  exact add_le_add marginal (gaussian_at_floor hN hn law h4 four gauss)

def initialCheck (N : ℕ) (M : ℚ) : Bool :=
  let d : ℚ := 3/4
  let h := 2-d^2
  let rounded := up M 40
  wholeCheck N (h^2/(2*rounded+2+h^2)) d rounded

theorem initial_high {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M : ℚ} (four : fourthMoment P ≤ (M:ℝ))
    (safe : initialCheck N M) :
    Real.sqrt n*highIntegralAt n P ≤ (unconditionalAt N (up M 40):ℝ) :=
  whole_at_floor hN hn law h4 (initial_pair law h4 four)
    (four.trans (by exact_mod_cast le_up M (by decide : 0 < 40))) safe

theorem refined_high {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M L R : ℚ}
    (four : fourthMoment P ≤ (M:ℝ)) (l : 0 < L) (r : 0 < R)
    (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(L:ℝ) ∨ (R:ℝ) ≤ x)
    {band : RationalRange} (mass : band.Contains ((P:Measure ℝ).real (Ioi 0)))
    (interior : 0 < band.bernoulliVariance.lo) (first : initialCheck N M)
    (second : wholeCheck N (2*band.bernoulliVariance.lo) (L+R) M) :
    let v := band.bernoulliVariance.lo
    Real.sqrt n*highIntegralAt n P ≤
      ((min (unconditionalAt N (up M 40)) (wholePeriodsAt N (2*v) (1/v) (L+R) M):ℚ):ℝ) := by
  intro v
  rw [Rat.cast_min]
  exact le_min (initial_high hN hn law h4 four first)
    (whole_at_floor hN hn law h4 (gap_pair law l r gap mass interior) four second)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.refined_high
