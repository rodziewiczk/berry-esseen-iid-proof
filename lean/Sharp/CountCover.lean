module

public import Sharp.RationalRange
public import Sharp.SignMoments
public import Sharp.BernoulliVariance
public import Sharp.Phase

/-! A geometric cover for the physical count coordinate z = n p + H/gap.
Each phase leaf is a rectangle in (p,z). On a probability slab, an
overlapping chain of closed vertical intervals covers all possible z. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp

structure CountRectangle where
  row : ℕ
  count : ℕ
  probability : RationalRange
  phase : RationalRange
  witness : {s : Phase // s.check = true}

/-- Attach a phase from the original kernel-checked strip to a rectangle
without repeating any polynomial arithmetic. -/
def VerifiedPhaseBatch.certified (b : VerifiedPhaseBatch) (i : ℕ) (hi : i < b.rows.length) :
    {s : Phase // s.check = true} :=
  ⟨b.rows[i].2,b.checked _ (List.getElem_mem hi)⟩

def CountRectangle.coordinate (r : CountRectangle) : RationalRange :=
  ⟨r.count+r.phase.lo,r.count+r.phase.hi⟩

structure ProbabilitySlab where
  probability : RationalRange
  rectangles : List CountRectangle

structure CountDomain where
  probability : RationalRange
  threshold : RationalRange
  noise : ℚ
  separation : ℚ
  outwardLeft : ℚ
  outwardRight : ℚ
  lowerNoise : ℚ
  upperNoise : ℚ
  momentFloor : ℚ
  root : RationalRange
  displacement : RationalRange

namespace CountDomain

def check (d : CountDomain) (n : ℕ) : Bool :=
  decide (0 < n ∧ 0 < d.separation ∧ 0 ≤ d.root.lo ∧ 0 ≤ d.root.hi ∧
    d.root.lo^2 ≤ varianceMin d.probability.lo d.probability.hi ∧
    varianceMax d.probability.lo d.probability.hi + d.noise/n ≤ d.root.hi^2 ∧
    d.displacement.lo ≤ min (d.threshold.lo*d.root.lo) (d.threshold.lo*d.root.hi) ∧
    max (d.threshold.hi*d.root.lo) (d.threshold.hi*d.root.hi) ≤ d.displacement.hi)

/-- The displacement interval bounds H/g for the actual standardized law.
The physical threshold and the variance cap are input from the enclosing box. -/
theorem displacement_sound {d : CountDomain} {n : ℕ} (ok : d.check n = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hp : d.probability.Contains (IidCounts.p P)) (hH : d.threshold.Contains H)
    (hn : (n:ℝ)*(IidCounts.totalVariance P - IidCounts.p P*(1-IidCounts.p P)) ≤ d.noise) :
    d.displacement.Contains (H/IidCounts.gap P) := by
  obtain ⟨ns,_,_,top,low,high,left,right⟩ := of_decide_eq_true ok
  have npos : (0:ℝ) < n := by exact_mod_cast ns
  let g := IidCounts.gap P
  let w := IidCounts.totalVariance P
  let v := IidCounts.p P*(1-IidCounts.p P)
  have hg : 0 < g := IidCounts.gap_pos hP
  have unit : g^2*w = 1 := IidCounts.gap_sq_mul_total hP
  have var : v ≤ w := by
    have p₀ : 0 ≤ IidCounts.p P := by unfold IidCounts.p; positivity
    have p₁ : IidCounts.p P ≤ 1 := by unfold IidCounts.p; exact_mod_cast P.apply_le_one (Set.Ioi 0)
    have a : 0 ≤ IidCounts.second (IidCounts.lowerNoise P g) := integral_nonneg fun x => sq_nonneg x
    have b : 0 ≤ IidCounts.second (IidCounts.upperNoise P g) := integral_nonneg fun x => sq_nonneg x
    dsimp only [v,w,IidCounts.totalVariance]
    linarith only [mul_nonneg (sub_nonneg.mpr p₁) a,mul_nonneg p₀ b]
  have pos : 0 < w := by
    by_contra! h
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) h,unit]
  have root := Real.sq_sqrt pos.le
  have root₀ := Real.sqrt_nonneg w
  have lower := (Rat.cast_le (K := ℝ)).mpr low
  have upper := (Rat.cast_le (K := ℝ)).mpr high
  push_cast at lower upper
  have varianceLow : (varianceMin d.probability.lo d.probability.hi:ℝ) ≤ v := varianceMin_sound hp
  have varianceHigh : v ≤ (varianceMax d.probability.lo d.probability.hi:ℝ) := varianceMax_sound hp
  have rem : w-v ≤ (d.noise:ℝ)/n := (le_div_iff₀ npos).mpr (by linarith only [hn])
  have rlo : (d.root.lo:ℝ) ≤ Real.sqrt w := by nlinarith only [lower,varianceLow,var,root,root₀]
  have rhi : Real.sqrt w ≤ (d.root.hi:ℝ) := by
    have ht : (0:ℝ) ≤ d.root.hi := by exact_mod_cast top
    nlinarith only [upper,varianceHigh,rem,root,ht]
  have scale : g*Real.sqrt w = 1 := by
    have sq : (g*Real.sqrt w)^2 = 1 := by rw [mul_pow,root,unit]
    nlinarith only [sq,mul_nonneg hg.le root₀]
  have coord : H/g = H*Real.sqrt w := by
    apply (div_eq_iff hg.ne').mpr
    linear_combination -H*scale
  have l := (Rat.cast_le (K := ℝ)).mpr left
  have r := (Rat.cast_le (K := ℝ)).mpr right
  push_cast at l r
  change _ ≤ H/g ∧ H/g ≤ _
  rw [coord]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hH.1 root₀)
    by_cases s : 0 ≤ (d.threshold.lo:ℝ)
    · exact (l.trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left rlo s)
    · exact (l.trans (min_le_right _ _)).trans (mul_le_mul_of_nonpos_left rhi (le_of_not_ge s))
  · apply (mul_le_mul_of_nonneg_right hH.2 root₀).trans
    by_cases s : 0 ≤ (d.threshold.hi:ℝ)
    · exact (mul_le_mul_of_nonneg_left rhi s).trans ((le_max_right _ _).trans r)
    · exact (mul_le_mul_of_nonpos_left rlo (le_of_not_ge s)).trans ((le_max_left _ _).trans r)

end CountDomain

structure CountCover where
  domain : CountDomain
  slabs : List ProbabilitySlab

namespace CountCover

def slabCheck (d : CountDomain) (n : ℕ) (s : ProbabilitySlab) : Bool :=
  s.rectangles.all (fun r => decide (r.probability.lo ≤ s.probability.lo ∧
      s.probability.hi ≤ r.probability.hi ∧ 0 < r.count ∧ r.count < n ∧
      r.witness.val.left = -r.phase.hi/d.separation ∧
      r.witness.val.right = -r.phase.lo/d.separation)) &&
    coversRange CountRectangle.coordinate (n*s.probability.lo+d.displacement.lo)
      (n*s.probability.hi+d.displacement.hi) s.rectangles

def check (c : CountCover) (n : ℕ) : Bool :=
  c.domain.check n && coversRange ProbabilitySlab.probability c.domain.probability.lo
    c.domain.probability.hi c.slabs && c.slabs.all (slabCheck c.domain n)

open IidCounts in
theorem sound {c : CountCover} {n : ℕ} (ok : c.check n = true)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hp : c.domain.probability.Contains (p P)) (hH : c.domain.threshold.Contains H)
    (hn : (n:ℝ)*(totalVariance P - p P*(1-p P)) ≤ c.domain.noise) :
    ∃ s ∈ c.slabs, ∃ r ∈ s.rectangles, ∃ u : ℝ,
      0 < r.count ∧ r.count < n ∧ r.probability.Contains (p P) ∧ r.phase.Contains u ∧
      (r.count:ℝ)+u = n*p P + H/gap P ∧
      -u/c.domain.separation ∈ Set.Icc (r.witness.val.left:ℝ) r.witness.val.right := by
  obtain ⟨⟨dom,cover⟩,slabs⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  have hd := CountDomain.displacement_sound dom hP hp hH hn
  obtain ⟨s,hs,ps⟩ := coversRange_sound _ cover hp
  obtain ⟨all,chain⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp slabs s hs)
  let z := n*p P+H/gap P
  have incl : z ∈ Set.Icc ((n*s.probability.lo+c.domain.displacement.lo:ℚ):ℝ)
      ((n*s.probability.hi+c.domain.displacement.hi:ℚ):ℝ) := by
    push_cast
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left ps.1 (Nat.cast_nonneg n)) hd.1,
      add_le_add (mul_le_mul_of_nonneg_left ps.2 (Nat.cast_nonneg n)) hd.2⟩
  obtain ⟨r,hr,rz⟩ := coversRange_sound _ chain incl
  obtain ⟨l,h,k,k',left,right⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  obtain ⟨a,b⟩ := rz
  simp only [CountRectangle.coordinate,Rat.cast_add,Rat.cast_natCast] at a b
  have phase : r.phase.Contains (z-r.count) := ⟨by linarith only [a],by linarith only [b]⟩
  refine ⟨s,hs,r,hr,z-r.count,k,k',⟨((Rat.cast_le (K := ℝ)).mpr l).trans ps.1,
    ps.2.trans ((Rat.cast_le (K := ℝ)).mpr h)⟩,phase,by dsimp only [z]; ring,?_⟩
  have sep : 0 < c.domain.separation := (of_decide_eq_true dom).2.1
  have pos : 0 ≤ (c.domain.separation:ℝ) := by exact_mod_cast sep.le
  rw [left,right]
  push_cast
  exact ⟨div_le_div_of_nonneg_right (neg_le_neg phase.2) pos,
    div_le_div_of_nonneg_right (neg_le_neg phase.1) pos⟩

end CountCover
end Sharp
