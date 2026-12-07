module

public import BerryEsseen.Certificates.CompactProfileArithmetic

/-!
# Whole-rectangle enclosures for the compact smoothing profiles

All operations use outward fixed-point rounding.  The frequency profile is
evaluated only at its endpoints, using antitonicity.  The same principle lets
us evaluate the rational upper bound for the exponential average just once,
at the lower endpoint of its argument.
-/

@[expose] public section
namespace BerryEsseen

def compactRhoI (A : DInterval) :=
  compactMaxI (DInterval.ofURat ⟨37,20⟩) (DInterval.mulNat 6 A)

def compactReciprocalI (A : DInterval) :=
  compactMinI (DInterval.ofURat ⟨1,40⟩) ((DInterval.mulNat 20 A).divNat 37).sq

def compactYI (A T : DInterval) := ((DInterval.mulNat 4 T).divPos A).sq

def compactArgumentI (A T : DInterval) :=
  ((DInterval.ofNat 1).add (compactRhoI A).invPos).mul (DInterval.mulNat 4 T)

def compactErrorI (T y d : DInterval) :=
  (((DInterval.mulNat 4 T).mul y).divNat 6).add ((d.mul y.sq).divNat 8)

private theorem rho_mem {A : DInterval} {a : ℝ} (hA : A.mem a) :
    (compactRhoI A).mem (uniformPrawitzRho a) := by
  apply compactMaxI_mem
  · simpa using compactRat_mem 37 20 (by decide)
  · simpa using DInterval.mem_mulNat 6 hA

private theorem reciprocal_mem {A : DInterval} {a : ℝ} (hA : A.mem a) :
    (compactReciprocalI A).mem (uniformPrawitzReciprocal a) := by
  apply compactMinI_mem
  · simpa using compactRat_mem 1 40 (by decide)
  · simpa using DInterval.mem_sq (DInterval.mem_divNat (DInterval.mem_mulNat 20 hA)
      (d := 37) (by decide))

theorem compactYI_mem {A T : DInterval} {a t : ℝ} (hg : A.posGuard = true)
    (hA : A.mem a) (hT : T.mem t) : (compactYI A T).mem (uniformPrawitzY a t) := by
  simpa [uniformPrawitzY,compactYI] using DInterval.mem_sq
    (DInterval.mem_divPos hg (DInterval.mem_mulNat 4 hT) hA)

private theorem argument_mem {A T : DInterval} {a t : ℝ}
    (hg : (compactRhoI A).posGuard = true) (hA : A.mem a) (hT : T.mem t) :
    (compactArgumentI A T).mem ((1+1/uniformPrawitzRho a)*(4*t)) := by
  simpa [compactArgumentI] using DInterval.mem_mul
    (DInterval.mem_add compactNat1_mem (DInterval.mem_invPos hg (rho_mem hA)))
    (DInterval.mem_mulNat 4 hT)

private theorem error_mem {T y d : DInterval} {a t : ℝ}
    (hT : T.mem t) (hy : y.mem (uniformPrawitzY a t)) (hd : d.mem (uniformPrawitzReciprocal a)) :
    (compactErrorI T y d).mem (uniformPrawitzError a t) := by
  simpa [uniformPrawitzError,compactErrorI] using DInterval.mem_add
    (DInterval.mem_divNat (DInterval.mem_mul (DInterval.mem_mulNat 4 hT) hy) (d := 6) (by decide))
    (DInterval.mem_divNat (DInterval.mem_mul hd (DInterval.mem_sq hy)) (d := 8) (by decide))

/-- A verified nonnegative upper bound can be used as an interval operand. -/
def compactNonnegI (b : SInt) : DInterval := ⟨SInt.zero,b⟩

theorem compactNonnegI_mem {x : ℝ} {b : SInt} (hx : 0 ≤ x) (hb : x ≤ b.toReal) :
    (compactNonnegI b).mem x := ⟨by simpa [compactNonnegI,SInt.toReal_zero] using hx,hb⟩

def compactAverageChecked (X : DInterval) : Option SInt :=
  let s := compactPointI X.lo.maxZero
  let den := ((DInterval.ofNat 6).add (DInterval.mulNat 4 s)).add s.sq
  if den.posGuard then some (((DInterval.ofNat 6).add s).divPos den).hi else none

theorem compactAverageChecked_sound {X : DInterval} {x : ℝ} {b : SInt} (hX : X.mem x)
    (hx : 0 ≤ x) (h : compactAverageChecked X = some b) :
    (compactNonnegI b).mem (exponentialAverageDecay x) := by
  unfold compactAverageChecked at h
  dsimp only at h
  split at h
  next hg =>
    cases h
    have hs := compactPointI_mem X.lo.maxZero
    have hs0 : 0 ≤ X.lo.maxZero.toReal := by rw [SInt.toReal_maxZero]; exact le_max_left _ _
    have hle : X.lo.maxZero.toReal ≤ x := by rw [SInt.toReal_maxZero]; exact max_le hx hX.1
    apply compactNonnegI_mem (exponentialAverageDecay_nonneg hx)
    apply (exponentialAverageDecay_le_rational_of_le hs0 hle).trans
    have hd := DInterval.mem_add
      (DInterval.mem_add (DInterval.mem_ofNat 6) (DInterval.mem_mulNat 4 hs)) (DInterval.mem_sq hs)
    simpa [exponentialAverageRational] using
      (DInterval.mem_divPos hg (DInterval.mem_add (DInterval.mem_ofNat 6) hs) hd).2
  next => contradiction

/-- Common arguments for both frequency ranges. -/
structure CompactProfileArguments where
  y : DInterval
  q : DInterval

def compactArgumentsChecked (A T : DInterval) : Option CompactProfileArguments := do
  if !(A.posGuard && (compactRhoI A).posGuard) then none else
    let q ← compactProfileChecked (compactArgumentI A T)
    return ⟨compactYI A T,q⟩

private theorem arguments_mem {A T : DInterval} {a t : ℝ} {p : CompactProfileArguments}
    (hA : A.mem a) (hT : T.mem t) (ht : 0 ≤ t) (h : compactArgumentsChecked A T = some p) :
    p.y.mem (uniformPrawitzY a t) ∧ p.q.mem (uniformPrawitzQ a t) := by
  unfold compactArgumentsChecked at h
  split at h
  next => contradiction
  next hg =>
    have hg' : A.posGuard = true ∧ (compactRhoI A).posGuard = true := by simpa using hg
    cases hq : compactProfileChecked (compactArgumentI A T) with
    | none => simp [hq] at h
    | some q =>
      simp [hq] at h
      subst p
      refine ⟨compactYI_mem hg'.1 hA hT, compactProfileChecked_sound
        (argument_mem hg'.2 hA hT) ?_ hq⟩
      have := uniformPrawitzRho_pos a
      positivity

def compactModulusChecked (A T : DInterval) : Option SInt := do
  let p ← compactArgumentsChecked A T
  compactExpUpperChecked (p.y.mul p.q)

private theorem modulus_mem {p : CompactProfileArguments} {a t : ℝ} {b : SInt}
    (hy : p.y.mem (uniformPrawitzY a t)) (hq : p.q.mem (uniformPrawitzQ a t))
    (ht : 0 ≤ t) (h : compactExpUpperChecked (p.y.mul p.q) = some b) :
    (compactNonnegI b).mem (uniformPrawitzModulus a t) := by
  apply compactNonnegI_mem (Real.exp_pos _).le
  simpa [uniformPrawitzModulus] using compactExpUpperChecked_sound (DInterval.mem_mul hy hq)
    (mul_nonneg (sq_nonneg _) (uniformPrawitzQ_mem a ht).1) h

theorem compactModulusChecked_sound {A T : DInterval} {a t : ℝ} {b : SInt}
    (hA : A.mem a) (hT : T.mem t) (ht : 0 ≤ t) (h : compactModulusChecked A T = some b) :
    uniformPrawitzModulus a t ≤ b.toReal := by
  unfold compactModulusChecked at h
  cases hp : compactArgumentsChecked A T with
  | none => simp [hp] at h
  | some p =>
    simp [hp] at h
    obtain ⟨hy,hq⟩ := arguments_mem hA hT ht hp
    exact (modulus_mem hy hq ht h).2

structure CompactEnvelopeBounds where
  difference : SInt
  modulus : SInt
  gaussian : SInt
deriving Repr

def compactDifferenceI (T y d : DInterval) (mixed average modulus gaussian : SInt) : DInterval :=
  compactMinI (((compactErrorI T y d).mul (compactNonnegI mixed)).mul
    (compactMinI (DInterval.ofNat 1) ((compactNonnegI average).add d)))
    ((compactNonnegI modulus).add (compactNonnegI gaussian))

def compactEnvelopeChecked (A T : DInterval) : Option CompactEnvelopeBounds := do
  let p ← compactArgumentsChecked A T
  let d := compactReciprocalI A
  let modulus ← compactExpUpperChecked (p.y.mul p.q)
  let gaussian ← compactExpUpperChecked (p.y.divNat 2)
  let mixed ← compactExpUpperChecked ((((DInterval.ofNat 1).sub d).mul p.y).mul p.q)
  let average ← compactAverageChecked (p.y.mul ((DInterval.ofURat ⟨1,2⟩).sub p.q))
  return ⟨(compactDifferenceI T p.y d mixed average modulus gaussian).hi,modulus,gaussian⟩

theorem compactEnvelopeChecked_sound {A T : DInterval} {a t : ℝ} {b : CompactEnvelopeBounds}
    (hA : A.mem a) (hT : T.mem t) (ht : 0 ≤ t) (h : compactEnvelopeChecked A T = some b) :
    uniformPrawitzDifference a t ≤ b.difference.toReal ∧
    uniformPrawitzModulus a t ≤ b.modulus.toReal ∧
    uniformPrawitzGaussian a t ≤ b.gaussian.toReal := by
  unfold compactEnvelopeChecked at h
  obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g,hg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨hy,hq⟩ := arguments_mem hA hT ht hp
  have hd := reciprocal_mem hA
  have hy0 : 0 ≤ uniformPrawitzY a t := sq_nonneg _
  have hq0 := uniformPrawitzQ_mem a ht
  have h1d := sub_nonneg.mpr (uniformPrawitzReciprocal_le_one a)
  have hM := modulus_mem hy hq ht hm
  have hG : (compactNonnegI g).mem (uniformPrawitzGaussian a t) := by
    apply compactNonnegI_mem (Real.exp_pos _).le
    simpa [uniformPrawitzGaussian,neg_div] using compactExpUpperChecked_sound
      (DInterval.mem_divNat hy (d := 2) (by decide)) (div_nonneg hy0 (by norm_num)) hg
  have hE := compactNonnegI_mem (Real.exp_pos _).le (compactExpUpperChecked_sound
    (DInterval.mem_mul (DInterval.mem_mul (DInterval.mem_sub compactNat1_mem hd) hy) hq)
    (mul_nonneg (mul_nonneg h1d hy0) hq0.1) he)
  have hC := compactAverageChecked_sound
    (DInterval.mem_mul hy (DInterval.mem_sub compactHalf_mem hq))
    (mul_nonneg hy0 (sub_nonneg.mpr hq0.2)) hc
  refine ⟨?_,hM.2,hG.2⟩
  have hl := DInterval.mem_mul (DInterval.mem_mul (error_mem hT hy hd) hE)
    (compactMinI_mem compactNat1_mem (DInterval.mem_add hC hd))
  have hr := DInterval.mem_add hM hG
  simpa only [uniformPrawitzDifference,compactDifferenceI,neg_mul] using (compactMinI_mem hl hr).2

/-- Rewriting the moving cutoff before interval evaluation avoids two
occurrences of the same parameter in the ratio `tau(a) / a`. -/
def compactTailZI (A : DInterval) : DInterval :=
  DInterval.mulNat 8 (((DInterval.ofURat ⟨1,2⟩).add ((DInterval.ofURat ⟨2,25⟩).divPos A)).sq)

private theorem compactTailZI_mem {A : DInterval} {a : ℝ} (hA : A.mem a)
    (hg : A.posGuard = true) : (compactTailZI A).mem (uniformPrawitzY a (uniformPrawitzTau a)/2) := by
  have ha := ((DInterval.posGuard_iff _).mp hg).trans_le hA.1
  have htt : (uniformPrawitzY a (uniformPrawitzTau a)/2) = 8*(1/2+(2/25)/a)^2 := by
    unfold uniformPrawitzY uniformPrawitzTau
    field_simp
    ring
  rw [htt]
  have hc : (DInterval.ofURat ⟨2,25⟩).mem (2/25) := by simpa using compactRat_mem 2 25 (by decide)
  simpa [compactTailZI] using DInterval.mem_mulNat 8
    (DInterval.mem_sq (DInterval.mem_add compactHalf_mem (DInterval.mem_divPos hg hc hA)))

private theorem tailFactor_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    1/y - 1/(y+1)^2 ≤ 1/x - 1/(x+1)^2 := by
  have hy := hx.trans_le hxy
  have hx1 : 0 < x+1 := by positivity
  have hy1 : 0 < y+1 := by positivity
  have h :
      (1/x-1/(x+1)^2) - (1/y-1/(y+1)^2) =
      (y-x)*((x*y)^2+x^2*y+x*y^2+2*x*y+x^2+y^2+2*x+2*y+1) /
        (x*y*(x+1)^2*(y+1)^2) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (by positivity)) (by positivity)

def compactTailFactorChecked (s : SInt) : Option SInt :=
  let u := compactPointI s
  let top := (u.add (DInterval.ofNat 1)).sq
  if u.posGuard && top.posGuard then some (u.invPos.sub top.invPos).hi else none

private theorem tailFactor_mem {s : SInt} {z : ℝ} {b : SInt} (hlo : s.toReal ≤ z)
    (h : compactTailFactorChecked s = some b) :
    (compactNonnegI b).mem (1/z - 1/(z+1)^2) := by
  unfold compactTailFactorChecked at h
  dsimp only at h
  split at h
  next hg =>
    obtain ⟨hs,hp⟩ := Bool.and_eq_true_iff.mp hg
    cases h
    have hpos := (DInterval.posGuard_iff _).mp hs
    change 0 < s.toReal at hpos
    have hz := hpos.trans_le hlo
    have hf := (DInterval.mem_sub (DInterval.mem_invPos hs (compactPointI_mem s))
      (DInterval.mem_invPos hp (DInterval.mem_sq
        (DInterval.mem_add (compactPointI_mem s) compactNat1_mem)))).2
    apply compactNonnegI_mem _ ((tailFactor_antitone hpos hlo).trans hf)
    apply sub_nonneg.mpr (one_div_le_one_div_of_le hz ?_)
    nlinarith [sq_nonneg z]
  next => contradiction

def compactTailChecked (A : DInterval) : Option SInt := do
  if !A.posGuard then none else
    let z := compactTailZI A
    let e ← compactExpUpperChecked z
    let f ← compactTailFactorChecked z.lo
    return ((((compactNonnegI e).mul (compactNonnegI f)).mul DInterval.invPiVal).divNat 2).hi

theorem compactTailChecked_sound {A : DInterval} {a : ℝ} {b : SInt}
    (hA : A.mem a) (h : compactTailChecked A = some b) : uniformPrawitzTail a ≤ b.toReal := by
  unfold compactTailChecked at h
  split at h
  next => contradiction
  next hg =>
    have hpos : A.posGuard = true := by simpa using hg
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have hz := compactTailZI_mem hA hpos
    have hz0 : 0 ≤ uniformPrawitzY a (uniformPrawitzTau a)/2 := div_nonneg (sq_nonneg _) (by norm_num)
    have hE := compactNonnegI_mem (Real.exp_pos _).le (compactExpUpperChecked_sound hz hz0 he)
    have hF := tailFactor_mem hz.1 hf
    have hprod := (DInterval.mem_divNat
      (DInterval.mem_mul (DInterval.mem_mul hE hF) DInterval.mem_invPiVal)
      (d := 2) (by decide)).2
    unfold uniformPrawitzTail
    convert hprod using 1
    push_cast
    ring

end BerryEsseen
