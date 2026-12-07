module

public import BerryEsseen.Certificates.CompactProfileExp
public import BerryEsseen.Analysis.UniformPrawitzEnvelope
public import BerryEsseen.Analysis.ExponentialAverageRational

/-!
# Scalar enclosures used by compact Prawitz quadrature

Profile values are bounded at the two fixed-point endpoints by antitonicity.
Exponential upper bounds use the reciprocal Taylor enclosure at one 128th
of the lower exponent and seven outward-rounded squarings.
-/

@[expose] public section
namespace BerryEsseen

def compactPointI (s : SInt) : DInterval := ⟨s,s⟩

def compactMinI (x y : DInterval) : DInterval :=
  ⟨x.lo.min y.lo, x.hi.min y.hi⟩

def compactMaxI (x y : DInterval) : DInterval :=
  ⟨x.lo.max y.lo, x.hi.max y.hi⟩

def compactPointQChecked (s : SInt) : Option DInterval :=
  let p := compactPointI s
  if s.ble (DInterval.ofNat 4).hi then
    some ((DInterval.divNat (DInterval.ofNat 1) 2).sub
      ((DInterval.ofURat ⟨62,625⟩).mul p))
  else if s.ble DInterval.twoPiLoVal then do
    let (_,c) ← DInterval.sinCosChecked p
    let k ← DInterval.profileA0Checked
    let den := p.sq
    if den.posGuard then
      some ((k.mul ((DInterval.ofNat 1).sub c)).divPos den)
    else none
  else some ⟨SInt.zero,(DInterval.ofURat ⟨1,2⟩).hi⟩

def compactProfileChecked (z : DInterval) : Option DInterval := do
  let upper ← compactPointQChecked z.lo.maxZero
  let lower ← compactPointQChecked z.hi.maxZero
  return ⟨lower.lo.maxZero, upper.hi.min (DInterval.ofURat ⟨1,2⟩).hi⟩

def compactExpUpperChecked (x : DInterval) : Option SInt := some (compactFastExpUpper x)

theorem compactPointI_mem (s : SInt) : (compactPointI s).mem s.toReal := ⟨le_rfl,le_rfl⟩

theorem compactMinI_mem {x y : DInterval} {a b : ℝ} (hx : x.mem a) (hy : y.mem b) :
    (compactMinI x y).mem (min a b) := by
  simpa [compactMinI,DInterval.mem,SInt.toReal_min] using
    And.intro (min_le_min hx.1 hy.1) (min_le_min hx.2 hy.2)

theorem compactMaxI_mem {x y : DInterval} {a b : ℝ} (hx : x.mem a) (hy : y.mem b) :
    (compactMaxI x y).mem (max a b) := by
  simpa [compactMaxI,DInterval.mem,SInt.toReal_max] using
    And.intro (max_le_max hx.1 hy.1) (max_le_max hx.2 hy.2)

theorem compactNat1_mem : (DInterval.ofNat 1).mem 1 := by simpa using DInterval.mem_ofNat 1

theorem compactRat_mem (n d : Nat) (hd : 1 ≤ d) :
    (DInterval.ofURat ⟨n,d⟩).mem ((n : ℝ) / (d : ℝ)) :=
  DInterval.mem_ofURat (by simpa [URat.valid] using hd)

theorem compactHalf_mem : (DInterval.ofURat ⟨1,2⟩).mem (1/2) := by
  simpa using compactRat_mem 1 2 (by decide)

theorem compactPointQChecked_sound {s : SInt} {b : DInterval} (hs : 0 ≤ s.toReal)
    (h : compactPointQChecked s = some b) : b.mem (fourierProfileQ s.toReal) := by
  unfold compactPointQChecked at h
  dsimp only at h
  split at h
  next h4 =>
    have hle := (SInt.ble_iff_toReal_le _ _).mp h4
    rw [DInterval.toReal_ofNat_hi] at hle
    rw [fourierProfileQ_of_le_four (by simpa using hle)]
    cases h
    exact DInterval.mem_sub (by simpa using DInterval.mem_divNat compactNat1_mem (d := 2) (by decide))
      (DInterval.mem_mul (by simpa [fourierProfileKappa] using compactRat_mem 62 625 (by decide)) (compactPointI_mem s))
  next h4 =>
    split at h
    next h2 =>
      have hle := ((SInt.ble_iff_toReal_le _ _).mp h2).trans DInterval.twoPiLoVal_le_two_pi
      have hgt : (4 : ℝ) < s.toReal := by
        by_contra! hn
        exact h4 ((SInt.ble_iff_toReal_le _ _).mpr (by simpa [DInterval.toReal_ofNat_hi] using hn))
      rw [fourierProfileQ_eq_mid_on_Icc ⟨hgt.le,hle⟩]
      cases hsc : DInterval.sinCosChecked (compactPointI s) with
      | none => simp [hsc] at h
      | some sc =>
        rcases sc with ⟨sI,cI⟩
        cases hk : DInterval.profileA0Checked with
        | none => simp [hsc,hk] at h
        | some k =>
          simp only [hsc,hk,bind,Option.bind] at h
          split at h
          next hg =>
            cases h
            exact DInterval.mem_divPos hg (DInterval.mem_mul
              (DInterval.mem_profileA0Checked hk).1
              (DInterval.mem_sub compactNat1_mem
                (DInterval.mem_sinCosChecked hsc (compactPointI_mem s)).2))
              (DInterval.mem_sq (compactPointI_mem s))
          next => contradiction
    next =>
      cases h
      exact ⟨by simpa [SInt.toReal_zero] using fourierProfileQ_nonneg s.toReal,
        (fourierProfileQ_le_half hs).trans
          compactHalf_mem.2⟩

theorem compactProfileChecked_sound {z b : DInterval} {v : ℝ} (hz : z.mem v)
    (hv : 0 ≤ v) (h : compactProfileChecked z = some b) : b.mem (fourierProfileQ v) := by
  unfold compactProfileChecked at h
  cases hu : compactPointQChecked z.lo.maxZero with
  | none => simp [hu] at h
  | some upper =>
    cases hl : compactPointQChecked z.hi.maxZero with
    | none => simp [hu,hl] at h
    | some lower =>
      simp [hu,hl] at h
      subst b
      have hlo : 0 ≤ z.lo.maxZero.toReal := by rw [SInt.toReal_maxZero]; positivity
      have hhi : 0 ≤ z.hi.maxZero.toReal := by rw [SInt.toReal_maxZero]; positivity
      have hlv : z.lo.maxZero.toReal ≤ v := by rw [SInt.toReal_maxZero]; exact max_le hv hz.1
      have hvh : v ≤ z.hi.maxZero.toReal := by rw [SInt.toReal_maxZero]; exact hz.2.trans (le_max_right _ _)
      have low := (compactPointQChecked_sound hhi hl).1.trans
        (antitoneOn_fourierProfileQ hv hhi hvh)
      have high := (antitoneOn_fourierProfileQ hlo hv hlv).trans (compactPointQChecked_sound hlo hu).2
      constructor
      · change lower.lo.maxZero.toReal ≤ _
        rw [SInt.toReal_maxZero]
        exact max_le (fourierProfileQ_nonneg v) low
      · change _ ≤ (upper.hi.min _).toReal
        rw [SInt.toReal_min]
        exact le_min high ((fourierProfileQ_le_half hv).trans
          compactHalf_mem.2)

theorem compactExpUpperChecked_sound {x : DInterval} {u : ℝ} {b : SInt}
    (hx : x.mem u) (hu : 0 ≤ u) (h : compactExpUpperChecked x = some b) :
    Real.exp (-u) ≤ b.toReal := by
  cases h
  exact compactFastExpUpper_sound hx hu

end BerryEsseen
