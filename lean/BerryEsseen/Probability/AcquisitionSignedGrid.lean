module

public import BerryEsseen.Probability.AcquisitionSignedCell
public import BerryEsseen.Analysis.BetaMomentCap

/-!
# Checking the signed acquisition cells

Divide the third absolute moment into seventeen intervals of width 1/20.
On each interval, a rational majorant for |β| follows from the squared
moment inequality. Divide both signed moment ranges into quarters. The
272 closed cells cover the actual law even on subdivision boundaries.
All corner arithmetic is over rationals and is cast into the real
inequalities used by the conservation theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen
namespace AcquisitionSignedGrid

def lo (i : Fin 17) : ℚ := 1+(i.val:ℚ)/20
def hi (i : Fin 17) : ℚ := 1+((i.val:ℚ)+1)/20
def betaCap (u : ℚ) : ℚ :=
  min (13/20) (min ((4/5)*(u-1)+1/5) (min ((11/20)*(u-1)+53/200) ((2/5)*(u-1)+33/100)))
def left (d : ℚ) (j : Fin 4) : ℚ := d*((j.val:ℚ)/2-1)
def right (d : ℚ) (j : Fin 4) : ℚ := d*(((j.val:ℚ)+1)/2-1)

def maxProduct (b B g G : ℚ) : ℚ :=
  max (max (b*g) (b*G)) (max (B*g) (B*G))

def qCorner (A M kL kU g c r : ℚ) : ℚ :=
  let u := 2*M/3-1/2
  let q (k : ℚ) := max (max |c*k| |c*k+(2/5)*(-1/2)|) (max |c*k| |c*k+(2/5)*u|)
  c*A+(max (q kL) (q kU)+1/4)^2/(4*(c*r+min 0 g/5))

def qCap (l u b B g G : ℚ) : ℚ :=
  let R : ℚ := 96/25
  let C := R*(R+2-(3/2)*u)/(R+1/2)*(u-1)
  let kL := -3*max (l*B) (u*B)-C
  let kU := -3*min (l*b) (u*b)+C
  let M := 1+(R+1)^2/(R+1/2)*(u-1)
  let A := max 0 (3*B/2+3*u^2/8)*(u+1)+(3/2)*((R-l)^2/8)*(u-g)+u^3/4+
    3*maxProduct b B g G/2-l/2
  let price := qCorner A M kL kU g
  max (max (price (4097/10000) l) (price (4097/10000) u))
    (max (price (167/400) l) (price (167/400) u))

private theorem qCap_cast (l u b B g G : ℚ) :
    (qCap l u b B g G : ℝ) = acquisitionSignedCap l u b B g G := by
  simp [qCap,qCorner,maxProduct,acquisitionSignedCap,acquisitionSignedA,jointProductUpper,
    signedRemainderCellCap,remainderFourCornerCap,remainderCornerCap,fourCornerB,signedCellCurvature,
    supportK1Radius,signedRhoBetaUpper,signedRhoBetaLower]

private def validBeta (i : Fin 17) : Prop :=
  let u := hi i
  let d := betaCap u
  0 ≤ d ∧ d < 1 ∧ u^2*(1-d^2) < (1+d^2)^2

private def validCell (i : Fin 17) (j k : Fin 4) : Prop :=
  let l := lo i
  let u := hi i
  let b := betaCap u
  let g := left u k
  let G := right u k
  let U := qCap l u (left b j) (right b j) g G
  0 < (4097/10000)*l+min 0 g/5 ∧ U < 14 ∧
    U+4 < 43*(997/2500)/6*((3162/1000)*l-G) ∧
    U+3 < (47/5)*l ∧ U+2 < (44/5)*l

private instance (i : Fin 17) : Decidable (validBeta i) := by unfold validBeta; infer_instance
private instance (i : Fin 17) (j k : Fin 4) : Decidable (validCell i j k) := by
  unfold validCell
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checkedBeta : ∀ i : Fin 17, validBeta i := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checkedCells : ∀ (i : Fin 17) (j k : Fin 4), validCell i j k := by decide +kernel

private theorem exists_quarter (d : ℚ) {x : ℝ} (hx : |x| ≤ (d:ℝ)) :
    ∃ j : Fin 4, x ∈ Icc (left d j : ℝ) (right d j : ℝ) := by
  obtain ⟨hb,hB⟩ := abs_le.mp hx
  by_cases h₁ : x ≤ -(d:ℝ)/2
  · refine ⟨0,?_⟩
    constructor <;> norm_num [left,right] <;> linarith
  by_cases h₂ : x ≤ 0
  · refine ⟨1,?_⟩
    constructor <;> norm_num [left,right] <;> linarith
  by_cases h₃ : x ≤ (d:ℝ)/2
  · refine ⟨2,?_⟩
    constructor <;> norm_num [left,right] <;> linarith
  · refine ⟨3,?_⟩
    constructor <;> norm_num [left,right] <;> linarith

private theorem exists_row {r : ℝ} (hr : 1 ≤ r) (hu : r < 37/20) :
    ∃ i : Fin 17, r ∈ Icc (lo i : ℝ) (hi i : ℝ) := by
  let m := ⌊20*(r-1)⌋₊
  have hm : (m:ℝ) ≤ 20*(r-1) := Nat.floor_le (by linarith)
  have hm' : 20*(r-1) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have h17 : m < 17 := by
    by_contra! h
    have : 17 ≤ (m:ℝ) := by exact_mod_cast h
    linarith
  refine ⟨⟨m,h17⟩,?_⟩
  norm_num [lo,hi,mem_Icc]
  constructor <;> linarith

end AcquisitionSignedGrid

open AcquisitionSignedGrid in
/-- Select a signed cell containing the actual moments and paying for the
actual remainder. Further rational inequalities on these same cells can
therefore share the covering and four-corner proofs. -/
theorem StandardizedLaw.acquisition_grid_cell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (H c : ℝ) {K : ℝ}
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96/25) (hu : thirdAbsoluteMoment P < 37/20)
    (hc : c ∈ Icc (4097/10000) (167/400))
    (hE : |fourierRemainderE P n H| ≤ K+(1/4)*|H|) :
    ∃ (i : Fin 17) (j k : Fin 4),
      let l := lo i
      let u := hi i
      let b := betaCap u
      thirdAbsoluteMoment P ∈ Icc (l:ℝ) (u:ℝ) ∧
      signedSecondMoment P ∈ Icc (left b j:ℝ) (right b j:ℝ) ∧
      thirdSignedMoment P ∈ Icc (left u k:ℝ) (right u k:ℝ) ∧
      conservationRemainder P n H c ≤ K+(qCap l u (left b j) (right b j) (left u k) (right u k):ℝ) := by
  obtain ⟨i,hr⟩ := exists_row hP.thirdAbsoluteMoment_ge_one hu
  let l := lo i
  let u := hi i
  let b := betaCap u
  have hlo : 0 < (l:ℝ) := by dsimp [l,lo]; positivity
  have hiu : (u:ℝ) ≤ 37/20 := by
    have him : (i.val:ℝ) ≤ 16 := by exact_mod_cast (by omega : i.val ≤ 16)
    dsimp [u,hi]
    push_cast
    linarith
  obtain ⟨hb₀,hb₁,hTest⟩ := checkedBeta i
  have hb : |signedSecondMoment P| ≤ (b:ℝ) :=
    (hP.abs_signedSecondMoment_lt_of_rho_le hr.2
      ⟨by exact_mod_cast hb₀,by exact_mod_cast hb₁⟩ (by exact_mod_cast hTest)).le
  obtain ⟨j,hβ⟩ := exists_quarter b hb
  obtain ⟨k,hγ⟩ := exists_quarter u ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hr.2)
  have hQr := (checkedCells i j k).1
  let U := qCap l u (left b j) (right b j) (left u k) (right u k)
  have hQ : 0 < signedCellCurvature (left u k) (4097/10000) l := by
    unfold signedCellCurvature
    have hp := (Rat.cast_lt (K := ℝ)).mpr hQr
    simpa [l,u] using hp
  have hf := hP.acquisition_signed_remainder_cell n H c hS hlo hr hiu hβ hγ hc hQ hE
  have hcast := qCap_cast l u (left b j) (right b j) (left u k) (right u k)
  change (U:ℝ) = _ at hcast
  rw [← hcast] at hf
  exact ⟨i,j,k,hr,hβ,hγ,hf⟩

open AcquisitionSignedGrid in
private theorem StandardizedLaw.acquisition_signed_grid_estimates
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (H c : ℝ) {K : ℝ}
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96/25) (hu : thirdAbsoluteMoment P < 37/20)
    (hc : c ∈ Icc (4097/10000) (167/400))
    (hE : |fourierRemainderE P n H| ≤ K+(1/4)*|H|) :
    (conservationRemainder P n H c < K+14 ∧
    conservationRemainder P n H c < K-4+43*(997/2500)/6*
      ((3162/1000)*thirdAbsoluteMoment P-thirdSignedMoment P)) ∧
    (conservationRemainder P n H c < K-3+(47/5)*thirdAbsoluteMoment P ∧
      conservationRemainder P n H c < K-2+(44/5)*thirdAbsoluteMoment P) := by
  obtain ⟨i,j,k,hr,_,hγ,hf⟩ := hP.acquisition_grid_cell n H c hS hu hc hE
  let l := lo i
  let u := hi i
  let b := betaCap u
  let U := qCap l u (left b j) (right b j) (left u k) (right u k)
  obtain ⟨_,hCr,hDr,hR3,hR2⟩ := checkedCells i j k
  change _ ≤ K+(U:ℝ) at hf
  have hC : (U:ℝ) < 14 := by exact_mod_cast hCr
  have hD : (U:ℝ)+4 < 43*(997/2500)/6*((3162/1000)*(l:ℝ)-(right u k:ℝ)) := by
    have hp := (Rat.cast_lt (K := ℝ)).mpr hDr
    simpa [U,b,l,u] using hp
  have hrel₃ : (U:ℝ)+3 < (47/5)*(l:ℝ) := by
    have hp := (Rat.cast_lt (K := ℝ)).mpr hR3
    simpa [U,b,l,u] using hp
  have hrel₂ : (U:ℝ)+2 < (44/5)*(l:ℝ) := by
    have hp := (Rat.cast_lt (K := ℝ)).mpr hR2
    simpa [U,b,l,u] using hp
  constructor <;> constructor <;> linarith only [hf,hC,hD,hrel₃,hrel₂,hr.1,hγ.2]

/-- Uniform first-box price and a signed price retaining the actual third
moment. Either conclusion can use a stronger Fourier intercept. -/
theorem StandardizedLaw.acquisition_signed_remainder_bounds
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (H c : ℝ) {K : ℝ}
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96/25) (hu : thirdAbsoluteMoment P < 37/20)
    (hc : c ∈ Icc (4097/10000) (167/400))
    (hE : |fourierRemainderE P n H| ≤ K+(1/4)*|H|) :
    conservationRemainder P n H c < K+14 ∧
    conservationRemainder P n H c < K-4+43*(997/2500)/6*
      ((3162/1000)*thirdAbsoluteMoment P-thirdSignedMoment P) :=
  (hP.acquisition_signed_grid_estimates n H c hS hu hc hE).1

/-- Relative remainder ceilings. Intercepts three and two give multiples
of the actual third absolute moment; the phase identity can cancel it. -/
theorem StandardizedLaw.acquisition_signed_remainder_relative
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (H c : ℝ) {K : ℝ}
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96/25) (hu : thirdAbsoluteMoment P < 37/20)
    (hc : c ∈ Icc (4097/10000) (167/400))
    (hE : |fourierRemainderE P n H| ≤ K+(1/4)*|H|) :
    conservationRemainder P n H c < K-3+(47/5)*thirdAbsoluteMoment P ∧
    conservationRemainder P n H c < K-2+(44/5)*thirdAbsoluteMoment P :=
  (hP.acquisition_signed_grid_estimates n H c hS hu hc hE).2

end BerryEsseen
