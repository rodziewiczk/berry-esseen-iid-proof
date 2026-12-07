module

public import BerryEsseen.Certificates.FourierIntervalBounds

/-! # Signed fourth-order remainder on the stationary binomial band

The same polynomial is evaluated on reals and on outward-rounded intervals.
Scaling the residual by the fourth power of the inverse square root *before*
enclosing it avoids subtracting two nearly equal CDFs. A panel has width
1/32 in the Gaussian integration variable. -/

@[expose] public section
namespace BerryEsseen.StationaryPanels
open Set

class NatDivide (A : Type) where
  divNat : A → ℕ → A

local notation:71 a " /ₙ " b:72 => NatDivide.divNat a b
noncomputable instance realNatDivide : NatDivide ℝ := ⟨fun a n => a/(n:ℝ)⟩
local instance : NatDivide DInterval := ⟨DInterval.divNat⟩
local instance : Add DInterval := ⟨DInterval.add⟩
local instance : Mul DInterval := ⟨DInterval.mul⟩
local instance : Sub DInterval := ⟨DInterval.sub⟩
local instance : Neg DInterval := ⟨DInterval.neg⟩
local instance : Pow DInterval ℕ := ⟨DInterval.pow⟩
local instance : OfNat DInterval 1 := ⟨DInterval.ofNat 1⟩

structure Coefficients (A : Type) where
  a₁ : A
  a₃ : A
  b₂ : A
  b₄ : A
  c₃ : A
  c₅ : A
  r₄ : A
  r₅ : A
  r₆ : A

section arith
variable {A : Type} [Add A] [Mul A] [Sub A] [Neg A] [Pow A ℕ] [OfNat A 1] [NatDivide A]

/-- The two independent sixth logarithmic remainders, divided by the
sixth power of their respective arguments, are e₁ and e₂. -/
def coefficients (p d s t e₁ e₂ : A) : Coefficients A :=
  let q := 1-p
  let x := q*s
  let z := p*s
  ⟨(p+d)*s, (1-(p+p))*s /ₙ 3,
    (p^2+d*((p+p)-1))*s^2 /ₙ 2, -((p^3+q^3)*s^2 /ₙ 4),
    (d*q^3+(1+d)*p^3)*s^3 /ₙ 3, ((1-(p+p))*(p^2+q^2))*s^3 /ₙ 5,
    ((-d)*x^4+(1+d)*z^4) /ₙ 4, (d*x^5+(1+d)*z^5) /ₙ 5,
    e₁*(p+t^2*d)*x^6+e₂*(q-t^2*(1+d))*z^6⟩

def aTerm (c : Coefficients A) (u : A) := c.a₁*u+c.a₃*u^3
def bTerm (c : Coefficients A) (u : A) := c.b₂*u^2+c.b₄*u^4
def cTerm (c : Coefficients A) (u : A) := c.c₃*u^3+c.c₅*u^5
def rTerm (c : Coefficients A) (t u : A) := c.r₄*u^4+c.r₅*(t*u)*u^4+c.r₆*u^6

/-- g encloses the Gaussian factor and h bounds that factor times
the exponential Taylor remainder multiplier. -/
def residual (c : Coefficients A) (t u g h : A) : A :=
  let a := aTerm c u
  let b := bTerm c u
  let v := cTerm c u
  let r := rTerm c t u
  let z := b+t*v+t^2*r
  g*(r+a*(v+t*r)+z^2 /ₙ 2+a^2*z /ₙ 2+t*a*z^2 /ₙ 2+t^2*z^3 /ₙ 6)+
    h*(a+t*z)^4 /ₙ 24

end arith

/-- A real number together with its outward enclosure. The two projections of
each arithmetic operation reproduce the real and interval programs. -/
structure Enclosed where
  val : ℝ
  box : DInterval
  ok : box.mem val

noncomputable local instance : Add Enclosed := ⟨fun a b => ⟨_,_,DInterval.mem_add a.ok b.ok⟩⟩
noncomputable local instance : Sub Enclosed := ⟨fun a b => ⟨_,_,DInterval.mem_sub a.ok b.ok⟩⟩
noncomputable local instance : Neg Enclosed := ⟨fun a => ⟨_,_,DInterval.mem_neg a.ok⟩⟩
noncomputable local instance : Mul Enclosed := ⟨fun a b => ⟨_,_,DInterval.mem_mul a.ok b.ok⟩⟩
noncomputable local instance : Pow Enclosed ℕ := ⟨fun a k => ⟨_,_,DInterval.mem_pow a.ok k⟩⟩
noncomputable local instance : OfNat Enclosed 1 := ⟨⟨_,_,DInterval.mem_ofNat 1⟩⟩
noncomputable local instance : NatDivide Enclosed := ⟨fun a n =>
  match n with
  | 0 => ⟨0,DInterval.zero,DInterval.mem_zero⟩
  | k+1 => ⟨_,_,DInterval.mem_divNat a.ok (Nat.succ_le_succ (Nat.zero_le k))⟩⟩

private theorem val_add (x y : Enclosed) : (x+y).val = x.val+y.val := rfl
private theorem val_sub (x y : Enclosed) : (x-y).val = x.val-y.val := rfl
private theorem val_mul (x y : Enclosed) : (x*y).val = x.val*y.val := rfl
private theorem val_neg (x : Enclosed) : (-x).val = -x.val := rfl
private theorem val_pow (x : Enclosed) (k : ℕ) : (x^k).val = x.val^k := rfl
private theorem val_one : (1:Enclosed).val = 1 := by change (↑(1:ℕ):ℝ)=1; norm_num
private theorem val_div (x : Enclosed) (k : ℕ) : (x /ₙ k).val = x.val/(k:ℝ) := by
  cases k with
  | zero => simp [NatDivide.divNat]
  | succ k => rfl

def band (lo hi den : ℕ) : DInterval := DInterval.hullURat ⟨lo,den⟩ ⟨hi,den⟩

theorem band_mem {lo hi den : ℕ} (hd : 0 < den) {x : ℝ}
    (hx : x ∈ Icc ((lo:ℝ)/den) ((hi:ℝ)/den)) : (band lo hi den).mem x := by
  apply DInterval.mem_hullURat _ _ hx <;> simpa [URat.valid] using (show 1 ≤ den by omega)

def pBox (inner : Bool) := if inner then band 416 422 1000 else band 408 430 1000
def dBox := -(band 238 445 1000)
def sBox := band 2018 2036 1000
def tBox := band 0 1 100
def logBox := -(band 5 9 36)
theorem dBox_mem {d : ℝ} (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) : dBox.mem d := by
  change (band 238 445 1000).neg.mem d
  simpa only [neg_neg] using DInterval.mem_neg (band_mem (lo:=238) (hi:=445) (den:=1000)
    (by decide) (x := -d) ⟨by linarith only [hd.2],by linarith only [hd.1]⟩)

theorem logBox_mem {z : ℝ} (hz : z ∈ Icc (-1/4:ℝ) (-5/36)) : logBox.mem z := by
  change (band 5 9 36).neg.mem z
  simpa only [neg_neg] using DInterval.mem_neg (band_mem (lo:=5) (hi:=9) (den:=36)
    (by decide) (x := -z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩)

def panel (i : ℕ) := band i (i+1) 32

/-- Scaling by 128 puts the argument on the interval used by the exponential
checker. The fallback [0,1] is valid for every nonnegative argument. -/
def expNeg (x : DInterval) : DInterval :=
  match (x /ₙ 128).expNegUnitChecked with
  | some v => v^128
  | none => band 0 1 1

theorem expNeg_mem {x : ℝ} {X : DInterval} (hx : X.mem x) (hn : 0 ≤ x) :
    (expNeg X).mem (Real.exp (-x)) := by
  unfold expNeg
  split
  next v hit =>
    have h := DInterval.mem_pow (DInterval.mem_expNegUnitChecked hit
      (DInterval.mem_divNat hx (by decide : 1 ≤ 128))) 128
    convert h using 1
    rw [← Real.exp_nat_mul]; congr 1; ring
  next =>
    apply band_mem (by decide)
    simpa using And.intro (Real.exp_pos (-x)).le (Real.exp_le_one_iff.mpr (by linarith : -x ≤ 0))

/-- Parameter bounds held fixed over the Gaussian integration panels. -/
structure ParameterBox where
  prob : DInterval
  phase : DInterval
  invRoot : DInterval
  refinedLog : Bool := false

def coarseBox (inner : Bool) : ParameterBox := ⟨pBox inner,dBox,tBox,false⟩

/-- In the lowest range the log remainder coefficient is −1/6 + η z.
Its displacement has opposite signs at the two logarithm arguments. -/
def logRanges (B : ParameterBox) (u : DInterval) : DInterval × DInterval :=
  if B.refinedLog then
    let base := (band 1 1 6).neg
    let eta := band 12 20 105
    (base.add (eta.mul (((((DInterval.ofNat 1).sub B.prob).mul sBox).mul u).mul B.invRoot)),
     base.sub (eta.mul (((B.prob.mul sBox).mul u).mul B.invRoot)))
  else (logBox,logBox)

theorem refined_log_mem {B : ParameterBox} (mode : B.refinedLog = true)
    {p s u t a b : ℝ} {U : DInterval} (hp : B.prob.mem p) (hs : sBox.mem s)
    (hu : U.mem u) (ht : B.invRoot.mem t)
    (ha : a ∈ Icc (4/35:ℝ) (4/21)) (hb : b ∈ Icc (4/35:ℝ) (4/21)) :
    (logRanges B U).1.mem (-1/6+a*((1-p)*s*u*t)) ∧
    (logRanges B U).2.mem (-1/6+b*(-(p*s*u*t))) := by
  have base := DInterval.mem_neg (band_mem (lo:=1) (hi:=1) (den:=6) (by decide)
    (x:=1/6) (by norm_num [Set.mem_Icc]))
  have eta {y : ℝ} (hy : y ∈ Icc (4/35:ℝ) (4/21)) : (band 12 20 105).mem y :=
    band_mem (by decide) ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have q := DInterval.mem_sub (DInterval.mem_ofNat 1) hp
  have x := DInterval.mem_mul (DInterval.mem_mul (DInterval.mem_mul q hs) hu) ht
  have z := DInterval.mem_mul (DInterval.mem_mul (DInterval.mem_mul hp hs) hu) ht
  simp only [logRanges,mode,ite_true]
  constructor
  · simpa only [Nat.cast_one,neg_div] using DInterval.mem_add base (DInterval.mem_mul (eta ha) x)
  · simpa only [Nat.cast_one,neg_div,mul_neg,sub_eq_add_neg] using
      DInterval.mem_sub base (DInterval.mem_mul (eta hb) z)

/-- Upper price for one integration interval and one parameter box. The
Gaussian factors are common to both the coarse and fine subdivisions. -/
def residualUpper (P D S T E₁ E₂ U : DInterval) : ℤ :=
  let g := expNeg (U^2 /ₙ 2)
  let h := (band 51 51 50)*expNeg ((band 11 11 25)*U^2)
  (residual (coefficients P D S T E₁ E₂) T U g h).hi.toInt

theorem residualUpper_sound {P D S T E₁ E₂ U : DInterval} {p d s t e₁ e₂ u : ℝ}
    (hp : P.mem p) (hd : D.mem d) (hs : S.mem s) (ht : T.mem t)
    (h₁ : E₁.mem e₁) (h₂ : E₂.mem e₂) (hu : U.mem u) :
    residual (coefficients p d s t e₁ e₂) t u (Real.exp (-u^2/2))
      (51/50*Real.exp (-(11/25)*u^2)) ≤ (residualUpper P D S T E₁ E₂ U:ℝ)/prawitzGridScale := by
  have ug := DInterval.mem_pow hu 2
  have g := expNeg_mem (DInterval.mem_divNat ug (by decide : 1 ≤ 2)) (by positivity)
  have a : (band 11 11 25).mem (11/25:ℝ) := band_mem (by decide) ⟨le_rfl,le_rfl⟩
  have b : (band 51 51 50).mem (51/50:ℝ) := band_mem (by decide) ⟨le_rfl,le_rfl⟩
  have h := DInterval.mem_mul b (expNeg_mem (DInterval.mem_mul a ug) (by positivity))
  let C := coefficients (⟨_,_,hp⟩ : Enclosed) ⟨_,_,hd⟩ ⟨_,_,hs⟩ ⟨_,_,ht⟩ ⟨_,_,h₁⟩ ⟨_,_,h₂⟩
  let V := residual C ⟨_,_,ht⟩ ⟨_,_,hu⟩ ⟨_,_,g⟩ ⟨_,_,h⟩
  simp only [neg_div,neg_mul]
  have val : V.val = residual (coefficients p d s t e₁ e₂) t u
      (Real.exp (-(u^2/2))) (51/50*Real.exp (-(11/25*u^2))) := by
    simp only [V,C,residual,aTerm,bTerm,cTerm,rTerm,coefficients,val_add,val_sub,val_mul,
      val_neg,val_pow,val_one,val_div, Nat.cast_ofNat]
    rfl
  rw [← val]
  exact V.ok.2

/-- Nonnegative panel prices allow stopping partway across a panel. -/
def residualPrice (P D S T E₁ E₂ U : DInterval) : ℕ :=
  (residualUpper P D S T E₁ E₂ U).toNat

theorem residualPrice_sound {P D S T E₁ E₂ U : DInterval} {p d s t e₁ e₂ u : ℝ}
    (hp : P.mem p) (hd : D.mem d) (hs : S.mem s) (ht : T.mem t)
    (h₁ : E₁.mem e₁) (h₂ : E₂.mem e₂) (hu : U.mem u) :
    residual (coefficients p d s t e₁ e₂) t u (Real.exp (-u^2/2))
      (51/50*Real.exp (-(11/25)*u^2)) ≤ (residualPrice P D S T E₁ E₂ U:ℝ)/prawitzGridScale := by
  apply (residualUpper_sound hp hd hs ht h₁ h₂ hu).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Int.self_le_toNat _

def panelPrice (B : ParameterBox) (i : ℕ) : ℕ :=
  let U := panel i
  let es := logRanges B U
  residualPrice B.prob B.phase sBox B.invRoot es.1 es.2 U

theorem panelPrice_sound (B : ParameterBox) (i : ℕ) {p d s t e₁ e₂ u : ℝ}
    (hp : B.prob.mem p) (hd : B.phase.mem d) (hs : sBox.mem s) (ht : B.invRoot.mem t)
    (h₁ : (logRanges B (panel i)).1.mem e₁) (h₂ : (logRanges B (panel i)).2.mem e₂) (hu : (panel i).mem u) :
    residual (coefficients p d s t e₁ e₂) t u (Real.exp (-u^2/2))
      (51/50*Real.exp (-(11/25)*u^2)) ≤ (panelPrice B i:ℝ)/prawitzGridScale := by
  exact residualPrice_sound hp hd hs ht h₁ h₂ hu

def panelTotal (B : ParameterBox) : ℕ → ℕ
  | 0 => 0
  | i+1 => panelTotal B i + panelPrice B i

def price (inner : Bool) := panelPrice (coarseBox inner)
def total (inner : Bool) := panelTotal (coarseBox inner)

theorem price_sound (inner : Bool) (i : ℕ) {p d s t e₁ e₂ u : ℝ}
    (hp : (pBox inner).mem p) (hd : dBox.mem d) (hs : sBox.mem s) (ht : tBox.mem t)
    (h₁ : logBox.mem e₁) (h₂ : logBox.mem e₂) (hu : (panel i).mem u) :
    residual (coefficients p d s t e₁ e₂) t u (Real.exp (-u^2/2))
      (51/50*Real.exp (-(11/25)*u^2)) ≤ (price inner i:ℝ)/prawitzGridScale :=
  panelPrice_sound (coarseBox inner) i hp hd hs ht h₁ h₂ hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem total_le (inner : Bool) :
    10 * total inner 480 ≤ (if inner then 54 else 80) * 32 * prawitzGridScale := by
  cases inner <;> decide +kernel

/-- At 4,900 the outer region still takes one price. Near the maximum of the
leading coefficient we halve the probability interval and split the phase
into four pieces. The last phase interval extends to −0.446. -/
def wideBox : ParameterBox := ⟨pBox false,dBox,band 0 1 70,false⟩

def narrowBox (j : Fin 2) (k : Fin 4) : ParameterBox :=
  ⟨band (416+3*j.val) (416+3*(j.val+1)) 1000,
   -(band (238+52*k.val) (238+52*(k.val+1)) 1000), band 0 1 70,false⟩

theorem grid_cover (a step den : ℕ) (hd : 0 < den) (m : ℕ) {x : ℝ}
    (lo : (a:ℝ)/den ≤ x) (hi : x ≤ ((a+step*(m+1):ℕ):ℝ)/den) :
    ∃ i : Fin (m+1), (band (a+step*i.val) (a+step*(i.val+1)) den).mem x := by
  induction m with
  | zero =>
    exact ⟨0,band_mem hd ⟨by simpa using lo,hi⟩⟩
  | succ m ih =>
    by_cases left : x ≤ ((a+step*(m+1):ℕ):ℝ)/den
    · obtain ⟨i,h⟩ := ih left
      exact ⟨⟨i.val,by omega⟩,h⟩
    · exact ⟨⟨m+1,by omega⟩,band_mem hd ⟨(lt_of_not_ge left).le,hi⟩⟩

theorem narrowBox_cover {p d : ℝ} (hp : p ∈ Icc (416/1000:ℝ) (422/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    ∃ j : Fin 2, ∃ k : Fin 4, (narrowBox j k).prob.mem p ∧ (narrowBox j k).phase.mem d := by
  obtain ⟨j,pj⟩ := grid_cover 416 3 1000 (by decide) 1 hp.1 (by norm_num; linarith only [hp.2])
  obtain ⟨k,dk⟩ := grid_cover 238 52 1000 (by decide) 3 (x := -d)
    (by norm_num; linarith only [hd.2]) (by norm_num; linarith only [hd.1])
  refine ⟨j,k,pj,?_⟩
  change (band _ _ _).neg.mem d
  simpa only [neg_neg] using DInterval.mem_neg dk

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wide_total_le : 10*panelTotal wideBox 352 ≤ 80*32*prawitzGridScale := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem narrow_total_le (j : Fin 2) (k : Fin 4) :
    10*panelTotal (narrowBox j k) 352 ≤ 36*32*prawitzGridScale := by
  fin_cases j <;> fin_cases k <;> decide +kernel

end BerryEsseen.StationaryPanels
