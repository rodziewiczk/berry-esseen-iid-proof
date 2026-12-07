module

public import BerryEsseen.Certificates.CompactKernelBounds
public import BerryEsseen.Certificates.FourierIntervalBounds

/-!
# Integer-polynomial upper bounds for the two Prawitz kernels

On the left of the frequency interval we majorize the cotangent by the ratio
of an upper Taylor bound for cosine and a lower Taylor bound for sine. On the
right we reflect the angle and bound the cotangent surplus instead. These
formulas need one integer square root per kernel bound and no transcendental
function evaluations. A final square comparison checks that square root.
-/

@[expose] public section
namespace BerryEsseen

def URat.compactMul (a b : URat) : URat := ⟨a.num * b.num, a.den * b.den⟩
def URat.compactAdd (a b : URat) : URat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def URat.compactCompl (a : URat) : URat := ⟨a.den - a.num, a.den⟩

/-- At `x=n/d`, the scaled denominator is the degree-seven lower Taylor
bound for `5040 d^6 sin(x)/x`. The two numerators use respectively a
degree-four upper bound for cosine and a degree-seven upper bound for
`sin(x) - x cos(x)`. -/
def compactTrigRatio (x : URat) (surplus : Bool) : Option URat :=
  let n := x.num
  let d := x.den
  let n2 := n*n
  let n4 := n2*n2
  let d2 := d*d
  let d4 := d2*d2
  let pos := 5040 * d4*d2 + 42 * n4*d2
  let neg := 840 * n2*d4 + n4*n2
  if Nat.ble (neg+1) pos then
    let den := pos-neg
    if surplus then
      if Nat.ble (28*n2*d2) (280*d4+n4) then
        some ⟨6*n*d*(280*d4+n4-28*n2*d2), den⟩ else none
    else
      if Nat.ble (12*n2*d2) (24*d4+n4) then
        some ⟨210*d*d2*(24*d4+n4-12*n2*d2), n*den⟩ else none
  else none

/-- The last inequality is the certificate for the upward-rounded norm.
Failure of the integer square-root approximation returns `none`. -/
def compactHypotUpper (a b : URat) : Option SInt :=
  let a' := a.num*b.den
  let b' := b.num*a.den
  let d := a.den*b.den
  let n := (a'*a'+b'*b')*prawitzGridScaleSq
  let d2 := d*d
  let u := isqrtNat (n/d2) + 1
  if Nat.ble 1 d && Nat.ble n (u*u*d2) then some ⟨false,u⟩ else none

/-- A checked upper approximation to the surplus at the angle `πq`. -/
def compactSurplusAt (q : URat) : Option URat :=
  let x := (URat.mk 31416 10000).compactMul q
  if x.ltVal ⟨31415,10000⟩ then compactTrigRatio x true else none

/-- Round π downward for the decreasing cotangent and upward for the
increasing cotangent surplus. -/
def compactFastKernelUpper (l : URat) : Option SInt := do
  if !(l.pos && l.ltVal ⟨1,1⟩) then none else
  let d := l.compactCompl
  if l.leVal ⟨1,2⟩ then
    let b ← compactTrigRatio ((URat.mk 31415 10000).compactMul l) false
    compactHypotUpper d ((d.compactMul b).compactAdd ⟨10000,31415⟩)
  else
    let b ← compactSurplusAt d
    compactHypotUpper d (d.compactMul b)

/-- Majorize the correction by pricing its positive factors at opposite
endpoints. The angle guard keeps the upper rational approximation below π. -/
def compactFastCorrectionUpper (l r : URat) : Option SInt := do
  if !(l.pos && r.ltVal ⟨1,1⟩) then none else
  let d := l.compactCompl
  let b ← compactSurplusAt r
  compactHypotUpper d (d.compactMul b)

private theorem compactTrigRatio_sound {q b : URat} {surplus : Bool}
    (hb : compactTrigRatio q surplus = some b)
    (hx : q.toReal ∈ Set.Ioo 0 Real.pi) :
    (if surplus then 1/q.toReal - Real.cos q.toReal/Real.sin q.toReal
      else Real.cos q.toReal/Real.sin q.toReal) ≤ b.toReal := by
  obtain ⟨n,d⟩ := q
  let x := (URat.mk n d).toReal
  have hx0 : 0 < x := hx.1
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hn : n ≠ 0 := by rintro rfl; simp [x, URat.toReal] at hx0
  have hd : d ≠ 0 := by rintro rfl; simp [x, URat.toReal] at hx0
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  let D := 5040*(d*d*(d*d))*(d*d)+42*(n*n*(n*n))*(d*d) -
    (840*(n*n)*(d*d*(d*d))+(n*n*(n*n))*(n*n))
  unfold compactTrigRatio at hb
  dsimp only at hb
  split at hb
  next hg =>
    have hg' := Nat.le_of_ble_eq_true hg
    have hdpos : 0 < D := by dsimp [D]; omega
    have hdpos' : (0:ℝ) < D := by exact_mod_cast hdpos
    have hden : (D:ℝ) = 5040*(d:ℝ)^6 -840*(n:ℝ)^2*d^4+42*(n:ℝ)^4*d^2-(n:ℝ)^6 := by
      dsimp [D]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsl : (n:ℝ)*D/(5040*(d:ℝ)^7) ≤ Real.sin x := by
      apply le_trans _ (septic_le_sin_of_nonneg hx0.le)
      apply le_of_eq
      dsimp [x, URat.toReal]; rw [hden]; field_simp; ring
    cases surplus with
    | true =>
      simp only [ite_true] at hb ⊢
      split at hb
      next hg2 =>
        cases Option.some.inj hb
        have h2 := Nat.le_of_ble_eq_true hg2
        let P := 280*(d*d*(d*d))+n*n*(n*n)-28*(n*n)*(d*d)
        have hp : (P:ℝ) = 280*(d:ℝ)^4 -28*(n:ℝ)^2*d^2+(n:ℝ)^4 := by
          dsimp [P]; rw [Nat.cast_sub h2]; push_cast; ring
        have hu : Real.sin x - x*Real.cos x ≤ (n:ℝ)^3*P/(840*(d:ℝ)^7) := by
          apply (sin_sub_mul_cos_le_septic hx0.le).trans
          apply le_of_eq; dsimp [x, URat.toReal]; rw [hp]; field_simp; ring
        change 1/x - Real.cos x / Real.sin x ≤ (URat.mk (6*n*d*P) D).toReal
        have hrew : 1/x-Real.cos x/Real.sin x=(Real.sin x-x*Real.cos x)/(x*Real.sin x) := by
          field_simp [hs.ne', hx0.ne']
        rw [hrew]
        apply (div_le_div₀ (by positivity) hu
          (mul_pos hx0 (show 0 < (n:ℝ)*D/(5040*(d:ℝ)^7) by positivity))
          (mul_le_mul_of_nonneg_left hsl hx0.le)).trans
        apply le_of_eq; dsimp [x, URat.toReal]; push_cast; field_simp; ring
      next => contradiction
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hb ⊢
      split at hb
      next hg2 =>
        cases Option.some.inj hb
        have h2 := Nat.le_of_ble_eq_true hg2
        let P := 24*(d*d*(d*d))+n*n*(n*n)-12*(n*n)*(d*d)
        have hp : (P:ℝ) = 24*(d:ℝ)^4-12*(n:ℝ)^2*d^2+(n:ℝ)^4 := by
          dsimp [P]; rw [Nat.cast_sub h2]; push_cast; ring
        have hu : Real.cos x ≤ P/(24*(d:ℝ)^4) := by
          apply (cos_le_one_sub_sq_div_two_add_pow4_div_24 x).trans
          apply le_of_eq; dsimp [x, URat.toReal]; rw [hp]; field_simp; ring
        change Real.cos x / Real.sin x ≤ (URat.mk (210*d*(d*d)*P) (n*D)).toReal
        apply (div_le_div₀ (by positivity) hu (by positivity) hsl).trans
        apply le_of_eq; unfold URat.toReal; push_cast; field_simp; ring
      next => contradiction
  next => contradiction

private theorem compactHypotUpper_sound {a b : URat} {u : SInt}
    (h : compactHypotUpper a b = some u) :
    Real.sqrt (a.toReal^2 + b.toReal^2) ≤ u.toReal := by
  unfold compactHypotUpper at h
  dsimp only at h
  split at h
  next hg =>
    rw [Bool.and_eq_true] at hg
    have hd := Nat.le_of_ble_eq_true hg.1
    have hbd : b.den ≠ 0 := by rintro hb; simp [hb] at hd
    have had : a.den ≠ 0 := by rintro ha; simp [ha] at hd
    have hb' : (b.den:ℝ) ≠ 0 := by exact_mod_cast hbd
    have ha' : (a.den:ℝ) ≠ 0 := by exact_mod_cast had
    obtain rfl := Option.some.inj h
    generalize isqrtNat _ + 1 = v at *
    have hsq := Nat.le_of_ble_eq_true hg.2
    unfold prawitzGridScaleSq at hsq
    have hr : (((a.num:ℝ)*b.den)^2+((b.num:ℝ)*a.den)^2)*(prawitzGridScale:ℝ)^2 ≤
        (v:ℝ)^2*((a.den:ℝ)*b.den)^2 := by
      simp only [pow_two]; exact_mod_cast hsq
    have he : (SInt.mk false v).toReal = (v:ℝ)/prawitzGridScale := by
      simp [SInt.toReal, SInt.toInt]
    rw [he, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    unfold URat.toReal
    calc
      _ = (((a.num:ℝ)*b.den)^2+((b.num:ℝ)*a.den)^2)/((a.den:ℝ)*b.den)^2 := by
        field_simp
      _ ≤ (v:ℝ)^2/(prawitzGridScale:ℝ)^2 :=
        (div_le_div_iff₀ (by positivity) (sq_pos_of_pos prawitzGridScale_pos)).mpr hr
      _ = _ := (div_pow ..).symm
  next => contradiction

private theorem real_compactMul (a b : URat) :
    (a.compactMul b).toReal = a.toReal*b.toReal := by
  unfold URat.compactMul URat.toReal; push_cast; ring

private theorem real_compactAdd {a b : URat} (ha : a.den ≠ 0) (hb : b.den ≠ 0) :
    (a.compactAdd b).toReal = a.toReal+b.toReal := by
  unfold URat.compactAdd URat.toReal; push_cast
  have ha' : (a.den:ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b.den:ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp

private theorem real_compactCompl {q : URat} (hq : q.ltVal ⟨1,1⟩ = true) :
    q.compactCompl.toReal = 1-q.toReal := by
  have h := Nat.le_of_ble_eq_true hq
  change q.num*1+1 ≤ 1*q.den at h
  simp only [Nat.mul_one, Nat.one_mul] at h
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast (show q.den ≠ 0 by omega)
  unfold URat.compactCompl URat.toReal
  rw [Nat.cast_sub (by omega)]
  field_simp

private theorem compactTrigRatio_den {q b : URat} {mode : Bool}
    (h : compactTrigRatio q mode = some b) (hq : 0 < q.toReal) : b.den ≠ 0 := by
  unfold compactTrigRatio at h
  dsimp only at h
  have hn : q.num ≠ 0 := by intro he; simp [URat.toReal,he] at hq
  split at h
  next hg =>
    have hh := Nat.le_of_ble_eq_true hg
    have hden := Nat.sub_pos_of_lt (Nat.lt_of_succ_le hh)
    split at h <;> split at h
    · cases Option.some.inj h; exact hden.ne'
    · contradiction
    · cases Option.some.inj h; exact mul_ne_zero hn hden.ne'
    · contradiction
  next => contradiction

private theorem compactValid_of_pos {q : URat} (h : 0 < q.toReal) : q.valid = true := by
  have hq : q.den ≠ 0 := by intro hq; simp [URat.toReal,hq] at h
  exact Nat.ble_eq_true_of_le (Nat.pos_of_ne_zero hq)

private theorem compactPiLo : (URat.mk 31415 10000).toReal < Real.pi := by
  convert Real.pi_gt_d4 using 1; norm_num [URat.toReal]
private theorem compactPiHi : Real.pi < (URat.mk 31416 10000).toReal := by
  convert Real.pi_lt_d4 using 1; norm_num [URat.toReal]
private theorem compactAngleMem {t : ℝ} (h : t ∈ Set.Ioo 0 1) :
    Real.pi*t ∈ Set.Ioo 0 Real.pi :=
  ⟨mul_pos Real.pi_pos h.1, by simpa using mul_lt_mul_of_pos_left h.2 Real.pi_pos⟩

private theorem compactSurplusAt_sound {q b : URat}
    (h : compactSurplusAt q = some b) (hq : q.toReal ∈ Set.Ioo 0 1) :
    1/(Real.pi*q.toReal) - Real.cos (Real.pi*q.toReal)/Real.sin (Real.pi*q.toReal) ≤ b.toReal := by
  unfold compactSurplusAt at h
  dsimp only at h
  split at h
  next hg =>
    let x := (URat.mk 31416 10000).compactMul q
    have he : Real.pi*q.toReal ≤ x.toReal := by
      rw [show x.toReal = _ from real_compactMul _ _]
      exact mul_le_mul_of_nonneg_right compactPiHi.le hq.1.le
    have hx0 := (compactAngleMem hq).1.trans_le he
    have hx1 := URat.toReal_lt_of_ltVal (compactValid_of_pos hx0) (by decide) hg
    have hx : x.toReal ∈ Set.Ioo 0 Real.pi := ⟨hx0,hx1.trans compactPiLo⟩
    exact (monotoneOn_prawitzCotSurplus (compactAngleMem hq) hx he).trans (compactTrigRatio_sound h hx)
  next => contradiction

private theorem compactLowCot_sound {q b : URat}
    (h : compactTrigRatio ((URat.mk 31415 10000).compactMul q) false = some b)
    (hq : q.toReal ∈ Set.Ioo 0 1) :
    Real.cos (Real.pi*q.toReal)/Real.sin (Real.pi*q.toReal) ≤ b.toReal := by
  let x := (URat.mk 31415 10000).compactMul q
  have hlo : 0 < (URat.mk 31415 10000).toReal := by norm_num [URat.toReal]
  have he : x.toReal ≤ Real.pi*q.toReal := by
    rw [show x.toReal = _ from real_compactMul _ _]
    exact mul_le_mul_of_nonneg_right compactPiLo.le hq.1.le
  have hx0 : 0 < x.toReal := by
    rw [show x.toReal = _ from real_compactMul _ _]; exact mul_pos hlo hq.1
  have hx : x.toReal ∈ Set.Ioo 0 Real.pi := ⟨hx0, he.trans_lt (compactAngleMem hq).2⟩
  apply le_trans _ (compactTrigRatio_sound h hx)
  change Real.cos (Real.pi*q.toReal)/Real.sin (Real.pi*q.toReal) ≤ Real.cos x.toReal/Real.sin x.toReal
  have hm := monotoneOn_prawitzCotSurplus hx (compactAngleMem hq) he
  dsimp only at hm
  linarith [one_div_le_one_div_of_le hx0 he]

private theorem compactFactorHypot {d : ℝ} (hd : 0 ≤ d) (b : ℝ) :
    Real.sqrt (d^2+(d*b)^2) = d*Real.sqrt (1+b^2) := by
  rw [show d^2+(d*b)^2 = d^2*(1+b^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg hd]

theorem compactFastKernelUpper_sound {l : URat} {u : SInt} {t : ℝ}
    (h : compactFastKernelUpper l = some u) (hlt : l.toReal ≤ t) (ht1 : t < 1) :
    ‖prawitzKernelK2 t‖ ≤ u.toReal := by
  unfold compactFastKernelUpper at h
  split at h
  next => contradiction
  next hg =>
    have hg' : l.pos = true ∧ l.ltVal ⟨1,1⟩ = true := by simpa using hg
    have hl : l.toReal ∈ Set.Ioo 0 1 := ⟨URat.toReal_pos_of_pos hg'.1,hlt.trans_lt ht1⟩
    have hd := real_compactCompl hg'.2
    have hd0 : 0 < 1-l.toReal := sub_pos.mpr hl.2
    have hdval : l.compactCompl.toReal ∈ Set.Ioo 0 1 := by rw [hd]; exact ⟨hd0, by linarith [hl.1]⟩
    apply (antitoneOn_norm_prawitzKernelK2 hl ⟨hl.1.trans_le hlt,ht1⟩ hlt).trans
    change ‖prawitzKernelK2 l.toReal‖ ≤ u.toReal
    dsimp only at h
    split at h
    next =>
      cases hb : compactTrigRatio ((URat.mk 31415 10000).compactMul l) false with
      | none => simp [hb] at h
      | some b =>
        rw [hb] at h
        change compactHypotUpper _ _ = some u at h
        have hu := compactHypotUpper_sound h
        have harg : 0 < ((URat.mk 31415 10000).compactMul l).toReal := by
          rw [real_compactMul]; exact mul_pos (by norm_num [URat.toReal]) hl.1
        have hden := compactTrigRatio_den hb harg
        have hdd : l.compactCompl.den ≠ 0 :=
          Nat.ne_of_gt (Nat.le_of_ble_eq_true (compactValid_of_pos hdval.1))
        rw [real_compactAdd (mul_ne_zero hdd hden) (by decide),real_compactMul,hd] at hu
        apply le_trans _ hu
        rw [Complex.norm_eq_sqrt_sq_add_sq,prawitzKernelK2_re]
        apply Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀
          (prawitzKernelK2_im_bounds_of_mem_Ioo hl).1 ?_ 2) _)
        rw [prawitzKernelK2_im]
        unfold prawitzCotReal
        apply add_le_add (mul_le_mul_of_nonneg_left (compactLowCot_sound hb hl) hd0.le)
        have hpi : 0 < (URat.mk 31415 10000).toReal := by norm_num [URat.toReal]
        apply (one_div_le_one_div_of_le hpi compactPiLo.le).trans_eq
        norm_num [URat.toReal]
    next =>
      cases hb : compactSurplusAt l.compactCompl with
      | none => simp [hb] at h
      | some b =>
        rw [hb] at h
        change compactHypotUpper _ _ = some u at h
        have hu := compactHypotUpper_sound h
        rw [real_compactMul,hd,compactFactorHypot hd0.le] at hu
        apply le_trans _ hu
        rw [norm_prawitzKernelK2_eq_of_ne_one hl.2.ne,abs_of_pos hd0]
        have hs := compactSurplusAt_sound hb hdval
        rw [hd] at hs
        apply mul_le_mul_of_nonneg_left _ hd0.le
        apply Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ _ hs 2) 1)
        exact cotSurplus_nonneg_of_mem_Ioo (compactAngleMem ⟨hd0,by linarith [hl.1]⟩)

theorem compactFastCorrectionUpper_sound {l r : URat} {u : SInt} {t : ℝ}
    (h : compactFastCorrectionUpper l r = some u) (hlt : l.toReal ≤ t) (htr : t ≤ r.toReal) :
    ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ u.toReal := by
  unfold compactFastCorrectionUpper at h
  split at h
  next => contradiction
  next hg =>
    have hg' : l.pos = true ∧ r.ltVal ⟨1,1⟩ = true := by simpa using hg
    have h0 := (URat.toReal_pos_of_pos hg'.1).trans_le hlt
    have hr1 : r.toReal < 1 := by
      simpa [URat.toReal] using URat.toReal_lt_of_ltVal (URat.valid_of_ltVal_one hg'.2) (by decide) hg'.2
    have hl1 := hlt.trans_lt (htr.trans_lt hr1)
    have hdl := Nat.le_of_ble_eq_true (URat.valid_of_pos hg'.1)
    have hld : (0:ℝ)<l.den := by exact_mod_cast hdl
    have hle : l.num < l.den := by
      have h := (div_lt_one hld).mp hl1; exact_mod_cast h
    have hll : l.ltVal ⟨1,1⟩ = true := by
      apply Nat.ble_eq_true_of_le
      change l.num*1+1 ≤ 1*l.den
      simpa using hle
    cases hb : compactSurplusAt r with
    | none => simp [hb] at h
    | some b =>
      rw [hb] at h
      change compactHypotUpper _ _ = some u at h
      have hu := compactHypotUpper_sound h
      rw [real_compactMul,real_compactCompl hll,compactFactorHypot (sub_nonneg.mpr hl1.le)] at hu
      exact (norm_prawitzKernelK2_correction_le_endpoints hlt htr h0 hr1
        (compactSurplusAt_sound hb ⟨h0.trans_le htr,hr1⟩)).trans hu

end BerryEsseen
