module

public import BerryEsseen.Certificates.FiniteCountFastCerts

/-!
# Leaf-Level Joint Common-Inward Moment Extension (`FiniteCountJointExt`)

Formalizes the leaf-level joint common-inward quadratic exclusion (`EMPTY_JOINT_INWARD_MOMENT`,
manuscript equation `j:finite:common-inward`) built on `common_inward_rho_lower_bound`:

On any `Box5Shift` cell `[pL, pU] × [lamL, lamU] × [alL, alU] × ...`:
1. Bounds `δ ≥ negNormInward P (-g.left) + posNormInward P g.right` from both `hyp.inward_affine`
   and `hyp.inward_budget` using `lamL ≤ n * s`;
2. Bounds `B* = 3 p (1 - α) + 3 (1 - p) α - δ max α (1 - α)` from below across all `(p, α)` in
   `[pL, pU] × [alL, alU]` via concavity in `α` and affinity in `p` at the four corners;
3. Bounds `H* = ((1 - α) / √(1 - p) + α / √p)^2` from below across `[pL, pU] × [alL, alU]`;
4. Bounds `ρ (v + s)^{3/2} ≤ R * (vh √vh + (3/2) √vh * s + (3 / (8 √vh)) * s^2)`;
5. Certifies `min_{s ∈ [lamL / n, lamU / n]} (c0 + c1 * s + c2 * s^2) > 0`, refuting `Box5Shift.mem`.

Wraps pure `SlimCountTree` subtrees directly via `.slim t` so `FiniteCountFast.checkSlimSubtreeFast`
runs unchanged at full C++ kernel speed.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

namespace FiniteCountJoint

open FiniteCountFast

@[inline] def ptJ (s : SInt) : DInterval := ⟨s, s⟩

private theorem ptJ_mem (s : SInt) : (ptJ s).mem s.toReal := ⟨le_rfl, le_rfl⟩

/-- Evaluates a guaranteed lower `SInt` bound on `c0 + c1 * s + c2 * s^2` at `s = sS.toReal`. -/
def evalQuadPtLo (c0 c1 c2 sS : SInt) : SInt :=
  let sPt := ptJ sS
  let t1 := DInterval.mul (ptJ c1) sPt
  let t2 := DInterval.mul (ptJ c2) (DInterval.sq sPt)
  (DInterval.add (ptJ c0) (DInterval.add t1 t2)).lo

/-- Evaluates a guaranteed lower `SInt` bound on `3 p (1 - a) + 3 (1 - p) a - d * max a (1 - a)`
at corner `(pS.toReal, aS.toReal)`. -/
def evalJointBCornerLo (oneI : DInterval) (dHi pS aS : SInt) : SInt :=
  let omaI := DInterval.sub oneI (ptJ aS)
  let ompI := DInterval.sub oneI (ptJ pS)
  let t1 := DInterval.mulNat 3 (DInterval.mul (ptJ pS) omaI)
  let t2 := DInterval.mulNat 3 (DInterval.mul ompI (ptJ aS))
  let mxI : DInterval := ⟨SInt.max aS omaI.lo, SInt.max aS omaI.hi⟩
  (DInterval.sub (DInterval.add t1 t2) (DInterval.mul (ptJ dHi) mxI)).lo

/-- Computes `(vlLo, vhHi)` bounding `p * (1 - p)` across `p ∈ [pL, pU]`. -/
def probVarBoundsJ (pL pU : URat) : SInt × SInt :=
  let one := DInterval.ofNat 1
  let qtr := DInterval.ofURat ⟨1, 4⟩
  let plI := DInterval.ofURat pL
  let puI := DInterval.ofURat pU
  let vLeft := DInterval.mul plI (DInterval.sub one plI)
  let vRight := DInterval.mul puI (DInterval.sub one puI)
  let vlLo := SInt.min vLeft.lo vRight.lo
  let vhHi :=
    if URat.leVal pL ⟨1, 2⟩ && URat.leVal ⟨1, 2⟩ pU then qtr.hi
    else SInt.min qtr.hi (SInt.max vLeft.hi vRight.hi)
  (vlLo, vhHi)

/-- Parameter-free `DInterval` verifier for `EMPTY_JOINT_INWARD_MOMENT` on `(spec, b)`. -/
def checkJointInwardLeaf (spec : FiniteCountSpec) (b : Box5Shift) : Bool :=
  if !(spec.valid && Nat.ble 2 spec.n &&
       b.pL.pos && b.pU.valid && URat.leVal b.pL b.pU && URat.leVal b.pU ⟨99, 100⟩ &&
       b.lamL.valid && b.lamU.valid && URat.leVal b.lamL b.lamU &&
       b.alL.valid && b.alU.valid && URat.leVal b.alL b.alU && URat.leVal b.alU ⟨1, 1⟩) then false
  else
    let oneI := DInterval.ofNat 1
    let plI := DInterval.ofURat b.pL
    let puI := DInterval.ofURat b.pU
    let loI := DInterval.ofURat b.lamL
    let hiI := DInterval.ofURat b.lamU
    let alI := DInterval.ofURat b.alL
    let ahI := DInterval.ofURat b.alU
    let lamMaxI := DInterval.ofURat spec.lamMax
    let d0I := DInterval.ofURat spec.d0
    let dCapI := DInterval.ofURat spec.dCap
    let bChI := DInterval.ofURat spec.bCharge
    let gChI := DInterval.ofURat spec.gCharge
    let hChI := DInterval.ofURat spec.hCharge
    let rhoHiI := DInterval.ofURat spec.rhoHi
    let ompHi := (DInterval.sub oneI (ptJ plI.lo)).hi
    if !(plI.posGuard && (DInterval.sub oneI (ptJ puI.hi)).posGuard &&
         SInt.ble SInt.zero loI.lo && SInt.ble loI.lo hiI.hi &&
         SInt.ble SInt.zero alI.lo && SInt.ble alI.lo ahI.hi &&
         lamMaxI.posGuard && (ptJ lamMaxI.hi).posGuard && gChI.posGuard &&
         SInt.ble SInt.zero hChI.lo && SInt.ble SInt.zero rhoHiI.hi &&
         (ptJ ompHi).posGuard && (ptJ puI.hi).posGuard) then false
    else
      let d1Hi := (DInterval.mul d0I
        (DInterval.sub oneI (DInterval.divPos (ptJ loI.lo) (ptJ lamMaxI.hi)))).hi
      let num2Hi := (DInterval.sub (DInterval.sub (ptJ dCapI.hi) (ptJ bChI.lo))
        (DInterval.mul (ptJ hChI.lo) (ptJ loI.lo))).hi
      let d2Hi := (DInterval.divPos (ptJ (SInt.maxZero num2Hi)) gChI).hi
      let dHi := SInt.min d1Hi d2Hi
      if !(ptJ dHi).posGuard then false
      else
        let (vlLo, vhHi) := probVarBoundsJ b.pL b.pU
        if !(SInt.blt SInt.zero vlLo && (ptJ vhHi).posGuard) then false
        else
          match DInterval.sqrtCheckedPos (ptJ ompHi),
                DInterval.sqrtCheckedPos (ptJ puI.hi),
                DInterval.sqrtCheckedPos (ptJ vhHi) with
          | some sqOmp, some sqPu, some sqVh =>
            if !((ptJ sqOmp.hi).posGuard && (ptJ sqPu.hi).posGuard && (ptJ sqVh.lo).posGuard) then false
            else
              let c0Lhs := (DInterval.mul (ptJ vlLo)
                (DInterval.sub oneI (DInterval.mulNat 2 (ptJ vlLo)))).lo
              let b00 := evalJointBCornerLo oneI dHi plI.lo alI.lo
              let b01 := evalJointBCornerLo oneI dHi plI.lo ahI.hi
              let b10 := evalJointBCornerLo oneI dHi puI.hi alI.lo
              let b11 := evalJointBCornerLo oneI dHi puI.hi ahI.hi
              let BLo := SInt.min (SInt.min b00 b01) (SInt.min b10 b11)
              let r0Lo := (DInterval.divPos oneI (ptJ sqOmp.hi)).lo
              let r1Lo := (DInterval.divPos oneI (ptJ sqPu.hi)).lo
              let hAt (aS : SInt) : SInt :=
                (DInterval.add
                  (DInterval.mul (DInterval.sub oneI (ptJ aS)) (ptJ r0Lo))
                  (DInterval.mul (ptJ aS) (ptJ r1Lo))).lo
              let hMin := SInt.min (hAt alI.lo) (hAt ahI.hi)
              if !(SInt.blt SInt.zero r0Lo && SInt.blt SInt.zero r1Lo && SInt.blt SInt.zero hMin) then false
              else
                let HLo := (DInterval.sq (ptJ hMin)).lo
                let c0Lo := (DInterval.sub (ptJ c0Lhs)
                  (DInterval.mul (ptJ rhoHiI.hi) (DInterval.mul (ptJ vhHi) (ptJ sqVh.hi)))).lo
                let c1Lo := (DInterval.sub (ptJ BLo)
                  (DInterval.divNat (DInterval.mulNat 3
                    (DInterval.mul (ptJ rhoHiI.hi) (ptJ sqVh.hi))) 2)).lo
                let c2Lo := (DInterval.sub (DInterval.divPos (ptJ HLo) (ptJ dHi))
                  (DInterval.divNat (DInterval.mulNat 3
                    (DInterval.divPos (ptJ rhoHiI.hi) (ptJ sqVh.lo))) 8)).lo
                let slLo := (DInterval.divNat (ptJ loI.lo) spec.n).lo
                let shHi := (DInterval.divNat (ptJ hiI.hi) spec.n).hi
                if !(SInt.ble SInt.zero slLo && SInt.ble slLo shHi) then false
                else
                  let qL := evalQuadPtLo c0Lo c1Lo c2Lo slLo
                  let qU := evalQuadPtLo c0Lo c1Lo c2Lo shHi
                  if SInt.ble c2Lo SInt.zero then
                    SInt.blt SInt.zero qL && SInt.blt SInt.zero qU
                  else if !(ptJ c2Lo).posGuard then false
                  else
                    let dL := (DInterval.add (ptJ c1Lo)
                      (DInterval.mulNat 2 (DInterval.mul (ptJ c2Lo) (ptJ slLo)))).lo
                    let dU := (DInterval.add (ptJ c1Lo)
                      (DInterval.mulNat 2 (DInterval.mul (ptJ c2Lo) (ptJ shHi)))).hi
                    if SInt.ble SInt.zero dL then
                      SInt.blt SInt.zero qL
                    else if SInt.ble dU SInt.zero then
                      SInt.blt SInt.zero qU
                    else
                      let fourC2 := DInterval.mulNat 4 (ptJ c2Lo)
                      fourC2.posGuard &&
                      SInt.blt SInt.zero (DInterval.sub (ptJ c0Lo)
                        (DInterval.divPos (DInterval.sq (ptJ c1Lo)) fourC2)).lo
          | _, _, _ => false

private theorem joint_B_corner_min {pL pU aL aU p α δ : ℝ}
    (hδ : 0 ≤ δ) (hp : p ∈ Icc pL pU) (hα : α ∈ Icc aL aU) :
    let f (x y : ℝ) := 3 * x * (1 - y) + 3 * (1 - x) * y - δ * max y (1 - y)
    min (min (f pL aL) (f pL aU)) (min (f pU aL) (f pU aU)) ≤ f p α := by
  intro f
  rcases eq_or_lt_of_le (hα.1.trans hα.2) with ha_eq | ha_lt
  · have hα_eq : α = aL := by linarith only [hα.1, hα.2, ha_eq]
    rw [hα_eq]
    rcases eq_or_lt_of_le (hp.1.trans hp.2) with hp_eq | hp_lt
    · have hp_eq' : p = pL := by linarith only [hp.1, hp.2, hp_eq]
      rw [hp_eq']
      exact (min_le_left _ _).trans (min_le_left _ _)
    · set lam := (p - pL) / (pU - pL)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hp.1) (sub_pos.mpr hp_lt).le
      have hlam1 : 0 ≤ 1 - lam := by
        have h1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hp_lt)).mpr (by linarith only [hp.2])
        linarith only [h1]
      have hp_conv : p = (1 - lam) * pL + lam * pU := by
        dsimp [lam]; field_simp [(sub_pos.mpr hp_lt).ne']; ring
      have haff : f p aL = (1 - lam) * f pL aL + lam * f pU aL := by
        dsimp [f]; rw [hp_conv]; ring
      have hm1 : min (min (f pL aL) (f pL aU)) (min (f pU aL) (f pU aU)) ≤ f pL aL :=
        (min_le_left _ _).trans (min_le_left _ _)
      have hm2 : min (min (f pL aL) (f pL aU)) (min (f pU aL) (f pU aU)) ≤ f pU aL :=
        (min_le_right _ _).trans (min_le_left _ _)
      nlinarith only [haff, hlam0, hlam1, hm1, hm2]
  · set t := (α - aL) / (aU - aL)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα.1) (sub_pos.mpr ha_lt).le
    have ht1 : 0 ≤ 1 - t := by
      have h1 : t ≤ 1 := (div_le_one (sub_pos.mpr ha_lt)).mpr (by linarith only [hα.2])
      linarith only [h1]
    have hα_conv : α = (1 - t) * aL + t * aU := by
      dsimp [t]; field_simp [(sub_pos.mpr ha_lt).ne']; ring
    have hmax_conv : max α (1 - α) ≤ (1 - t) * max aL (1 - aL) + t * max aU (1 - aU) := by
      refine max_le ?_ ?_
      · have h1 := mul_le_mul_of_nonneg_left (le_max_left aL (1 - aL)) ht1
        have h2 := mul_le_mul_of_nonneg_left (le_max_left aU (1 - aU)) ht0
        linarith only [hα_conv, h1, h2]
      · have h1 := mul_le_mul_of_nonneg_left (le_max_right aL (1 - aL)) ht1
        have h2 := mul_le_mul_of_nonneg_left (le_max_right aU (1 - aU)) ht0
        linarith only [hα_conv, h1, h2, show 1 - ((1 - t) * aL + t * aU) = (1 - t) * (1 - aL) + t * (1 - aU) by ring]
    have hconc_α : (1 - t) * f p aL + t * f p aU ≤ f p α := by
      have hm := mul_le_mul_of_nonneg_left hmax_conv hδ
      have hlin : 3 * p * (1 - α) + 3 * (1 - p) * α =
          (1 - t) * (3 * p * (1 - aL) + 3 * (1 - p) * aL) +
          t * (3 * p * (1 - aU) + 3 * (1 - p) * aU) := by rw [hα_conv]; ring
      dsimp [f]; linarith only [hm, hlin,
        show δ * ((1 - t) * max aL (1 - aL) + t * max aU (1 - aU)) =
          (1 - t) * (δ * max aL (1 - aL)) + t * (δ * max aU (1 - aU)) by ring]
    have hp_end : ∀ a : ℝ, min (f pL a) (f pU a) ≤ f p a := by
      intro a
      rcases eq_or_lt_of_le (hp.1.trans hp.2) with hp_eq | hp_lt
      · have hp_eq' : p = pL := by linarith only [hp.1, hp.2, hp_eq]
        rw [hp_eq']; exact min_le_left _ _
      · set lam := (p - pL) / (pU - pL)
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hp.1) (sub_pos.mpr hp_lt).le
        have hlam1 : 0 ≤ 1 - lam := by
          have h1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hp_lt)).mpr (by linarith only [hp.2])
          linarith only [h1]
        have hp_conv : p = (1 - lam) * pL + lam * pU := by
          dsimp [lam]; field_simp [(sub_pos.mpr hp_lt).ne']; ring
        have haff : f p a = (1 - lam) * f pL a + lam * f pU a := by
          dsimp [f]; rw [hp_conv]; ring
        nlinarith only [haff, hlam0, hlam1, min_le_left (f pL a) (f pU a), min_le_right (f pL a) (f pU a)]
    have hL : min (min (f pL aL) (f pL aU)) (min (f pU aL) (f pU aU)) ≤ f p aL := by
      refine le_trans ?_ (hp_end aL)
      exact le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))
    have hU : min (min (f pL aL) (f pL aU)) (min (f pU aL) (f pU aU)) ≤ f p aU := by
      refine le_trans ?_ (hp_end aU)
      exact le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith only [hconc_α, ht0, ht1, hL, hU]

private theorem rpow_three_halves_quad_upper {v vh tLo tHi s : ℝ}
    (hv_pos : 0 < v) (hvh : v ≤ vh) (hs_nn : 0 ≤ s)
    (htLo_pos : 0 < tLo) (htLo : tLo ≤ Real.sqrt vh) (htHi : Real.sqrt vh ≤ tHi) :
    (v + s) ^ (3 / 2 : ℝ) ≤ vh * tHi + (3 / 2) * tHi * s + (3 / 8) * (1 / tLo) * s ^ 2 := by
  have hvh_pos : 0 < vh := hv_pos.trans_le hvh
  have hsqrt_vh_pos : 0 < Real.sqrt vh := Real.sqrt_pos.mpr hvh_pos
  have hvhs_pos : 0 < vh + s := by linarith only [hvh_pos, hs_nn]
  have hmono : (v + s) ^ (3 / 2 : ℝ) ≤ (vh + s) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith only [hv_pos, hs_nn]) (by linarith only [hvh]) (by norm_num)
  have hrpow : (vh + s) ^ (3 / 2 : ℝ) = (vh + s) * Real.sqrt (vh + s) :=
    rpow_three_halves_eq_mul_sqrt hvhs_pos.le
  have hprod_le : Real.sqrt vh * ((vh + s) ^ (3 / 2 : ℝ)) ≤ vh ^ 2 + (3 / 2) * vh * s + (3 / 8) * s ^ 2 := by
    rw [hrpow]
    have hsq_lhs : (Real.sqrt vh * ((vh + s) * Real.sqrt (vh + s))) ^ 2 = vh * (vh + s) ^ 3 := by
      calc (Real.sqrt vh * ((vh + s) * Real.sqrt (vh + s))) ^ 2
          = (Real.sqrt vh) ^ 2 * ((vh + s) ^ 2 * (Real.sqrt (vh + s)) ^ 2) := by ring
        _ = vh * ((vh + s) ^ 2 * (vh + s)) := by rw [Real.sq_sqrt hvh_pos.le, Real.sq_sqrt hvhs_pos.le]
        _ = vh * (vh + s) ^ 3 := by ring
    have hsq_cmp : (Real.sqrt vh * ((vh + s) * Real.sqrt (vh + s))) ^ 2 ≤
        (vh ^ 2 + (3 / 2) * vh * s + (3 / 8) * s ^ 2) ^ 2 := by
      rw [hsq_lhs]
      have hrem : 0 ≤ (1 / 8) * vh * s ^ 3 + (9 / 64) * s ^ 4 :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hvh_pos.le) (pow_nonneg hs_nn 3))
          (mul_nonneg (by norm_num) (pow_nonneg hs_nn 4))
      linarith only [hrem,
        show (vh ^ 2 + (3 / 2) * vh * s + (3 / 8) * s ^ 2) ^ 2 - vh * (vh + s) ^ 3 =
          (1 / 8) * vh * s ^ 3 + (9 / 64) * s ^ 4 by ring]
    have hrhs_nn : 0 ≤ vh ^ 2 + (3 / 2) * vh * s + (3 / 8) * s ^ 2 := by positivity
    nlinarith only [hsq_cmp, hrhs_nn]
  have hdiv : (vh + s) ^ (3 / 2 : ℝ) ≤ vh * Real.sqrt vh + (3 / 2) * Real.sqrt vh * s +
      (3 / 8) * (1 / Real.sqrt vh) * s ^ 2 := by
    have hm := div_le_div_of_nonneg_right hprod_le hsqrt_vh_pos.le
    have h1 : Real.sqrt vh * (vh + s) ^ (3 / 2 : ℝ) / Real.sqrt vh = (vh + s) ^ (3 / 2 : ℝ) :=
      mul_div_cancel_left₀ _ hsqrt_vh_pos.ne'
    have h2 : (vh ^ 2 + (3 / 2) * vh * s + (3 / 8) * s ^ 2) / Real.sqrt vh =
        vh * Real.sqrt vh + (3 / 2) * Real.sqrt vh * s + (3 / 8) * (1 / Real.sqrt vh) * s ^ 2 := by
      rw [div_eq_iff hsqrt_vh_pos.ne']
      calc vh ^ 2 + (3 / 2) * vh * s + (3 / 8) * s ^ 2
          = vh * (Real.sqrt vh * Real.sqrt vh) + (3 / 2) * (Real.sqrt vh * Real.sqrt vh) * s +
              (3 / 8) * ((1 / Real.sqrt vh) * Real.sqrt vh) * s ^ 2 := by
            rw [Real.mul_self_sqrt hvh_pos.le, one_div_mul_cancel hsqrt_vh_pos.ne']
            ring
        _ = (vh * Real.sqrt vh + (3 / 2) * Real.sqrt vh * s +
              (3 / 8) * (1 / Real.sqrt vh) * s ^ 2) * Real.sqrt vh := by ring
    linarith only [hm, h1, h2]
  have ht1 : vh * Real.sqrt vh ≤ vh * tHi := mul_le_mul_of_nonneg_left htHi hvh_pos.le
  have ht2 : (3 / 2) * Real.sqrt vh * s ≤ (3 / 2) * tHi * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htHi (by norm_num)) hs_nn
  have ht3 : (3 / 8) * (1 / Real.sqrt vh) * s ^ 2 ≤ (3 / 8) * (1 / tLo) * s ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one htLo_pos htLo) (by norm_num))
      (sq_nonneg s)
  linarith only [hmono, hdiv, ht1, ht2, ht3]

private theorem evalQuadPtLo_le (c0 c1 c2 sS : SInt) :
    (evalQuadPtLo c0 c1 c2 sS).toReal ≤
      c0.toReal + c1.toReal * sS.toReal + c2.toReal * sS.toReal ^ 2 := by
  unfold evalQuadPtLo
  have hm := (DInterval.mem_add (ptJ_mem c0)
    (DInterval.mem_add (DInterval.mem_mul (ptJ_mem c1) (ptJ_mem sS))
      (DInterval.mem_mul (ptJ_mem c2) (DInterval.mem_sq (ptJ_mem sS))))).1
  linarith only [hm]

private theorem evalJointBCornerLo_le {oneI : DInterval} (hone : oneI.mem 1)
    {dHi pS aS : SInt} (_hd_nn : 0 ≤ dHi.toReal) :
    (evalJointBCornerLo oneI dHi pS aS).toReal ≤
      3 * pS.toReal * (1 - aS.toReal) + 3 * (1 - pS.toReal) * aS.toReal -
        dHi.toReal * max aS.toReal (1 - aS.toReal) := by
  unfold evalJointBCornerLo
  have homa := DInterval.mem_sub hone (ptJ_mem aS)
  have homp := DInterval.mem_sub hone (ptJ_mem pS)
  have ht1 := DInterval.mem_mulNat 3 (DInterval.mem_mul (ptJ_mem pS) homa)
  have ht2 := DInterval.mem_mulNat 3 (DInterval.mem_mul homp (ptJ_mem aS))
  let mxI : DInterval := ⟨SInt.max aS (DInterval.sub oneI (ptJ aS)).lo,
    SInt.max aS (DInterval.sub oneI (ptJ aS)).hi⟩
  have hmx : mxI.mem (max aS.toReal (1 - aS.toReal)) := by
    refine ⟨?_, ?_⟩
    · change (SInt.max aS _).toReal ≤ _; rw [SInt.toReal_max]; exact max_le_max le_rfl homa.1
    · change _ ≤ (SInt.max aS _).toReal; rw [SInt.toReal_max]; exact max_le_max le_rfl homa.2
  dsimp only
  have hsub := (DInterval.mem_sub (DInterval.mem_add ht1 ht2)
    (DInterval.mem_mul (ptJ_mem dHi) hmx)).1
  push_cast at hsub
  linarith only [hsub,
    show 3 * (pS.toReal * (1 - aS.toReal)) + 3 * ((1 - pS.toReal) * aS.toReal) =
      3 * pS.toReal * (1 - aS.toReal) + 3 * (1 - pS.toReal) * aS.toReal by ring]

private theorem probVarBoundsJ_sound {pL pU : URat} {p : ℝ}
    (hpLv : pL.valid = true) (hpUv : pU.valid = true)
    (hp : p ∈ Icc pL.toReal pU.toReal) :
    (probVarBoundsJ pL pU).1.toReal ≤ p * (1 - p) ∧
    p * (1 - p) ≤ (probVarBoundsJ pL pU).2.toReal := by
  unfold probVarBoundsJ
  dsimp only
  have hone : (DInterval.ofNat 1).mem 1 := by simpa using DInterval.mem_ofNat 1
  have hq14 : (⟨1, 4⟩ : URat).valid = true := rfl
  have hqtr : (1 / 4 : ℝ) ≤ (DInterval.ofURat ⟨1, 4⟩).hi.toReal := by
    simpa [URat.toReal] using (DInterval.mem_ofURat hq14).2
  have hvL := DInterval.mem_mul (DInterval.mem_ofURat hpLv)
    (DInterval.mem_sub hone (DInterval.mem_ofURat hpLv))
  have hvR := DInterval.mem_mul (DInterval.mem_ofURat hpUv)
    (DInterval.mem_sub hone (DInterval.mem_ofURat hpUv))
  have hp_qtr : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
  refine ⟨?_, ?_⟩
  · rw [SInt.toReal_min]
    rcases le_total p (1 / 2) with hlo | hhi
    · refine (min_le_left _ _).trans (hvL.1.trans ?_)
      have hd : p * (1 - p) - pL.toReal * (1 - pL.toReal) =
          (p - pL.toReal) * (1 - (p + pL.toReal)) := by ring
      have hnn : 0 ≤ (p - pL.toReal) * (1 - (p + pL.toReal)) :=
        mul_nonneg (sub_nonneg.mpr hp.1) (by linarith only [hp.1, hlo])
      linarith only [hd, hnn]
    · refine (min_le_right _ _).trans (hvR.1.trans ?_)
      have hd : p * (1 - p) - pU.toReal * (1 - pU.toReal) =
          (pU.toReal - p) * (p + pU.toReal - 1) := by ring
      have hnn : 0 ≤ (pU.toReal - p) * (p + pU.toReal - 1) :=
        mul_nonneg (sub_nonneg.mpr hp.2) (by linarith only [hp.2, hhi])
      linarith only [hd, hnn]
  · split_ifs with hstr
    · exact hp_qtr.trans hqtr
    · rw [SInt.toReal_min, SInt.toReal_max]
      refine le_min (hp_qtr.trans hqtr) ?_
      have hleVal_complete : ∀ {a b : URat}, a.valid = true → b.valid = true →
          a.toReal ≤ b.toReal → URat.leVal a b = true := by
        intro a b hav hbv hab
        have had : (0 : ℝ) < (a.den : ℝ) := a.den_pos_of_valid hav
        have hbd : (0 : ℝ) < (b.den : ℝ) := b.den_pos_of_valid hbv
        unfold URat.toReal at hab
        have hm : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) :=
          (div_le_div_iff₀ had hbd).mp hab
        exact Nat.ble_eq_true_of_le (by exact_mod_cast hm)
      by_cases hpL_le : pL.toReal ≤ 1 / 2
      · have hpU_lt : pU.toReal < 1 / 2 := by
          by_contra hge
          have hge' : 1 / 2 ≤ pU.toReal := le_of_not_gt hge
          have hb1 : URat.leVal pL ⟨1, 2⟩ = true :=
            hleVal_complete hpLv rfl (by simpa [URat.toReal] using hpL_le)
          have hb2 : URat.leVal ⟨1, 2⟩ pU = true :=
            hleVal_complete rfl hpUv (by simpa [URat.toReal] using hge')
          exact hstr (Bool.and_eq_true _ _ |>.mpr ⟨hb1, hb2⟩)
        refine le_trans ?_ (hvR.2.trans (le_max_right _ _))
        have hd : pU.toReal * (1 - pU.toReal) - p * (1 - p) =
            (pU.toReal - p) * (1 - (p + pU.toReal)) := by ring
        have hnn : 0 ≤ (pU.toReal - p) * (1 - (p + pU.toReal)) :=
          mul_nonneg (sub_nonneg.mpr hp.2) (by linarith only [hp.2, hpU_lt])
        linarith only [hd, hnn]
      · have hpL_gt : 1 / 2 < pL.toReal := lt_of_not_ge hpL_le
        refine le_trans ?_ (hvL.2.trans (le_max_left _ _))
        have hd : pL.toReal * (1 - pL.toReal) - p * (1 - p) =
            (p - pL.toReal) * (p + pL.toReal - 1) := by ring
        have hnn : 0 ≤ (p - pL.toReal) * (p + pL.toReal - 1) :=
          mul_nonneg (sub_nonneg.mpr hp.1) (by linarith only [hp.1, hpL_gt])
        linarith only [hd, hnn]

set_option maxHeartbeats 800000 in
/-- **Soundness of `checkJointInwardLeaf`:** if `checkJointInwardLeaf spec b = true`, then no
standardized law `(P, H)` satisfying `FiniteCountHyp spec P H` can have its `(p, n * s, α, u, a₀)`
in `b`. -/
theorem checkJointInwardLeaf_sound {spec : FiniteCountSpec} {b : Box5Shift}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hmem : b.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P))
    (hchk : checkJointInwardLeaf spec b = true) :
    False := by
  have hP := hyp.std
  unfold checkJointInwardLeaf at hchk
  by_cases hg0 : (spec.valid && Nat.ble 2 spec.n &&
      b.pL.pos && b.pU.valid && URat.leVal b.pL b.pU && URat.leVal b.pU ⟨99, 100⟩ &&
      b.lamL.valid && b.lamU.valid && URat.leVal b.lamL b.lamU &&
      b.alL.valid && b.alU.valid && URat.leVal b.alL b.alU && URat.leVal b.alU ⟨1, 1⟩) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsv, hn2_b⟩, hpL_p⟩, hpU_v⟩, hpLU_b⟩, hpU99_b⟩,
      hlamL_v⟩, hlamU_v⟩, _⟩, halL_v⟩, halU_v⟩, _⟩, halU1_b⟩
    have hn2 : 2 ≤ spec.n := Nat.le_of_ble_eq_true hn2_b
    have hpL_v := URat.valid_of_pos hpL_p
    obtain ⟨_, _, _, _, _, _, _, _, _,
            _, hlamM_v, _, hd0_v, _,
            _, _, _, _, hrhoHi_v, _,
            _, _, _, _, _, _, _, _,
            _, _, hdCap_v, hbCh_v, _, hgCh_v, hhCh_v, _, _, _, _, _, _, _, _⟩ :=
      finite_spec_valid_props hsv
    set oneI := DInterval.ofNat 1
    set plI := DInterval.ofURat b.pL
    set puI := DInterval.ofURat b.pU
    set loI := DInterval.ofURat b.lamL
    set hiI := DInterval.ofURat b.lamU
    set alI := DInterval.ofURat b.alL
    set ahI := DInterval.ofURat b.alU
    set lamMaxI := DInterval.ofURat spec.lamMax
    set d0I := DInterval.ofURat spec.d0
    set dCapI := DInterval.ofURat spec.dCap
    set bChI := DInterval.ofURat spec.bCharge
    set gChI := DInterval.ofURat spec.gCharge
    set hChI := DInterval.ofURat spec.hCharge
    set rhoHiI := DInterval.ofURat spec.rhoHi
    set ompHi := (DInterval.sub oneI (ptJ plI.lo)).hi
    by_cases hg1 : (plI.posGuard && (DInterval.sub oneI (ptJ puI.hi)).posGuard &&
        SInt.ble SInt.zero loI.lo && SInt.ble loI.lo hiI.hi &&
        SInt.ble SInt.zero alI.lo && SInt.ble alI.lo ahI.hi &&
        lamMaxI.posGuard && (ptJ lamMaxI.hi).posGuard && gChI.posGuard &&
        SInt.ble SInt.zero hChI.lo && SInt.ble SInt.zero rhoHiI.hi &&
        (ptJ ompHi).posGuard && (ptJ puI.hi).posGuard) = true
    · simp only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true] at hg1
      rcases hg1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpl_pg, hompu_pg⟩, hlo_nn_b⟩, _⟩,
        hal_nn_b⟩, _⟩, hLM_pg⟩, hLMhi_pg⟩, hgCh_pg⟩, hhCh_nn_b⟩, hRhi_nn_b⟩, homp_pg⟩, hpu_pg⟩
      set d1Hi := (DInterval.mul d0I
        (DInterval.sub oneI (DInterval.divPos (ptJ loI.lo) (ptJ lamMaxI.hi)))).hi
      set num2Hi := (DInterval.sub (DInterval.sub (ptJ dCapI.hi) (ptJ bChI.lo))
        (DInterval.mul (ptJ hChI.lo) (ptJ loI.lo))).hi
      set d2Hi := (DInterval.divPos (ptJ (SInt.maxZero num2Hi)) gChI).hi
      set dHi := SInt.min d1Hi d2Hi
      by_cases hg2 : (ptJ dHi).posGuard = true
      · simp only [hg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hvb_eq : probVarBoundsJ b.pL b.pU = ((probVarBoundsJ b.pL b.pU).1, (probVarBoundsJ b.pL b.pU).2) := rfl
        set vlLo := (probVarBoundsJ b.pL b.pU).1
        set vhHi := (probVarBoundsJ b.pL b.pU).2
        by_cases hg3 : (SInt.blt SInt.zero vlLo && (ptJ vhHi).posGuard) = true
        · simp only [hg3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          rw [Bool.and_eq_true] at hg3
          cases hsqOmp : DInterval.sqrtCheckedPos (ptJ ompHi) with
          | none => rw [hsqOmp] at hchk; cases hchk
          | some sqOmp =>
            rw [hsqOmp] at hchk
            cases hsqPu : DInterval.sqrtCheckedPos (ptJ puI.hi) with
            | none => rw [hsqPu] at hchk; cases hchk
            | some sqPu =>
              rw [hsqPu] at hchk
              cases hsqVh : DInterval.sqrtCheckedPos (ptJ vhHi) with
              | none => rw [hsqVh] at hchk; cases hchk
              | some sqVh =>
                rw [hsqVh] at hchk; dsimp only at hchk
                by_cases hg4 : ((ptJ sqOmp.hi).posGuard && (ptJ sqPu.hi).posGuard && (ptJ sqVh.lo).posGuard) = true
                · simp only [hg4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                  simp only [Bool.and_eq_true] at hg4
                  rcases hg4 with ⟨⟨hsqO_pg, hsqP_pg⟩, hsqV_pg⟩
                  set c0Lhs := (DInterval.mul (ptJ vlLo)
                    (DInterval.sub oneI (DInterval.mulNat 2 (ptJ vlLo)))).lo
                  set b00 := evalJointBCornerLo oneI dHi plI.lo alI.lo
                  set b01 := evalJointBCornerLo oneI dHi plI.lo ahI.hi
                  set b10 := evalJointBCornerLo oneI dHi puI.hi alI.lo
                  set b11 := evalJointBCornerLo oneI dHi puI.hi ahI.hi
                  set BLo := SInt.min (SInt.min b00 b01) (SInt.min b10 b11)
                  set r0Lo := (DInterval.divPos oneI (ptJ sqOmp.hi)).lo
                  set r1Lo := (DInterval.divPos oneI (ptJ sqPu.hi)).lo
                  let hAt (aS : SInt) : SInt :=
                    (DInterval.add
                      (DInterval.mul (DInterval.sub oneI (ptJ aS)) (ptJ r0Lo))
                      (DInterval.mul (ptJ aS) (ptJ r1Lo))).lo
                  set hMin := SInt.min (hAt alI.lo) (hAt ahI.hi)
                  by_cases hg5 : (SInt.blt SInt.zero r0Lo && SInt.blt SInt.zero r1Lo && SInt.blt SInt.zero hMin) = true
                  · simp only [hg5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                    simp only [Bool.and_eq_true] at hg5
                    rcases hg5 with ⟨⟨hr0_pos_b, hr1_pos_b⟩, hhMin_pos_b⟩
                    set HLo := (DInterval.sq (ptJ hMin)).lo
                    set c0Lo := (DInterval.sub (ptJ c0Lhs)
                      (DInterval.mul (ptJ rhoHiI.hi) (DInterval.mul (ptJ vhHi) (ptJ sqVh.hi)))).lo
                    set c1Lo := (DInterval.sub (ptJ BLo)
                      (DInterval.divNat (DInterval.mulNat 3
                        (DInterval.mul (ptJ rhoHiI.hi) (ptJ sqVh.hi))) 2)).lo
                    set c2Lo := (DInterval.sub (DInterval.divPos (ptJ HLo) (ptJ dHi))
                      (DInterval.divNat (DInterval.mulNat 3
                        (DInterval.divPos (ptJ rhoHiI.hi) (ptJ sqVh.lo))) 8)).lo
                    set slLo := (DInterval.divNat (ptJ loI.lo) spec.n).lo
                    set shHi := (DInterval.divNat (ptJ hiI.hi) spec.n).hi
                    by_cases hg6 : (SInt.ble SInt.zero slLo && SInt.ble slLo shHi) = true
                    · simp only [hg6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                      rw [Bool.and_eq_true] at hg6
                      -- Unpack real bounds from `hmem` and `hyp`:
                      rcases hmem with ⟨hp_box, hlam_box, hα_box, _, _⟩
                      set p := (P (Ioi (0 : ℝ)) : ℝ)
                      set s := Mixture.signNoiseBudget P
                      have hp_ioo := hP.real_positive_weight_mem_Ioo
                      have hp_pos : 0 < p := hp_ioo.1
                      have hq_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
                      have hp_di : p ∈ Icc plI.lo.toReal puI.hi.toReal :=
                        ⟨(DInterval.mem_ofURat hpL_v).1.trans hp_box.1,
                         hp_box.2.trans (DInterval.mem_ofURat hpU_v).2⟩
                      have hlam_di : (spec.n : ℝ) * s ∈ Icc loI.lo.toReal hiI.hi.toReal :=
                        ⟨(DInterval.mem_ofURat hlamL_v).1.trans hlam_box.1,
                         hlam_box.2.trans (DInterval.mem_ofURat hlamU_v).2⟩
                      have hα_di : α ∈ Icc alI.lo.toReal ahI.hi.toReal :=
                        ⟨(DInterval.mem_ofURat halL_v).1.trans hα_box.1,
                         hα_box.2.trans (DInterval.mem_ofURat halU_v).2⟩
                      have hα_01 : α ∈ Icc (0 : ℝ) 1 := by
                        have h0 : 0 ≤ alI.lo.toReal := by
                          simpa [SInt.toReal_zero] using (SInt.ble_iff_toReal_le _ _).mp hal_nn_b
                        have h1 : b.alU.toReal ≤ 1 := by
                          simpa [URat.toReal] using URat.toReal_le_of_leVal halU_v (by decide) halU1_b
                        exact ⟨h0.trans hα_di.1, hα_box.2.trans h1⟩
                      have hn_pos : (0 : ℝ) < (spec.n : ℝ) := Nat.cast_pos.mpr (by omega)
                      have hlo_nn : 0 ≤ loI.lo.toReal := by
                        simpa [SInt.toReal_zero] using (SInt.ble_iff_toReal_le _ _).mp hlo_nn_b
                      have hs_nn : 0 ≤ s := nonneg_of_mul_nonneg_right (hlo_nn.trans hlam_di.1) hn_pos
                      have hsl_le : slLo.toReal ≤ s := by
                        have hm := (DInterval.mem_divNat (ptJ_mem loI.lo) (by omega : 1 ≤ spec.n)).1
                        have hd : loI.lo.toReal / (spec.n : ℝ) ≤ s :=
                          (div_le_iff₀ hn_pos).mpr (by linarith only [hlam_di.1, mul_comm s (spec.n : ℝ)])
                        exact hm.trans hd
                      have hsh_ge : s ≤ shHi.toReal := by
                        have hm := (DInterval.mem_divNat (ptJ_mem hiI.hi) (by omega : 1 ≤ spec.n)).2
                        have hd : s ≤ hiI.hi.toReal / (spec.n : ℝ) :=
                          (le_div_iff₀ hn_pos).mpr (by linarith only [hlam_di.2, mul_comm s (spec.n : ℝ)])
                        exact hd.trans hm
                      -- 1. Inward ceiling `dAct ≤ dHi.toReal`:
                      obtain ⟨g, hgL, hgR, hcanon, _, _, _, _, hB0_c, hB1, _, _⟩ :=
                        finite_canonical_inward_props hyp
                      have hB0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ negNormInward P (-g.left) := by
                        rwa [← hcanon]
                      set dAct := negNormInward P (-g.left) + posNormInward P g.right
                      have hdHi_pos : 0 < dHi.toReal := (DInterval.posGuard_iff (ptJ dHi)).mp hg2
                      have hone_mem : oneI.mem 1 := by simpa using DInterval.mem_ofNat 1
                      have hd1_ge : dAct ≤ d1Hi.toReal := by
                        have haff := hyp.inward_affine g hgL hgR
                        have hLM_mem := DInterval.mem_ofURat hlamM_v
                        have hLM_pos : 0 < spec.lamMax.toReal :=
                          ((DInterval.posGuard_iff lamMaxI).mp hLM_pg).trans_le hLM_mem.1
                        have hLMhi_pos : 0 < lamMaxI.hi.toReal := hLM_pos.trans_le hLM_mem.2
                        have hdiv_le : loI.lo.toReal / lamMaxI.hi.toReal ≤
                            ((spec.n : ℝ) * s) / spec.lamMax.toReal := by
                          calc loI.lo.toReal / lamMaxI.hi.toReal
                              ≤ loI.lo.toReal / spec.lamMax.toReal :=
                                div_le_div_of_nonneg_left hlo_nn hLM_pos hLM_mem.2
                            _ ≤ ((spec.n : ℝ) * s) / spec.lamMax.toReal :=
                                div_le_div_of_nonneg_right hlam_di.1 hLM_pos.le
                        have hdiv_di := DInterval.mem_divPos hLMhi_pg (ptJ_mem loI.lo) (ptJ_mem lamMaxI.hi)
                        have hsub_di := DInterval.mem_sub hone_mem hdiv_di
                        have hd0_mem := DInterval.mem_ofURat hd0_v
                        have hmul_di := (DInterval.mem_mul hd0_mem hsub_di).2
                        have h1m_le : 1 - ((spec.n : ℝ) * s) / spec.lamMax.toReal ≤
                            1 - loI.lo.toReal / lamMaxI.hi.toReal := by linarith only [hdiv_le]
                        have hmul_r := mul_le_mul_of_nonneg_left h1m_le spec.d0.toReal_nonneg
                        exact haff.trans (hmul_r.trans hmul_di)
                      have hd2_ge : dAct ≤ d2Hi.toReal := by
                        have hbud := hyp.inward_budget g hgL hgR
                        have hdCap_le := hyp.defect_le.trans (DInterval.mem_ofURat hdCap_v).2
                        have hbCh_ge := (DInterval.mem_ofURat hbCh_v).1
                        have hhCh_ge := (DInterval.mem_ofURat hhCh_v).1
                        have hhCh_nn : 0 ≤ hChI.lo.toReal := by
                          simpa [SInt.toReal_zero] using (SInt.ble_iff_toReal_le _ _).mp hhCh_nn_b
                        have hhmul_le : hChI.lo.toReal * loI.lo.toReal ≤
                            spec.hCharge.toReal * ((spec.n : ℝ) * s) :=
                          mul_le_mul hhCh_ge hlam_di.1 hlo_nn spec.hCharge.toReal_nonneg
                        have hnum_di := (DInterval.mem_sub
                          (DInterval.mem_sub (ptJ_mem dCapI.hi) (ptJ_mem bChI.lo))
                          (DInterval.mem_mul (ptJ_mem hChI.lo) (ptJ_mem loI.lo))).2
                        have hgCh_mem := DInterval.mem_ofURat hgCh_v
                        have hgCh_pos : 0 < spec.gCharge.toReal :=
                          ((DInterval.posGuard_iff gChI).mp hgCh_pg).trans_le hgCh_mem.1
                        have hprod_le : spec.gCharge.toReal * dAct ≤ (SInt.maxZero num2Hi).toReal := by
                          rw [SInt.toReal_maxZero]
                          have h1 : spec.gCharge.toReal * dAct ≤ num2Hi.toReal := by
                            linarith only [hbud, hdCap_le, hbCh_ge, hhmul_le, hnum_di]
                          exact h1.trans (le_max_right 0 _)
                        have hdAct_le_div : dAct ≤ (SInt.maxZero num2Hi).toReal / spec.gCharge.toReal :=
                          (le_div_iff₀ hgCh_pos).mpr (by linarith only [hprod_le])
                        have hdiv_di := (DInterval.mem_divPos hgCh_pg
                          (ptJ_mem (SInt.maxZero num2Hi)) hgCh_mem).2
                        exact hdAct_le_div.trans hdiv_di
                      have hdAct_le : dAct ≤ dHi.toReal := by
                        dsimp [dHi]; rw [SInt.toReal_min]; exact le_min hd1_ge hd2_ge
                      -- 2. Apply `common_inward_rho_lower_bound`:
                      have hci := common_inward_rho_lower_bound hP hdHi_pos hdAct_le hB0 hB1 hα_01 hα0 hα1
                      dsimp only at hci
                      set v := p * (1 - p)
                      change v * (1 - 2 * v) +
                          (3 * p * (1 - α) + 3 * (1 - p) * α - dHi.toReal * max α (1 - α)) * s +
                          ((1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p) ^ 2 * s ^ 2 / dHi.toReal ≤
                        thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) at hci
                      -- 3. Bound `v * (1 - 2 * v) ≥ c0Lhs.toReal`:
                      obtain ⟨hvl_le_v, hv_le_vh⟩ := probVarBoundsJ_sound hpL_v hpU_v hp_box
                      have hvl_pos : 0 < vlLo.toReal := by
                        simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hg3.1
                      have hv_pos : 0 < v := hvl_pos.trans_le hvl_le_v
                      have hv_qtr : v ≤ 1 / 4 := by
                        dsimp [v]; nlinarith only [sq_nonneg (p - 1 / 2)]
                      have hc0_lhs_le : c0Lhs.toReal ≤ v * (1 - 2 * v) := by
                        have hdi := (DInterval.mem_mul (ptJ_mem vlLo)
                          (DInterval.mem_sub hone_mem (DInterval.mem_mulNat 2 (ptJ_mem vlLo)))).1
                        push_cast at hdi
                        have hmono : vlLo.toReal * (1 - 2 * vlLo.toReal) ≤ v * (1 - 2 * v) := by
                          have hd : v * (1 - 2 * v) - vlLo.toReal * (1 - 2 * vlLo.toReal) =
                              (v - vlLo.toReal) * (1 - 2 * (v + vlLo.toReal)) := by ring
                          nlinarith only [hd, hvl_le_v, hv_qtr]
                        exact hdi.trans hmono
                      -- 4. Bound `B* ≥ BLo.toReal`:
                      have hBLo_le : BLo.toReal ≤
                          3 * p * (1 - α) + 3 * (1 - p) * α - dHi.toReal * max α (1 - α) := by
                        have hmin4 := joint_B_corner_min hdHi_pos.le hp_di hα_di
                        dsimp only at hmin4
                        have hb00 := evalJointBCornerLo_le hone_mem hdHi_pos.le (pS := plI.lo) (aS := alI.lo)
                        have hb01 := evalJointBCornerLo_le hone_mem hdHi_pos.le (pS := plI.lo) (aS := ahI.hi)
                        have hb10 := evalJointBCornerLo_le hone_mem hdHi_pos.le (pS := puI.hi) (aS := alI.lo)
                        have hb11 := evalJointBCornerLo_le hone_mem hdHi_pos.le (pS := puI.hi) (aS := ahI.hi)
                        dsimp [BLo]; rw [SInt.toReal_min, SInt.toReal_min, SInt.toReal_min]
                        exact (min_le_min (min_le_min hb00 hb01) (min_le_min hb10 hb11)).trans hmin4
                      -- 5. Bound `H* ≥ HLo.toReal`:
                      obtain ⟨hsqO_mem, _, _⟩ := DInterval.mem_sqrtCheckedPos hsqOmp (ptJ_mem ompHi)
                      obtain ⟨hsqP_mem, _, _⟩ := DInterval.mem_sqrtCheckedPos hsqPu (ptJ_mem puI.hi)
                      obtain ⟨hsqV_mem, _, _⟩ := DInterval.mem_sqrtCheckedPos hsqVh (ptJ_mem vhHi)
                      have homp_ge : 1 - p ≤ ompHi.toReal := by
                        have hm := (DInterval.mem_sub hone_mem (ptJ_mem plI.lo)).2
                        linarith only [hp_di.1, hm]
                      have hsq0_le : Real.sqrt (1 - p) ≤ sqOmp.hi.toReal :=
                        (Real.sqrt_le_sqrt homp_ge).trans hsqO_mem.2
                      have hsq1_le : Real.sqrt p ≤ sqPu.hi.toReal :=
                        (Real.sqrt_le_sqrt hp_di.2).trans hsqP_mem.2
                      have hr0_pos : 0 < r0Lo.toReal := by
                        simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hr0_pos_b
                      have hr1_pos : 0 < r1Lo.toReal := by
                        simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hr1_pos_b
                      have hr0_le : r0Lo.toReal ≤ 1 / Real.sqrt (1 - p) :=
                        (DInterval.mem_divPos hsqO_pg hone_mem (ptJ_mem sqOmp.hi)).1.trans
                          (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hq_pos) hsq0_le)
                      have hr1_le : r1Lo.toReal ≤ 1 / Real.sqrt p :=
                        (DInterval.mem_divPos hsqP_pg hone_mem (ptJ_mem sqPu.hi)).1.trans
                          (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hp_pos) hsq1_le)
                      have hhMin_pos : 0 < hMin.toReal := by
                        simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hhMin_pos_b
                      have hhMin_le : hMin.toReal ≤
                          (1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p := by
                        have hAt_le : ∀ aS : SInt, (hAt aS).toReal ≤
                            (1 - aS.toReal) * r0Lo.toReal + aS.toReal * r1Lo.toReal := fun aS =>
                          (DInterval.mem_add
                            (DInterval.mem_mul (DInterval.mem_sub hone_mem (ptJ_mem aS)) (ptJ_mem r0Lo))
                            (DInterval.mem_mul (ptJ_mem aS) (ptJ_mem r1Lo))).1
                        have haff_min : min ((1 - alI.lo.toReal) * r0Lo.toReal + alI.lo.toReal * r1Lo.toReal)
                            ((1 - ahI.hi.toReal) * r0Lo.toReal + ahI.hi.toReal * r1Lo.toReal) ≤
                            (1 - α) * r0Lo.toReal + α * r1Lo.toReal := by
                          rcases le_total r0Lo.toReal r1Lo.toReal with hle | hge
                          · refine (min_le_left _ _).trans ?_; nlinarith only [hle, hα_di.1]
                          · refine (min_le_right _ _).trans ?_; nlinarith only [hge, hα_di.2]
                        have hstep2 : (1 - α) * r0Lo.toReal + α * r1Lo.toReal ≤
                            (1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p := by
                          have h1 := mul_le_mul_of_nonneg_left hr0_le (sub_nonneg.mpr hα_01.2)
                          have h2 := mul_le_mul_of_nonneg_left hr1_le hα_01.1
                          linarith only [h1, h2, show (1 - α) * (1 / Real.sqrt (1 - p)) = (1 - α) / Real.sqrt (1 - p) by ring,
                            show α * (1 / Real.sqrt p) = α / Real.sqrt p by ring]
                        dsimp [hMin]; rw [SInt.toReal_min]
                        exact (min_le_min (hAt_le alI.lo) (hAt_le ahI.hi)).trans (haff_min.trans hstep2)
                      have hHLo_le : HLo.toReal ≤ ((1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p) ^ 2 :=
                        (DInterval.mem_sq (ptJ_mem hMin)).1.trans
                          (pow_le_pow_left₀ hhMin_pos.le hhMin_le 2)
                      have hH_term : (DInterval.divPos (ptJ HLo) (ptJ dHi)).lo.toReal * s ^ 2 ≤
                          ((1 - α) / Real.sqrt (1 - p) + α / Real.sqrt p) ^ 2 * s ^ 2 / dHi.toReal := by
                        have hd_di := (DInterval.mem_divPos hg2 (ptJ_mem HLo) (ptJ_mem dHi)).1
                        have hm1 := mul_le_mul_of_nonneg_right hd_di (sq_nonneg s)
                        have hm2 := div_le_div_of_nonneg_right
                          (mul_le_mul_of_nonneg_right hHLo_le (sq_nonneg s)) hdHi_pos.le
                        linarith only [hm1, hm2, show HLo.toReal / dHi.toReal * s ^ 2 = HLo.toReal * s ^ 2 / dHi.toReal by ring]
                      -- 6. Upper bound `ρ (v + s)^{3/2}` and deduce `c0Lo + c1Lo * s + c2Lo * s^2 ≤ 0`:
                      have hsqV_lo_pos : 0 < sqVh.lo.toReal := (DInterval.posGuard_iff (ptJ sqVh.lo)).mp hsqV_pg
                      have hrpow_ub := rpow_three_halves_quad_upper hv_pos hv_le_vh hs_nn
                        hsqV_lo_pos hsqV_mem.1 hsqV_mem.2
                      have hrho_le_R : thirdAbsoluteMoment P ≤ rhoHiI.hi.toReal :=
                        hyp.rho_hi.trans (DInterval.mem_ofURat hrhoHi_v).2
                      have hR_nn : 0 ≤ rhoHiI.hi.toReal := by
                        simpa [SInt.toReal_zero] using (SInt.ble_iff_toReal_le _ _).mp hRhi_nn_b
                      have hrhs_ub : thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) ≤
                          rhoHiI.hi.toReal * (vhHi.toReal * sqVh.hi.toReal +
                            (3 / 2) * sqVh.hi.toReal * s + (3 / 8) * (1 / sqVh.lo.toReal) * s ^ 2) := by
                        have hvs_nn : 0 ≤ (v + s) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
                        exact (mul_le_mul_of_nonneg_right hrho_le_R hvs_nn).trans
                          (mul_le_mul_of_nonneg_left hrpow_ub hR_nn)
                      have hc0_di : c0Lo.toReal ≤ c0Lhs.toReal - rhoHiI.hi.toReal * (vhHi.toReal * sqVh.hi.toReal) :=
                        (DInterval.mem_sub (ptJ_mem c0Lhs)
                          (DInterval.mem_mul (ptJ_mem rhoHiI.hi)
                            (DInterval.mem_mul (ptJ_mem vhHi) (ptJ_mem sqVh.hi)))).1
                      have hc1_di : c1Lo.toReal ≤ BLo.toReal - 3 * (rhoHiI.hi.toReal * sqVh.hi.toReal) / 2 := by
                        have hm := (DInterval.mem_sub (ptJ_mem BLo)
                          (DInterval.mem_divNat
                            (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptJ_mem rhoHiI.hi) (ptJ_mem sqVh.hi)))
                            (by decide : 1 ≤ 2))).1
                        push_cast at hm; exact hm
                      have hc2_di : c2Lo.toReal ≤
                          (DInterval.divPos (ptJ HLo) (ptJ dHi)).lo.toReal -
                            3 * (rhoHiI.hi.toReal / sqVh.lo.toReal) / 8 := by
                        have hm := (DInterval.mem_sub (ptJ_mem (DInterval.divPos (ptJ HLo) (ptJ dHi)).lo)
                          (DInterval.mem_divNat
                            (DInterval.mem_mulNat 3 (DInterval.mem_divPos hsqV_pg (ptJ_mem rhoHiI.hi) (ptJ_mem sqVh.lo)))
                            (by decide : 1 ≤ 8))).1
                        push_cast at hm; exact hm
                      have hB_s := mul_le_mul_of_nonneg_right hBLo_le hs_nn
                      have hc1_s := mul_le_mul_of_nonneg_right hc1_di hs_nn
                      have hc2_s2 := mul_le_mul_of_nonneg_right hc2_di (sq_nonneg s)
                      have hquad_nonpos : c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 ≤ 0 := by
                        linarith only [hci, hc0_lhs_le, hB_s, hH_term, hrhs_ub, hc0_di, hc1_s, hc2_s2,
                          show rhoHiI.hi.toReal * (vhHi.toReal * sqVh.hi.toReal +
                              (3 / 2) * sqVh.hi.toReal * s + (3 / 8) * (1 / sqVh.lo.toReal) * s ^ 2) =
                            rhoHiI.hi.toReal * (vhHi.toReal * sqVh.hi.toReal) +
                            (3 * (rhoHiI.hi.toReal * sqVh.hi.toReal) / 2) * s +
                            (3 * (rhoHiI.hi.toReal / sqVh.lo.toReal) / 8) * s ^ 2 by ring,
                          show ((DInterval.divPos (ptJ HLo) (ptJ dHi)).lo.toReal -
                              3 * (rhoHiI.hi.toReal / sqVh.lo.toReal) / 8) * s ^ 2 =
                            (DInterval.divPos (ptJ HLo) (ptJ dHi)).lo.toReal * s ^ 2 -
                            (3 * (rhoHiI.hi.toReal / sqVh.lo.toReal) / 8) * s ^ 2 by ring,
                          show (BLo.toReal - 3 * (rhoHiI.hi.toReal * sqVh.hi.toReal) / 2) * s =
                            BLo.toReal * s - (3 * (rhoHiI.hi.toReal * sqVh.hi.toReal) / 2) * s by ring]
                      -- 7. Contradict positivity of the quadratic minimum on `[slLo, shHi]`:
                      set qL := evalQuadPtLo c0Lo c1Lo c2Lo slLo
                      set qU := evalQuadPtLo c0Lo c1Lo c2Lo shHi
                      have hqL_le := evalQuadPtLo_le c0Lo c1Lo c2Lo slLo
                      have hqU_le := evalQuadPtLo_le c0Lo c1Lo c2Lo shHi
                      by_cases hc2_le0 : SInt.ble c2Lo SInt.zero = true
                      · simp only [hc2_le0, ↓reduceIte, Bool.and_eq_true] at hchk
                        have hc2_np : c2Lo.toReal ≤ 0 := by
                          simpa [SInt.toReal_zero] using (SInt.ble_iff_toReal_le _ _).mp hc2_le0
                        have hqL_pos : 0 < qL.toReal := by
                          simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hchk.1
                        have hqU_pos : 0 < qU.toReal := by
                          simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hchk.2
                        have hconc_id :
                            (c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2) -
                              c0Lo.toReal - c1Lo.toReal * slLo.toReal - c2Lo.toReal * slLo.toReal ^ 2 =
                              (s - slLo.toReal) * (c1Lo.toReal + c2Lo.toReal * (s + slLo.toReal)) := by ring
                        rcases eq_or_lt_of_le (hsl_le.trans hsh_ge) with hs_eq | hs_lt
                        · have hs_eq' : s = slLo.toReal := by linarith only [hsl_le, hsh_ge, hs_eq]
                          rw [← hs_eq'] at hqL_le; linarith only [hqL_pos, hqL_le, hquad_nonpos]
                        · set t := (s - slLo.toReal) / (shHi.toReal - slLo.toReal)
                          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsl_le) (sub_pos.mpr hs_lt).le
                          have ht1 : 0 ≤ 1 - t := by
                            have h1 : t ≤ 1 := (div_le_one (sub_pos.mpr hs_lt)).mpr (by linarith only [hsh_ge])
                            linarith only [h1]
                          have hs_conv : s = (1 - t) * slLo.toReal + t * shHi.toReal := by
                            dsimp [t]; field_simp [(sub_pos.mpr hs_lt).ne']; ring
                          have hconc : (1 - t) * (c0Lo.toReal + c1Lo.toReal * slLo.toReal + c2Lo.toReal * slLo.toReal ^ 2) +
                              t * (c0Lo.toReal + c1Lo.toReal * shHi.toReal + c2Lo.toReal * shHi.toReal ^ 2) ≤
                              c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 := by
                            have hid : (c0Lo.toReal + c1Lo.toReal * ((1 - t) * slLo.toReal + t * shHi.toReal) +
                                c2Lo.toReal * ((1 - t) * slLo.toReal + t * shHi.toReal) ^ 2) -
                              ((1 - t) * (c0Lo.toReal + c1Lo.toReal * slLo.toReal + c2Lo.toReal * slLo.toReal ^ 2) +
                                t * (c0Lo.toReal + c1Lo.toReal * shHi.toReal + c2Lo.toReal * shHi.toReal ^ 2)) =
                              (-c2Lo.toReal) * (t * (1 - t)) * (shHi.toReal - slLo.toReal) ^ 2 := by ring
                            have hnn : 0 ≤ (-c2Lo.toReal) * (t * (1 - t)) * (shHi.toReal - slLo.toReal) ^ 2 :=
                              mul_nonneg (mul_nonneg (neg_nonneg.mpr hc2_np) (mul_nonneg ht0 ht1)) (sq_nonneg _)
                            rw [hs_conv]; linarith only [hid, hnn]
                          have h1 := mul_le_mul_of_nonneg_left hqL_le ht1
                          have h2 := mul_le_mul_of_nonneg_left hqU_le ht0
                          have hmin_pos : 0 < min qL.toReal qU.toReal := lt_min hqL_pos hqU_pos
                          have hm1 := mul_le_mul_of_nonneg_left (min_le_left qL.toReal qU.toReal) ht1
                          have hm2 := mul_le_mul_of_nonneg_left (min_le_right qL.toReal qU.toReal) ht0
                          have hpos_comb : 0 < (1 - t) * qL.toReal + t * qU.toReal := by
                            linarith only [hmin_pos, hm1, hm2,
                              show (1 - t) * min qL.toReal qU.toReal + t * min qL.toReal qU.toReal =
                                min qL.toReal qU.toReal by ring]
                          linarith only [hpos_comb, h1, h2, hconc, hquad_nonpos]
                      · simp only [hc2_le0, Bool.false_eq_true, ↓reduceIte] at hchk
                        by_cases hc2_pg : (ptJ c2Lo).posGuard = true
                        · simp only [hc2_pg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                          have hc2_pos : 0 < c2Lo.toReal := (DInterval.posGuard_iff (ptJ c2Lo)).mp hc2_pg
                          set dL := (DInterval.add (ptJ c1Lo)
                            (DInterval.mulNat 2 (DInterval.mul (ptJ c2Lo) (ptJ slLo)))).lo
                          set dU := (DInterval.add (ptJ c1Lo)
                            (DInterval.mulNat 2 (DInterval.mul (ptJ c2Lo) (ptJ shHi)))).hi
                          by_cases hdL_b : SInt.ble SInt.zero dL = true
                          · simp only [hdL_b, ↓reduceIte] at hchk
                            have hdL_nn : 0 ≤ dL.toReal := by
                              simpa [SInt.toReal_zero] using (SInt.ble_iff_toReal_le _ _).mp hdL_b
                            have hdL_di : dL.toReal ≤ c1Lo.toReal + 2 * (c2Lo.toReal * slLo.toReal) := by
                              have hm := (DInterval.mem_add (ptJ_mem c1Lo)
                                (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptJ_mem c2Lo) (ptJ_mem slLo)))).1
                              push_cast at hm; exact hm
                            have hqL_pos : 0 < qL.toReal := by
                              simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hchk
                            have hdiff : (c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2) -
                                (c0Lo.toReal + c1Lo.toReal * slLo.toReal + c2Lo.toReal * slLo.toReal ^ 2) =
                                (s - slLo.toReal) * (c1Lo.toReal + c2Lo.toReal * (s + slLo.toReal)) := by ring
                            have hfac_nn : 0 ≤ c1Lo.toReal + c2Lo.toReal * (s + slLo.toReal) := by
                              have hc2_mono : c2Lo.toReal * (2 * slLo.toReal) ≤ c2Lo.toReal * (s + slLo.toReal) :=
                                mul_le_mul_of_nonneg_left (by linarith only [hsl_le]) hc2_pos.le
                              linarith only [hdL_nn, hdL_di, hc2_mono,
                                show 2 * (c2Lo.toReal * slLo.toReal) = c2Lo.toReal * (2 * slLo.toReal) by ring]
                            have hprod_nn : 0 ≤ (s - slLo.toReal) * (c1Lo.toReal + c2Lo.toReal * (s + slLo.toReal)) :=
                              mul_nonneg (sub_nonneg.mpr hsl_le) hfac_nn
                            linarith only [hqL_pos, hqL_le, hdiff, hprod_nn, hquad_nonpos]
                          · simp only [hdL_b, Bool.false_eq_true, ↓reduceIte] at hchk
                            by_cases hdU_b : SInt.ble dU SInt.zero = true
                            · simp only [hdU_b, ↓reduceIte] at hchk
                              have hdU_np : dU.toReal ≤ 0 := by
                                simpa [SInt.toReal_zero] using (SInt.ble_iff_toReal_le _ _).mp hdU_b
                              have hdU_di : c1Lo.toReal + 2 * (c2Lo.toReal * shHi.toReal) ≤ dU.toReal := by
                                have hm := (DInterval.mem_add (ptJ_mem c1Lo)
                                  (DInterval.mem_mulNat 2 (DInterval.mem_mul (ptJ_mem c2Lo) (ptJ_mem shHi)))).2
                                push_cast at hm; exact hm
                              have hqU_pos : 0 < qU.toReal := by
                                simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hchk
                              have hdiff : (c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2) -
                                  (c0Lo.toReal + c1Lo.toReal * shHi.toReal + c2Lo.toReal * shHi.toReal ^ 2) =
                                  (shHi.toReal - s) * (-c1Lo.toReal - c2Lo.toReal * (s + shHi.toReal)) := by ring
                              have hfac_nn : 0 ≤ -c1Lo.toReal - c2Lo.toReal * (s + shHi.toReal) := by
                                have hc2_mono : c2Lo.toReal * (s + shHi.toReal) ≤ c2Lo.toReal * (2 * shHi.toReal) :=
                                  mul_le_mul_of_nonneg_left (by linarith only [hsh_ge]) hc2_pos.le
                                linarith only [hdU_np, hdU_di, hc2_mono,
                                  show 2 * (c2Lo.toReal * shHi.toReal) = c2Lo.toReal * (2 * shHi.toReal) by ring]
                              have hprod_nn : 0 ≤ (shHi.toReal - s) * (-c1Lo.toReal - c2Lo.toReal * (s + shHi.toReal)) :=
                                mul_nonneg (sub_nonneg.mpr hsh_ge) hfac_nn
                              linarith only [hqU_pos, hqU_le, hdiff, hprod_nn, hquad_nonpos]
                            · simp only [hdU_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
                              rcases hchk with ⟨h4c2_pg, hqV_b⟩
                              have hqV_pos : 0 < (DInterval.sub (ptJ c0Lo)
                                  (DInterval.divPos (DInterval.sq (ptJ c1Lo))
                                    (DInterval.mulNat 4 (ptJ c2Lo)))).lo.toReal := by
                                simpa [SInt.toReal_zero] using (SInt.blt_iff_toReal_lt _ _).mp hqV_b
                              have hqV_di := (DInterval.mem_sub (ptJ_mem c0Lo)
                                (DInterval.mem_divPos h4c2_pg (DInterval.mem_sq (ptJ_mem c1Lo))
                                  (DInterval.mem_mulNat 4 (ptJ_mem c2Lo)))).1
                              push_cast at hqV_di
                              have hv_pos : 0 < c0Lo.toReal - c1Lo.toReal ^ 2 / (4 * c2Lo.toReal) :=
                                hqV_pos.trans_le hqV_di
                              have hcomp : c0Lo.toReal - c1Lo.toReal ^ 2 / (4 * c2Lo.toReal) ≤
                                  c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2 := by
                                have hsq : 0 ≤ (2 * c2Lo.toReal * s + c1Lo.toReal) ^ 2 / (4 * c2Lo.toReal) :=
                                  div_nonneg (sq_nonneg _) (by positivity)
                                have hid : (c0Lo.toReal + c1Lo.toReal * s + c2Lo.toReal * s ^ 2) -
                                    (c0Lo.toReal - c1Lo.toReal ^ 2 / (4 * c2Lo.toReal)) =
                                    (2 * c2Lo.toReal * s + c1Lo.toReal) ^ 2 / (4 * c2Lo.toReal) := by
                                  field_simp [hc2_pos.ne']; ring
                                linarith only [hsq, hid]
                              linarith only [hv_pos, hcomp, hquad_nonpos]
                        · simp only [hc2_pg, Bool.not_false, ↓reduceIte] at hchk; cases hchk
                    · simp only [hg6, Bool.not_false, ↓reduceIte] at hchk; cases hchk
                  · simp only [hg5, Bool.not_false, ↓reduceIte] at hchk; cases hchk
                · simp only [hg4, Bool.not_false, ↓reduceIte] at hchk; cases hchk
        · simp only [hg3, Bool.not_false, ↓reduceIte] at hchk; cases hchk
      · simp only [hg2, Bool.not_false, ↓reduceIte] at hchk; cases hchk
    · simp only [hg1, Bool.not_false, ↓reduceIte] at hchk; cases hchk
  · simp only [hg0, Bool.not_false, ↓reduceIte] at hchk; cases hchk

/-! ## Acquired `ρ`–Outward Noise Floor (`EMPTY_ACQUIRED_RHO_VARIANCE` & `lamFloor`) -/

/-- Upper `SInt` bound on `(3 p + o0) (1 - a) + (3 (1 - p) + o1) a` at `(pS, aS)`. -/
def evalRhoVarMCornerHi (oneI o0I o1I : DInterval) (pS aS : SInt) : SInt :=
  let omaI := DInterval.sub oneI (ptJ aS)
  let ompI := DInterval.sub oneI (ptJ pS)
  let t0 := DInterval.mul (DInterval.add (DInterval.mulNat 3 (ptJ pS)) o0I) omaI
  let t1 := DInterval.mul (DInterval.add (DInterval.mulNat 3 ompI) o1I) (ptJ aS)
  (DInterval.add t0 t1).hi

/-- Computes `(A0Lo, BHi)` with `0 < A0Lo.toReal ≤ BHi.toReal * signNoiseBudget P` from
`spec.rhoLo`, `spec.outer0`, `spec.outer1` on `b`. -/
def evalRhoVarABOpt (spec : FiniteCountSpec) (b : Box5Shift) : Option (SInt × SInt) :=
  if !(spec.valid && Nat.ble 1 spec.n &&
       spec.rhoLo.pos && spec.outer0.pos && spec.outer1.pos &&
       b.pL.pos && b.pU.valid && URat.leVal b.pL b.pU && URat.leVal b.pU ⟨99, 100⟩ &&
       b.alL.valid && b.alU.valid && URat.leVal b.alL b.alU && URat.leVal b.alU ⟨1, 1⟩) then none
  else
    let oneI := DInterval.ofNat 1
    let plI := DInterval.ofURat b.pL
    let puI := DInterval.ofURat b.pU
    let alI := DInterval.ofURat b.alL
    let ahI := DInterval.ofURat b.alU
    let rlI := DInterval.ofURat spec.rhoLo
    let o0I := DInterval.ofURat spec.outer0
    let o1I := DInterval.ofURat spec.outer1
    let (vlLo, _) := probVarBoundsJ b.pL b.pU
    if !(SInt.blt SInt.zero vlLo && (ptJ vlLo).posGuard && SInt.blt SInt.zero rlI.lo &&
         SInt.ble plI.lo puI.hi && SInt.ble alI.lo ahI.hi) then none
    else
      match DInterval.sqrtCheckedPos (ptJ vlLo) with
      | none => none
      | some sqVl =>
        let tLo := sqVl.lo
        if !SInt.blt SInt.zero tLo then none
        else
          let A0Lo := (DInterval.add
            (DInterval.sub
              (DInterval.mul (ptJ rlI.lo) (DInterval.mul (ptJ vlLo) (ptJ tLo)))
              (ptJ vlLo))
            (DInterval.mulNat 2 (DInterval.sq (ptJ vlLo)))).lo
          if !SInt.blt SInt.zero A0Lo then none
          else
            let m00 := evalRhoVarMCornerHi oneI o0I o1I plI.lo alI.lo
            let m01 := evalRhoVarMCornerHi oneI o0I o1I plI.lo ahI.hi
            let m10 := evalRhoVarMCornerHi oneI o0I o1I puI.hi alI.lo
            let m11 := evalRhoVarMCornerHi oneI o0I o1I puI.hi ahI.hi
            let MHi := SInt.max (SInt.max m00 m01) (SInt.max m10 m11)
            let BHi := (DInterval.sub (ptJ MHi)
              (DInterval.divNat
                (DInterval.mulNat 3 (DInterval.mul (ptJ rlI.lo) (ptJ tLo))) 2)).hi
            some (A0Lo, BHi)

/-- Verifier for `EMPTY_ACQUIRED_RHO_VARIANCE` on `(spec, b)`. -/
def checkRhoVarEmptyLeaf (spec : FiniteCountSpec) (b : Box5Shift) : Bool :=
  b.lamU.valid &&
  match evalRhoVarABOpt spec b with
  | none => false
  | some (A0Lo, BHi) =>
    SInt.ble BHi SInt.zero ||
    ((ptJ BHi).posGuard &&
      let flLo := (DInterval.mulNat spec.n (DInterval.divPos (ptJ A0Lo) (ptJ BHi))).lo
      SInt.blt (DInterval.ofURat b.lamU).hi flLo)

/-- Certifies `lamFloor ≤ n * signNoiseBudget P` and `b.lamL ≤ lamFloor ≤ b.lamU` on `(spec, b)`. -/
def checkRhoVarFloor (spec : FiniteCountSpec) (b : Box5Shift) (lamFloor : URat) : Bool :=
  b.lamL.valid && b.lamU.valid && lamFloor.valid &&
  URat.leVal b.lamL lamFloor && URat.leVal lamFloor b.lamU &&
  match evalRhoVarABOpt spec b with
  | none => false
  | some (A0Lo, BHi) =>
    (ptJ BHi).posGuard &&
    let flLo := (DInterval.mulNat spec.n (DInterval.divPos (ptJ A0Lo) (ptJ BHi))).lo
    SInt.ble (DInterval.ofURat lamFloor).hi flLo

private theorem evalRhoVarMCornerHi_ge {oneI o0I o1I : DInterval} {o0 o1 : ℝ}
    (hone : oneI.mem 1) (ho0 : o0I.mem o0) (ho1 : o1I.mem o1) (pS aS : SInt) :
    (3 * pS.toReal + o0) * (1 - aS.toReal) + (3 * (1 - pS.toReal) + o1) * aS.toReal ≤
      (evalRhoVarMCornerHi oneI o0I o1I pS aS).toReal := by
  unfold evalRhoVarMCornerHi
  have homa := DInterval.mem_sub hone (ptJ_mem aS)
  have homp := DInterval.mem_sub hone (ptJ_mem pS)
  have ht0 := DInterval.mem_mul
    (DInterval.mem_add (DInterval.mem_mulNat 3 (ptJ_mem pS)) ho0) homa
  have ht1 := DInterval.mem_mul
    (DInterval.mem_add (DInterval.mem_mulNat 3 homp) ho1) (ptJ_mem aS)
  have hsum := (DInterval.mem_add ht0 ht1).2
  push_cast at hsum
  linarith only [hsum]

private theorem rho_var_bilinear_max {pL pU aL aU o0 o1 p α : ℝ}
    (hp : p ∈ Icc pL pU) (hα : α ∈ Icc aL aU) :
    let g (x y : ℝ) := (3 * x + o0) * (1 - y) + (3 * (1 - x) + o1) * y
    g p α ≤ max (max (g pL aL) (g pL aU)) (max (g pU aL) (g pU aU)) := by
  intro g
  have hp_end : ∀ y : ℝ, g p y ≤ max (g pL y) (g pU y) := by
    intro y
    rcases eq_or_lt_of_le (hp.1.trans hp.2) with hp_eq | hp_lt
    · have hp' : p = pL := by linarith only [hp.1, hp.2, hp_eq]
      rw [hp']; exact le_max_left _ _
    · set lam := (p - pL) / (pU - pL)
      have hl0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hp.1) (sub_pos.mpr hp_lt).le
      have hl1 : 0 ≤ 1 - lam := by
        have h1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hp_lt)).mpr (by linarith only [hp.2])
        linarith only [h1]
      have hp_c : p = (1 - lam) * pL + lam * pU := by
        dsimp [lam]; field_simp [(sub_pos.mpr hp_lt).ne']; ring
      have haff : g p y = (1 - lam) * g pL y + lam * g pU y := by dsimp [g]; rw [hp_c]; ring
      nlinarith only [haff, hl0, hl1, le_max_left (g pL y) (g pU y), le_max_right (g pL y) (g pU y)]
  rcases eq_or_lt_of_le (hα.1.trans hα.2) with ha_eq | ha_lt
  · have hα' : α = aL := by linarith only [hα.1, hα.2, ha_eq]
    rw [hα']
    exact (hp_end aL).trans (max_le
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)))
  · set t := (α - aL) / (aU - aL)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα.1) (sub_pos.mpr ha_lt).le
    have ht1 : 0 ≤ 1 - t := by
      have h1 : t ≤ 1 := (div_le_one (sub_pos.mpr ha_lt)).mpr (by linarith only [hα.2])
      linarith only [h1]
    have hα_c : α = (1 - t) * aL + t * aU := by
      dsimp [t]; field_simp [(sub_pos.mpr ha_lt).ne']; ring
    have haff : g p α = (1 - t) * g p aL + t * g p aU := by dsimp [g]; rw [hα_c]; ring
    have hL : g p aL ≤ max (max (g pL aL) (g pL aU)) (max (g pU aL) (g pU aU)) :=
      (hp_end aL).trans (max_le
        ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
    have hU : g p aU ≤ max (max (g pL aL) (g pL aU)) (max (g pU aL) (g pU aU)) :=
      (hp_end aU).trans (max_le
        ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))
    nlinarith only [haff, ht0, ht1, hL, hU]

set_option maxHeartbeats 800000 in
private theorem evalRhoVarABOpt_sound {spec : FiniteCountSpec} {b : Box5Shift}
    {A0Lo BHi : SInt}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hmem : b.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P))
    (heval : evalRhoVarABOpt spec b = some (A0Lo, BHi)) :
    0 < A0Lo.toReal ∧ A0Lo.toReal ≤ BHi.toReal * Mixture.signNoiseBudget P := by
  have hP := hyp.std
  unfold evalRhoVarABOpt at heval
  by_cases hg0 : (spec.valid && Nat.ble 1 spec.n &&
      spec.rhoLo.pos && spec.outer0.pos && spec.outer1.pos &&
      b.pL.pos && b.pU.valid && URat.leVal b.pL b.pU && URat.leVal b.pU ⟨99, 100⟩ &&
      b.alL.valid && b.alU.valid && URat.leVal b.alL b.alU && URat.leVal b.alU ⟨1, 1⟩) = true
  · simp only [hg0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hrl_p⟩, ho0_p⟩, ho1_p⟩, hpL_p⟩, hpU_v⟩, _⟩, _⟩,
      halL_v⟩, halU_v⟩, _⟩, _⟩
    have hrl_v := URat.valid_of_pos hrl_p
    have ho0_v := URat.valid_of_pos ho0_p
    have ho1_v := URat.valid_of_pos ho1_p
    have hpL_v := URat.valid_of_pos hpL_p
    set oneI := DInterval.ofNat 1
    set plI := DInterval.ofURat b.pL
    set puI := DInterval.ofURat b.pU
    set alI := DInterval.ofURat b.alL
    set ahI := DInterval.ofURat b.alU
    set rlI := DInterval.ofURat spec.rhoLo
    set o0I := DInterval.ofURat spec.outer0
    set o1I := DInterval.ofURat spec.outer1
    set vlLo := (probVarBoundsJ b.pL b.pU).1
    by_cases hg1 : (SInt.blt SInt.zero vlLo && (ptJ vlLo).posGuard && SInt.blt SInt.zero rlI.lo &&
        SInt.ble plI.lo puI.hi && SInt.ble alI.lo ahI.hi) = true
    · simp only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      simp only [Bool.and_eq_true] at hg1
      rcases hg1 with ⟨⟨⟨⟨hvl_pos_b, hvl_pg⟩, hrl_pos_b⟩, hplu_b⟩, halh_b⟩
      cases hsqVl : DInterval.sqrtCheckedPos (ptJ vlLo) with
      | none => rw [hsqVl] at heval; cases heval
      | some sqVl =>
        rw [hsqVl] at heval; dsimp only at heval
        set tLo := sqVl.lo
        by_cases hg2 : SInt.blt SInt.zero tLo = true
        · simp only [hg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
          set A0Cand := (DInterval.add
            (DInterval.sub
              (DInterval.mul (ptJ rlI.lo) (DInterval.mul (ptJ vlLo) (ptJ tLo)))
              (ptJ vlLo))
            (DInterval.mulNat 2 (DInterval.sq (ptJ vlLo)))).lo
          by_cases hg3 : SInt.blt SInt.zero A0Cand = true
          · simp only [hg3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heval
            have hA0_pos : 0 < A0Cand.toReal := by
              have h := (SInt.blt_iff_toReal_lt SInt.zero A0Cand).mp hg3
              rwa [SInt.toReal_zero] at h
            refine ⟨hA0_pos, ?_⟩
            set p := (P (Ioi (0 : ℝ)) : ℝ)
            set q := 1 - p
            set v := p * q
            set s := Mixture.signNoiseBudget P
            set h := signScaleH P
            set s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
            set s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
            set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
            set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
            have hp_ioo := hP.real_positive_weight_mem_Ioo
            have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
              simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
            rw [← hp_coe] at hp_ioo
            have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
            have hvl_pos : 0 < vlLo.toReal := by
              have h := (SInt.blt_iff_toReal_lt SInt.zero vlLo).mp hvl_pos_b
              rwa [SInt.toReal_zero] at h
            have hrl_pos : 0 < rlI.lo.toReal := by
              have h := (SInt.blt_iff_toReal_lt SInt.zero rlI.lo).mp hrl_pos_b
              rwa [SInt.toReal_zero] at h
            have htLo_pos : 0 < tLo.toReal := by
              have h := (SInt.blt_iff_toReal_lt SInt.zero tLo).mp hg2
              rwa [SInt.toReal_zero] at h
            have hvl_le_v : vlLo.toReal ≤ v :=
              (probVarBoundsJ_sound hpL_v hpU_v hmem.1).1
            have hv_pos : 0 < v := hvl_pos.trans_le hvl_le_v
            obtain ⟨hsqVl_m, _, _⟩ := DInterval.mem_sqrtCheckedPos hsqVl (ptJ_mem vlLo)
            have ht_le_sqv : tLo.toReal ≤ Real.sqrt v :=
              hsqVl_m.1.trans (Real.sqrt_le_sqrt hvl_le_v)
            have hrl_le_rho : rlI.lo.toReal ≤ thirdAbsoluteMoment P :=
              (DInterval.mem_ofURat hrl_v).1.trans hyp.rho_lo
            -- 1. Lower bound `A0Cand.toReal ≤ rlI.lo.toReal * v * √v - v + 2 * v^2`:
            have hA0_m := (DInterval.mem_add
              (DInterval.mem_sub
                (DInterval.mem_mul (ptJ_mem rlI.lo) (DInterval.mem_mul (ptJ_mem vlLo) (ptJ_mem tLo)))
                (ptJ_mem vlLo))
              (DInterval.mem_mulNat 2 (DInterval.mem_sq (ptJ_mem vlLo)))).1
            push_cast at hA0_m
            have hA0_alg_pos : 0 < rlI.lo.toReal * vlLo.toReal * tLo.toReal - vlLo.toReal +
                2 * vlLo.toReal ^ 2 := by linarith only [hA0_pos, hA0_m]
            have hlin_pos : 0 < rlI.lo.toReal * tLo.toReal - 1 + 2 * vlLo.toReal := by
              have hprod : 0 < vlLo.toReal * (rlI.lo.toReal * tLo.toReal - 1 + 2 * vlLo.toReal) := by
                linarith only [hA0_alg_pos,
                  show vlLo.toReal * (rlI.lo.toReal * tLo.toReal - 1 + 2 * vlLo.toReal) =
                    rlI.lo.toReal * vlLo.toReal * tLo.toReal - vlLo.toReal + 2 * vlLo.toReal ^ 2 by ring]
              exact pos_of_mul_pos_right hprod hvl_pos.le
            have hAv_ge : A0Cand.toReal ≤ rlI.lo.toReal * v * Real.sqrt v - v + 2 * v ^ 2 := by
              have hvt : rlI.lo.toReal * v * tLo.toReal ≤ rlI.lo.toReal * v * Real.sqrt v :=
                mul_le_mul_of_nonneg_left ht_le_sqv (mul_nonneg hrl_pos.le hv_pos.le)
              have hdiff : (rlI.lo.toReal * v * tLo.toReal - v + 2 * v ^ 2) -
                  (rlI.lo.toReal * vlLo.toReal * tLo.toReal - vlLo.toReal + 2 * vlLo.toReal ^ 2) =
                  (v - vlLo.toReal) * (rlI.lo.toReal * tLo.toReal - 1 + 2 * v + 2 * vlLo.toReal) := by
                ring
              have hnn : 0 ≤ (v - vlLo.toReal) *
                  (rlI.lo.toReal * tLo.toReal - 1 + 2 * v + 2 * vlLo.toReal) :=
                mul_nonneg (sub_nonneg.mpr hvl_le_v) (by linarith only [hlin_pos, hv_pos])
              linarith only [hA0_m, hvt, hdiff, hnn]
            -- 2. Convexity lower bound `v * √v + (3 / 2) * √v * s ≤ h^3`:
            have hh2 : h ^ 2 = v + s := by
              have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + p = 1 := by
                dsimp [p]; exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
              rw [signScaleH_sq_eq hP]; unfold Mixture.signTotalVariance
              rw [show (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p by linarith only [hw]]
            have hh_nn : 0 ≤ h := (signScaleH_pos hP).le
            have hh3_lb : v * Real.sqrt v + (3 / 2) * Real.sqrt v * s ≤ h ^ 3 := by
              have hsq_lhs : (v * Real.sqrt v + (3 / 2) * Real.sqrt v * s) ^ 2 =
                  v ^ 3 + 3 * v ^ 2 * s + (9 / 4) * v * s ^ 2 := by
                calc (v * Real.sqrt v + (3 / 2) * Real.sqrt v * s) ^ 2
                    = (Real.sqrt v) ^ 2 * (v + (3 / 2) * s) ^ 2 := by ring
                  _ = v * (v + (3 / 2) * s) ^ 2 := by rw [Real.sq_sqrt hv_pos.le]
                  _ = v ^ 3 + 3 * v ^ 2 * s + (9 / 4) * v * s ^ 2 := by ring
              have hsq_rhs : (h ^ 3) ^ 2 = (v + s) ^ 3 := by
                rw [show (h ^ 3) ^ 2 = (h ^ 2) ^ 3 by ring, hh2]
              have hsq_le : (v * Real.sqrt v + (3 / 2) * Real.sqrt v * s) ^ 2 ≤ (h ^ 3) ^ 2 := by
                rw [hsq_lhs, hsq_rhs]
                have hrem : 0 ≤ (3 / 4) * v * s ^ 2 + s ^ 3 :=
                  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hv_pos.le) (sq_nonneg s))
                    (pow_nonneg hs_nn 3)
                linarith only [hrem,
                  show (v + s) ^ 3 - (v ^ 3 + 3 * v ^ 2 * s + (9 / 4) * v * s ^ 2) =
                    (3 / 4) * v * s ^ 2 + s ^ 3 by ring]
              have hlhs_nn : 0 ≤ v * Real.sqrt v + (3 / 2) * Real.sqrt v * s := by positivity
              have hrhs_nn : 0 ≤ h ^ 3 := pow_nonneg hh_nn 3
              nlinarith only [hsq_le, hlhs_nn, hrhs_nn]
            have hrho_h3_lb : rlI.lo.toReal * (v * Real.sqrt v + (3 / 2) * Real.sqrt v * s) ≤
                thirdAbsoluteMoment P * h ^ 3 :=
              (mul_le_mul_of_nonneg_left hh3_lb hrl_pos.le).trans
                (mul_le_mul_of_nonneg_right hrl_le_rho (pow_nonneg hh_nn 3))
            -- 3. Outward moment upper bound `thirdAbsoluteMoment P * h^3 ≤ v - 2 * v^2 + MHi * s`:
            have hm0_ub : -m0 ≤ spec.outer0.toReal * s0 := by
              have hae : ∀ᵐ x ∂Mixture.negativeSignNoise P,
                  0 ≤ x ^ 3 + spec.outer0.toReal * x ^ 2 := by
                filter_upwards [hyp.outer_bounds.1] with x hx
                have hprod : 0 ≤ x ^ 2 * (x + spec.outer0.toReal) :=
                  mul_nonneg (sq_nonneg x) (by linarith only [hx])
                linarith only [hprod, show x ^ 2 * (x + spec.outer0.toReal) =
                  x ^ 3 + spec.outer0.toReal * x ^ 2 by ring]
              have hint := integral_nonneg_of_ae hae
              rw [integral_add (Mixture.signNoises_integrable_cube hP).1
                ((Mixture.signNoises_integrable_sq hP).1.const_mul _),
                integral_const_mul] at hint
              linarith only [hint]
            have hm1_ub : m1 ≤ spec.outer1.toReal * s1 := by
              have hae : ∀ᵐ x ∂Mixture.positiveSignNoise P,
                  0 ≤ spec.outer1.toReal * x ^ 2 - x ^ 3 := by
                filter_upwards [hyp.outer_bounds.2] with x hx
                have hprod : 0 ≤ x ^ 2 * (spec.outer1.toReal - x) :=
                  mul_nonneg (sq_nonneg x) (by linarith only [hx])
                linarith only [hprod, show x ^ 2 * (spec.outer1.toReal - x) =
                  spec.outer1.toReal * x ^ 2 - x ^ 3 by ring]
              have hint := integral_nonneg_of_ae hae
              rw [integral_sub ((Mixture.signNoises_integrable_sq hP).2.const_mul _)
                (Mixture.signNoises_integrable_cube hP).2,
                integral_const_mul] at hint
              linarith only [hint]
            have hrho_id := rho_mul_signScaleH_cube_eq hP
            change thirdAbsoluteMoment P * h ^ 3 =
              v * (1 - 2 * v) + 3 * v * (s0 + s1) - q * m0 + p * m1 at hrho_id
            have hq_m0 : -q * m0 ≤ q * (spec.outer0.toReal * s0) := by
              have hq_nn : 0 ≤ q := by dsimp [q]; linarith only [hp_ioo.2]
              have hm := mul_le_mul_of_nonneg_left hm0_ub hq_nn
              linarith only [hm, show q * (-m0) = -q * m0 by ring]
            have hp_m1 : p * m1 ≤ p * (spec.outer1.toReal * s1) :=
              mul_le_mul_of_nonneg_left hm1_ub hp_ioo.1.le
            have hlin_s : 3 * v * (s0 + s1) + q * (spec.outer0.toReal * s0) +
                p * (spec.outer1.toReal * s1) =
                ((3 * p + spec.outer0.toReal) * (1 - α) +
                  (3 * (1 - p) + spec.outer1.toReal) * α) * s := by
              have h0 : (1 - p) * s0 = (1 - α) * s := hα0
              have h1 : p * s1 = α * s := hα1
              dsimp [v, q]
              calc 3 * (p * (1 - p)) * (s0 + s1) + (1 - p) * (spec.outer0.toReal * s0) +
                    p * (spec.outer1.toReal * s1)
                  = (3 * p + spec.outer0.toReal) * ((1 - p) * s0) +
                      (3 * (1 - p) + spec.outer1.toReal) * (p * s1) := by ring
                _ = ((3 * p + spec.outer0.toReal) * (1 - α) +
                      (3 * (1 - p) + spec.outer1.toReal) * α) * s := by rw [h0, h1]; ring
            have hrho_h3_ub : thirdAbsoluteMoment P * h ^ 3 ≤
                v - 2 * v ^ 2 +
                  ((3 * p + spec.outer0.toReal) * (1 - α) +
                    (3 * (1 - p) + spec.outer1.toReal) * α) * s := by
              linarith only [hrho_id, hq_m0, hp_m1, hlin_s,
                show v * (1 - 2 * v) = v - 2 * v ^ 2 by ring]
            -- 4. Bound `(3 p + o0)(1 - α) + (3 (1 - p) + o1) α ≤ MHi.toReal`:
            have hone : oneI.mem 1 := by simpa [oneI] using DInterval.mem_ofNat 1
            have ho0_m := DInterval.mem_ofURat ho0_v
            have ho1_m := DInterval.mem_ofURat ho1_v
            have hp_box : p ∈ Icc plI.lo.toReal puI.hi.toReal :=
              ⟨(DInterval.mem_ofURat hpL_v).1.trans hmem.1.1,
               hmem.1.2.trans (DInterval.mem_ofURat hpU_v).2⟩
            have hα_box : α ∈ Icc alI.lo.toReal ahI.hi.toReal :=
              ⟨(DInterval.mem_ofURat halL_v).1.trans hmem.2.2.1.1,
               hmem.2.2.1.2.trans (DInterval.mem_ofURat halU_v).2⟩
            set m00 := evalRhoVarMCornerHi oneI o0I o1I plI.lo alI.lo
            set m01 := evalRhoVarMCornerHi oneI o0I o1I plI.lo ahI.hi
            set m10 := evalRhoVarMCornerHi oneI o0I o1I puI.hi alI.lo
            set m11 := evalRhoVarMCornerHi oneI o0I o1I puI.hi ahI.hi
            set MHi := SInt.max (SInt.max m00 m01) (SInt.max m10 m11)
            have hMHi_ge : (3 * p + spec.outer0.toReal) * (1 - α) +
                (3 * (1 - p) + spec.outer1.toReal) * α ≤ MHi.toReal := by
              have hbm := rho_var_bilinear_max (o0 := spec.outer0.toReal)
                (o1 := spec.outer1.toReal) hp_box hα_box
              dsimp [MHi]
              rw [SInt.toReal_max, SInt.toReal_max, SInt.toReal_max]
              exact hbm.trans (max_le_max
                (max_le_max (evalRhoVarMCornerHi_ge hone ho0_m ho1_m _ _)
                  (evalRhoVarMCornerHi_ge hone ho0_m ho1_m _ _))
                (max_le_max (evalRhoVarMCornerHi_ge hone ho0_m ho1_m _ _)
                  (evalRhoVarMCornerHi_ge hone ho0_m ho1_m _ _)))
            have hBHi_m := (DInterval.mem_sub (ptJ_mem MHi)
              (DInterval.mem_divNat
                (DInterval.mem_mulNat 3 (DInterval.mem_mul (ptJ_mem rlI.lo) (ptJ_mem tLo)))
                (by decide : 1 ≤ 2))).2
            push_cast at hBHi_m
            have hcoef_le : ((3 * p + spec.outer0.toReal) * (1 - α) +
                (3 * (1 - p) + spec.outer1.toReal) * α) -
                (3 / 2) * rlI.lo.toReal * Real.sqrt v ≤
                (DInterval.sub (ptJ MHi)
                  (DInterval.divNat
                    (DInterval.mulNat 3 (DInterval.mul (ptJ rlI.lo) (ptJ tLo))) 2)).hi.toReal := by
              have ht_mul : (3 / 2) * rlI.lo.toReal * tLo.toReal ≤
                  (3 / 2) * rlI.lo.toReal * Real.sqrt v :=
                mul_le_mul_of_nonneg_left ht_le_sqv (by positivity)
              linarith only [hMHi_ge, ht_mul, hBHi_m,
                show 3 * (rlI.lo.toReal * tLo.toReal) / 2 =
                  (3 / 2) * rlI.lo.toReal * tLo.toReal by ring]
            have hs_mul := mul_le_mul_of_nonneg_right hcoef_le hs_nn
            linarith only [hAv_ge, hrho_h3_lb, hrho_h3_ub, hs_mul,
              show rlI.lo.toReal * (v * Real.sqrt v + (3 / 2) * Real.sqrt v * s) =
                rlI.lo.toReal * v * Real.sqrt v + (3 / 2) * rlI.lo.toReal * Real.sqrt v * s by ring,
              show (((3 * p + spec.outer0.toReal) * (1 - α) +
                  (3 * (1 - p) + spec.outer1.toReal) * α) -
                  (3 / 2) * rlI.lo.toReal * Real.sqrt v) * s =
                ((3 * p + spec.outer0.toReal) * (1 - α) +
                  (3 * (1 - p) + spec.outer1.toReal) * α) * s -
                (3 / 2) * rlI.lo.toReal * Real.sqrt v * s by ring]
          · simp only [hg3, Bool.not_false, ↓reduceIte] at heval; cases heval
        · simp only [hg2, Bool.not_false, ↓reduceIte] at heval; cases heval
    · simp only [hg1, Bool.not_false, ↓reduceIte] at heval; cases heval
  · simp only [hg0, Bool.not_false, ↓reduceIte] at heval; cases heval

theorem checkRhoVarEmptyLeaf_sound {spec : FiniteCountSpec} {b : Box5Shift}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hmem : b.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P))
    (hchk : checkRhoVarEmptyLeaf spec b = true) :
    False := by
  unfold checkRhoVarEmptyLeaf at hchk
  rw [Bool.and_eq_true] at hchk
  obtain ⟨hlamU_v, hchk⟩ := hchk
  cases heval : evalRhoVarABOpt spec b with
  | none => rw [heval] at hchk; cases hchk
  | some pAB =>
    rcases pAB with ⟨A0Lo, BHi⟩
    rw [heval] at hchk; dsimp only at hchk
    obtain ⟨hA0_pos, hAB⟩ := evalRhoVarABOpt_sound hyp hα0 hα1 hmem heval
    have hs_nn := Mixture.signNoiseBudget_nonneg P
    rw [Bool.or_eq_true] at hchk
    rcases hchk with hB_np | hfl_gt
    · have hle0 := (SInt.ble_iff_toReal_le BHi SInt.zero).mp hB_np
      rw [SInt.toReal_zero] at hle0
      have hprod_np : BHi.toReal * Mixture.signNoiseBudget P ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle0 hs_nn
      linarith only [hA0_pos, hAB, hprod_np]
    · rw [Bool.and_eq_true] at hfl_gt
      obtain ⟨hB_pg, hlt_b⟩ := hfl_gt
      have hB_pos : 0 < BHi.toReal := (DInterval.posGuard_iff (ptJ BHi)).mp hB_pg
      have hs_lb : A0Lo.toReal / BHi.toReal ≤ Mixture.signNoiseBudget P :=
        (div_le_iff₀ hB_pos).mpr (by linarith only [hAB,
          show BHi.toReal * Mixture.signNoiseBudget P = Mixture.signNoiseBudget P * BHi.toReal by ring])
      have hlam_lb : (spec.n : ℝ) * (A0Lo.toReal / BHi.toReal) ≤
          (spec.n : ℝ) * Mixture.signNoiseBudget P :=
        mul_le_mul_of_nonneg_left hs_lb (Nat.cast_nonneg spec.n)
      have hfl_m := (DInterval.mem_mulNat spec.n
        (DInterval.mem_divPos hB_pg (ptJ_mem A0Lo) (ptJ_mem BHi))).1
      have hlt := (SInt.blt_iff_toReal_lt (DInterval.ofURat b.lamU).hi _).mp hlt_b
      have hhi_m := (DInterval.mem_ofURat hlamU_v).2
      linarith only [hmem.2.1.2, hhi_m, hlt, hfl_m, hlam_lb]

theorem checkRhoVarFloor_sound {spec : FiniteCountSpec} {b : Box5Shift} {lamFloor : URat}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hmem : b.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
      α u (canonicalNegInward P))
    (hchk : checkRhoVarFloor spec b lamFloor = true) :
    ({ b with lamL := lamFloor } : Box5Shift).mem (P (Ioi (0 : ℝ)) : ℝ)
      ((spec.n : ℝ) * Mixture.signNoiseBudget P) α u (canonicalNegInward P) := by
  unfold checkRhoVarFloor at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, hfl_v⟩, _⟩, _⟩, hchk⟩
  cases heval : evalRhoVarABOpt spec b with
  | none => rw [heval] at hchk; cases hchk
  | some pAB =>
    rcases pAB with ⟨A0Lo, BHi⟩
    rw [heval] at hchk; dsimp only at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hB_pg, hble⟩ := hchk
    obtain ⟨_, hAB⟩ := evalRhoVarABOpt_sound hyp hα0 hα1 hmem heval
    have hB_pos : 0 < BHi.toReal := (DInterval.posGuard_iff (ptJ BHi)).mp hB_pg
    have hs_lb : A0Lo.toReal / BHi.toReal ≤ Mixture.signNoiseBudget P :=
      (div_le_iff₀ hB_pos).mpr (by linarith only [hAB,
        show BHi.toReal * Mixture.signNoiseBudget P = Mixture.signNoiseBudget P * BHi.toReal by ring])
    have hlam_lb : (spec.n : ℝ) * (A0Lo.toReal / BHi.toReal) ≤
        (spec.n : ℝ) * Mixture.signNoiseBudget P :=
      mul_le_mul_of_nonneg_left hs_lb (Nat.cast_nonneg spec.n)
    have hfl_m := (DInterval.mem_mulNat spec.n
      (DInterval.mem_divPos hB_pg (ptJ_mem A0Lo) (ptJ_mem BHi))).1
    have hle := (SInt.ble_iff_toReal_le (DInterval.ofURat lamFloor).hi _).mp hble
    have hfl_hi := (DInterval.mem_ofURat hfl_v).2
    exact ⟨hmem.1, ⟨hfl_hi.trans (hle.trans (hfl_m.trans hlam_lb)), hmem.2.1.2⟩, hmem.2.2⟩

/-! ## Hybrid `SlimCountTreeJ` Delegating Pure Subtrees to `FiniteCountFast` -/

/-- Hybrid count tree wrapping pure `SlimCountTree` subtrees directly via `.slim` while supporting
`EMPTY_JOINT_INWARD_MOMENT`, `EMPTY_ACQUIRED_RHO_VARIANCE`, and `lamFloor` leaves. -/
inductive SlimCountTreeJ where
  | slim (t : SlimCountTree)
  | leafJointInward
  | leafRhoVarEmpty
  | leafRhoFloor (lamFloor : URat) (sc : SlimLeafCert)
  | split (axis : Nat) (left right : SlimCountTreeJ)

/-- Evaluates a `SlimCountTreeJ` subtree `(k, curBox, t)`. -/
def checkJointSubtreeFast (sqrtNOpt : Option DInterval) (pCache : ProbSlabCache)
    (spec : FiniteCountSpec) (k : Nat) (curBox : Box5Shift) : SlimCountTreeJ → Bool
  | .slim t => checkSlimSubtreeFast sqrtNOpt pCache spec k curBox t
  | .leafJointInward => checkJointInwardLeaf spec curBox
  | .leafRhoVarEmpty => checkRhoVarEmptyLeaf spec curBox
  | .leafRhoFloor lamFloor sc =>
    if checkRhoVarFloor spec curBox lamFloor then
      checkSlimSubtreeFast sqrtNOpt pCache spec k { curBox with lamL := lamFloor } (.leaf sc)
    else false
  | .split axis left right =>
    match splitBox5ShiftMidF curBox axis with
    | none => false
    | some (lBox, rBox) =>
      if Nat.beq axis 0 then
        forceProbSlabCacheCPS (buildProbSlabCache spec.n lBox.pL lBox.pU) fun lCache =>
          forceCountBool (checkJointSubtreeFast sqrtNOpt lCache spec k lBox left) fun okL =>
            if okL then
              forceProbSlabCacheCPS (buildProbSlabCache spec.n rBox.pL rBox.pU) fun rCache =>
                checkJointSubtreeFast sqrtNOpt rCache spec k rBox right
            else false
      else
        forceCountBool (checkJointSubtreeFast sqrtNOpt pCache spec k lBox left) fun okL =>
          if okL then checkJointSubtreeFast sqrtNOpt pCache spec k rBox right else false

/-- Subtree composition along any non-probability axis (`axis ≠ 0`) for `SlimCountTreeJ`. -/
theorem checkJointSubtreeFast_split_non0 {sqrtNOpt : Option DInterval} {pCache : ProbSlabCache}
    {spec : FiniteCountSpec} {k : Nat} {curBox lBox rBox : Box5Shift}
    {axis : Nat} {left right : SlimCountTreeJ}
    (hax : Nat.beq axis 0 = false)
    (hsp : splitBox5ShiftMidF curBox axis = some (lBox, rBox))
    (hL : checkJointSubtreeFast sqrtNOpt pCache spec k lBox left = true)
    (hR : checkJointSubtreeFast sqrtNOpt pCache spec k rBox right = true) :
    checkJointSubtreeFast sqrtNOpt pCache spec k curBox (.split axis left right) = true := by
  unfold checkJointSubtreeFast
  rw [hsp, hax]
  simp only [Bool.false_eq_true, ↓reduceIte, forceCountBool_eq, hL, hR]

/-- Subtree composition along the probability axis (`axis = 0`) for `SlimCountTreeJ`. -/
theorem checkJointSubtreeFast_split_ax0 {sqrtNOpt : Option DInterval}
    {pCache lCache rCache : ProbSlabCache}
    {spec : FiniteCountSpec} {k : Nat} {curBox lBox rBox : Box5Shift}
    {left right : SlimCountTreeJ}
    (hsp : splitBox5ShiftMidF curBox 0 = some (lBox, rBox))
    (hlc : lCache = buildProbSlabCache spec.n lBox.pL lBox.pU)
    (hrc : rCache = buildProbSlabCache spec.n rBox.pL rBox.pU)
    (hL : checkJointSubtreeFast sqrtNOpt lCache spec k lBox left = true)
    (hR : checkJointSubtreeFast sqrtNOpt rCache spec k rBox right = true) :
    checkJointSubtreeFast sqrtNOpt pCache spec k curBox (.split 0 left right) = true := by
  unfold checkJointSubtreeFast
  rw [hsp]
  change (if true then _ else _) = true
  simp only [↓reduceIte, forceProbSlabCacheCPS_eq, forceCountBool_eq, ← hlc, ← hrc, hL, hR]

def checkJointRootsAux (sqrtNOpt : Option DInterval) (rootCache : ProbSlabCache)
    (spec : FiniteCountSpec) (rootBox : Box5Shift) : Nat → List SlimCountTreeJ → Bool
  | k, [] => Nat.beq k (Nat.add spec.n 1)
  | k, t :: ts =>
    if Nat.ble k spec.n then
      forceCountBool (checkJointSubtreeFast sqrtNOpt rootCache spec k rootBox t) fun ok =>
        if ok then
          forceCountNat (Nat.add k 1) fun k1 =>
            checkJointRootsAux sqrtNOpt rootCache spec rootBox k1 ts
        else false
    else false

theorem checkJointRootsFast_cons {sqrtNOpt : Option DInterval} {rootCache : ProbSlabCache}
    {spec : FiniteCountSpec} {rootBox : Box5Shift} {k k1 : Nat}
    {t : SlimCountTreeJ} {ts : List SlimCountTreeJ}
    (hle : Nat.ble k spec.n = true)
    (hk1 : Nat.add k 1 = k1)
    (ht : checkJointSubtreeFast sqrtNOpt rootCache spec k rootBox t = true)
    (hts : checkJointRootsAux sqrtNOpt rootCache spec rootBox k1 ts = true) :
    checkJointRootsAux sqrtNOpt rootCache spec rootBox k (t :: ts) = true := by
  unfold checkJointRootsAux
  simp only [hle, ↓reduceIte, forceCountBool_eq, ht, forceCountNat_eq, hk1, hts]

/-- Strict C++ kernel-fast verifier for `SlimCountTreeJ` forests. -/
def checkJointCountForestFast (spec : FiniteCountSpec) (roots : List SlimCountTreeJ) : Bool :=
  forceCountBool spec.valid fun sv =>
    sv &&
    Nat.beq roots.length (Nat.add spec.n 1) &&
    forceOptDICPS (sqrtCheckedF (DInterval.ofNat spec.n)) fun sqrtNOpt =>
      let rootBox := spec.rootBoxShift
      forceProbSlabCacheCPS (buildProbSlabCache spec.n rootBox.pL rootBox.pU) fun rootCache =>
        checkJointRootsAux sqrtNOpt rootCache spec rootBox 0 roots

theorem checkJointCountForestFast_of_parts {spec : FiniteCountSpec} {roots : List SlimCountTreeJ}
    {sqrtNOpt : Option DInterval} {rootCache : ProbSlabCache}
    (hsv : spec.valid = true)
    (hlen : Nat.beq roots.length (Nat.add spec.n 1) = true)
    (hsq : sqrtNOpt = sqrtCheckedF (DInterval.ofNat spec.n))
    (hrc : rootCache = buildProbSlabCache spec.n spec.rootBoxShift.pL spec.rootBoxShift.pU)
    (hroots : checkJointRootsAux sqrtNOpt rootCache spec spec.rootBoxShift 0 roots = true) :
    checkJointCountForestFast spec roots = true := by
  unfold checkJointCountForestFast
  simp only [forceCountBool_eq, hsv, hlen, Bool.true_and, forceOptDICPS_eq,
    forceProbSlabCacheCPS_eq, ← hsq, ← hrc, hroots]

private theorem ownMgfUpperListNDIF_eqJ (ownZs : List Nat) (n k : Nat)
    (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) :
    ownMgfUpperListNDIF ownZs n k hiI qLo plLo o0 a1 alI ahI uhI =
      ownMgfUpperListNDI ownZs n k hiI qLo plLo o0 a1 alI ahI uhI := by
  unfold ownMgfUpperListNDIF ownMgfUpperListNDI
  simp only [ownMgfUpperNLoopDIF_eq]

private theorem incomingLoopSelNDIF_eqJ {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (n k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (selProds : Nat → List IncMgfProd) (rem : Nat) :
    ∀ j : Nat,
      incomingLoopSelNDIF expTbl pCache n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV
          (fun idx => (selProds idx).map (mkPrepMgfProd n alI ahI)) rem j =
        incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV selProds rem j := by
  induction rem with
  | zero => intro _; rfl
  | succ rem' ih =>
    intro j
    unfold incomingLoopSelNDIF incomingLoopSelNDI
    simp only [forceCountSInt_eq, forceCountDI_eq, forceCountNat_eq, id_eq,
      forceOptSInt_eq, sqrtCheckedF_eq, evalIncMgfNCandsF_eq hexp, ih, getMassBoundsCached_eq hpc]
    convert rfl

private theorem incomingPerCountSlimNDIF_eqJ {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (incZs : List Nat) (mgfHorizon : Nat) (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    incomingPerCountSlimNDIF incZs mgfHorizon phi0DI expTbl pCache n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh =
      incomingPerCountSlimNDI incZs mgfHorizon n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh := by
  unfold incomingPerCountSlimNDIF incomingPerCountSlimNDI
  rw [forceCountDI_eq]
  dsimp only
  cases ({ lo := nVl.lo, hi := nVh.hi } : DInterval).posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [buildIncProductsNDIF_eq]
    cases buildIncProductsNDI n hiI (DInterval.sub (DInterval.ofNat 1) ⟨puI.hi, puI.hi⟩)
        ⟨plI.lo, plI.lo⟩ o0 a1 ulI uhI incZs with
    | none => rfl
    | some prods =>
      dsimp only
      rw [prepMgfProdsCPS_eq]
      have hmap :
          (fun j => if Nat.ble (Nat.sub j k) mgfHorizon then prods.map (mkPrepMgfProd n alI ahI) else []) =
            (fun j => (if Nat.ble (Nat.sub j k) mgfHorizon then prods else []).map (mkPrepMgfProd n alI ahI)) := by
        funext j; split_ifs <;> rfl
      rw [hmap, incomingLoopSelNDIF_eqJ hexp hpc]
      cases incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I
          ⟨nVl.lo, nVh.hi⟩ (fun j => if Nat.ble (Nat.sub j k) mgfHorizon then prods else [])
          (Nat.sub n k) (Nat.add k 1) with
      | none => rfl
      | some triple =>
        rcases triple with ⟨incR, incL, incLip⟩
        simp only [forceCountSInt_eq, forceCountDI_eq, sqrtCheckedF_eq, expNegNonnegCheckedF_eq]
        convert rfl

private theorem checkSlimLeafStage4DIF_eqJ {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (pL pU : URat) (mode : FiniteLeafMode)
    (pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1 : DInterval)
    (a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS : SInt) :
    checkSlimLeafStage4DIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec k pL pU mode
        (DInterval.ofURat pL) (DInterval.ofURat pU) pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS =
      checkSlimLeafStage4DI ownZs incZs mgfHorizon useCent spec k pL pU mode
        (DInterval.ofURat pL) (DInterval.ofURat pU) pI vlLo vhHi loI hiI lamI alI ahI alphaI ulI uhI sI s0 s1 o0 o1
        a0lS a0S a1S o0S o1S dS dCapS h3Hi h3Lo rhoLoS c0uS c1uS := by
  unfold checkSlimLeafStage4DIF checkSlimLeafStage4DI
  simp only [forceCountDI_eq, forceCountSInt_eq, forceOptSInt_eq,
    getMassBoundsCached_eq hpc, getCumHiCached_eq hpc,
    ownMgfUpperListNDIF_eqJ, incomingPerCountSlimNDIF_eqJ hexp hpc, normalLowerAnyDIF_eq,
    centeredBinomGaussNDIF_eq hpc, checkFiniteLeafStage4ModeDIF_eq]
  convert rfl

private theorem checkSlimLeafStage3DIF_eqJ {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert)
    (pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI : DInterval)
    (srLo srHi dCapS : SInt) :
    checkSlimLeafStage3DIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec k b cert
        (DInterval.ofURat b.pL) (DInterval.ofURat b.pU) pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS =
      checkSlimLeafStage3DI ownZs incZs mgfHorizon useCent spec k b cert
        (DInterval.ofURat b.pL) (DInterval.ofURat b.pU) pI vlI vhI loI hiI lamI alI ahI alphaI ulI uhI sI srLo srHi dCapS := by
  unfold checkSlimLeafStage3DIF checkSlimLeafStage3DI
  simp only [forceCountSInt_eq, forceCountDI_eq, forceOptDICPS_eq, sqrtCheckedF_eq, fastPowDI_eq,
    sharpGatesPosDIF_eq, sharpLowerPrepDIF_eq, applyMonoSharpCutsDIF_eq, applySharpCutsDIF_eq,
    boxSharpLowerPrepDIF_eq, boundedCubicLoDIF_eq, cubicUpperHiDIF_eq,
    checkSlimLeafStage4DIF_eqJ hexp hpc]
  convert rfl

private theorem checkSlimLeafDIF_eqJ {expTbl : List (Option DInterval)} {pCache : ProbSlabCache}
    (hexp : ExpNegTblValid expTbl) (hpc : pCache.Valid)
    (ownZs incZs : List Nat) (mgfHorizon : Nat) (useCent : Bool)
    (spec : FiniteCountSpec) (k : Nat) (b : Box5Shift) (cert : FiniteLeafCert) :
    checkSlimLeafDIF ownZs incZs mgfHorizon useCent
        phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache spec.valid spec k b cert =
      checkSlimLeafDI ownZs incZs mgfHorizon useCent spec k b cert := by
  unfold checkSlimLeafDIF checkSlimLeafDI
  simp only [forceCountDI_eq, forceCountSInt_eq, stage1ContractDIF_eq, sqrtCheckedF_eq,
    forceOptSInt_eq, checkSlimLeafStage3DIF_eqJ hexp hpc]
  convert rfl

private theorem checkSlimTreeAuxF_soundJ {spec : FiniteCountSpec}
    (hsv : spec.valid = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {k : Nat} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {expTbl : List (Option DInterval)} (hexp : ExpNegTblValid expTbl) :
    ∀ (tree : SlimCountTree) {curBox : Box5Shift} {pCache : ProbSlabCache},
      pCache.Valid →
      curBox.commonValid →
      curBox.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
        α u (canonicalNegInward P) →
      checkSlimTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n)) quarticKDI sigma10DI
        expTbl pCache true spec k curBox tree = true →
      Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal
  | .leaf sc, curBox, pCache, hpc, _, hmem, htree => by
    unfold checkSlimTreeAuxF at htree
    rw [forceCountBool_eq, id_eq, ← hsv, checkSlimLeafDIF_eqJ hexp hpc, hsv] at htree
    exact checkSlimLeafDI_sound hyp hα0 hα1 hku hmem htree
  | .split axis left right, curBox, pCache, hpc, hcv, hmem, htree => by
    unfold checkSlimTreeAuxF at htree
    rw [splitBox5ShiftMidF_eq] at htree
    cases hsp : splitBox5ShiftMid curBox axis with
    | none => rw [hsp] at htree; simp at htree
    | some pair =>
      rcases pair with ⟨lBox, rBox⟩
      rw [hsp] at htree; dsimp only at htree
      obtain ⟨hcvL, hcvR, hor⟩ := splitBox5ShiftMid_sound hcv hmem hsp
      cases hax : Nat.beq axis 0 with
      | false =>
        rw [hax] at htree
        simp only [Bool.false_eq_true, ↓reduceIte, forceCountBool_eq] at htree
        cases hokL : checkSlimTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
            quarticKDI sigma10DI expTbl pCache true spec k lBox left with
        | false => rw [hokL] at htree; simp at htree
        | true =>
          rw [hokL] at htree; simp only [↓reduceIte] at htree
          rcases hor with hmemL | hmemR
          · exact checkSlimTreeAuxF_soundJ hsv hyp hα0 hα1 hku hexp left hpc hcvL hmemL hokL
          · exact checkSlimTreeAuxF_soundJ hsv hyp hα0 hα1 hku hexp right hpc hcvR hmemR htree
      | true =>
        rw [hax] at htree
        simp only [↓reduceIte, forceProbSlabCacheCPS_eq, forceCountBool_eq] at htree
        cases hokL : checkSlimTreeAuxF phi0DI (DInterval.sqrtChecked (DInterval.ofNat spec.n))
            quarticKDI sigma10DI expTbl (buildProbSlabCache spec.n lBox.pL lBox.pU)
            true spec k lBox left with
        | false => rw [hokL] at htree; simp at htree
        | true =>
          rw [hokL] at htree; simp only [↓reduceIte] at htree
          rcases hor with hmemL | hmemR
          · exact checkSlimTreeAuxF_soundJ hsv hyp hα0 hα1 hku hexp left
              (buildProbSlabCache_valid _ _ _) hcvL hmemL hokL
          · exact checkSlimTreeAuxF_soundJ hsv hyp hα0 hα1 hku hexp right
              (buildProbSlabCache_valid _ _ _) hcvR hmemR htree

private theorem checkJointSubtreeFast_sound {spec : FiniteCountSpec}
    (hsv : spec.valid = true)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {k : Nat} {α u : ℝ}
    (hα0 : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hα1 : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hku : (spec.n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u) :
    ∀ (tree : SlimCountTreeJ) {curBox : Box5Shift} {pCache : ProbSlabCache},
      pCache.Valid →
      curBox.commonValid →
      curBox.mem (P (Ioi (0 : ℝ)) : ℝ) ((spec.n : ℝ) * Mixture.signNoiseBudget P)
        α u (canonicalNegInward P) →
      checkJointSubtreeFast (DInterval.sqrtChecked (DInterval.ofNat spec.n)) pCache
        spec k curBox tree = true →
      Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal
  | .slim t, curBox, pCache, hpc, hcv, hmem, htree => by
    unfold checkJointSubtreeFast checkSlimSubtreeFast at htree
    rw [globalPhi0F_eq, globalQuarticKF_eq, globalSigma10F_eq] at htree
    exact checkSlimTreeAuxF_soundJ hsv hyp hα0 hα1 hku globalExpNegTbl_valid t hpc hcv hmem htree
  | .leafJointInward, curBox, _, _, _, hmem, htree => by
    unfold checkJointSubtreeFast at htree
    exact False.elim (checkJointInwardLeaf_sound hyp hα0 hα1 hmem htree)
  | .leafRhoVarEmpty, curBox, _, _, _, hmem, htree => by
    unfold checkJointSubtreeFast at htree
    exact False.elim (checkRhoVarEmptyLeaf_sound hyp hα0 hα1 hmem htree)
  | .leafRhoFloor lamFloor sc, curBox, pCache, hpc, _, hmem, htree => by
    unfold checkJointSubtreeFast at htree
    cases hfl : checkRhoVarFloor spec curBox lamFloor with
    | false => rw [hfl] at htree; simp at htree
    | true =>
      rw [hfl] at htree; simp only [↓reduceIte] at htree
      have hmem' := checkRhoVarFloor_sound hyp hα0 hα1 hmem hfl
      unfold checkSlimSubtreeFast checkSlimTreeAuxF at htree
      rw [globalPhi0F_eq, globalQuarticKF_eq, globalSigma10F_eq, forceCountBool_eq, id_eq,
        ← hsv, checkSlimLeafDIF_eqJ globalExpNegTbl_valid hpc, hsv] at htree
      exact checkSlimLeafDI_sound hyp hα0 hα1 hku hmem' htree
  | .split axis left right, curBox, pCache, hpc, hcv, hmem, htree => by
    unfold checkJointSubtreeFast at htree
    rw [splitBox5ShiftMidF_eq] at htree
    cases hsp : splitBox5ShiftMid curBox axis with
    | none => rw [hsp] at htree; simp at htree
    | some pair =>
      rcases pair with ⟨lBox, rBox⟩
      rw [hsp] at htree; dsimp only at htree
      obtain ⟨hcvL, hcvR, hor⟩ := splitBox5ShiftMid_sound hcv hmem hsp
      cases hax : Nat.beq axis 0 with
      | false =>
        rw [hax] at htree
        simp only [Bool.false_eq_true, ↓reduceIte, forceCountBool_eq] at htree
        cases hokL : checkJointSubtreeFast (DInterval.sqrtChecked (DInterval.ofNat spec.n))
            pCache spec k lBox left with
        | false => rw [hokL] at htree; simp at htree
        | true =>
          rw [hokL] at htree; simp only [↓reduceIte] at htree
          rcases hor with hmemL | hmemR
          · exact checkJointSubtreeFast_sound hsv hyp hα0 hα1 hku left hpc hcvL hmemL hokL
          · exact checkJointSubtreeFast_sound hsv hyp hα0 hα1 hku right hpc hcvR hmemR htree
      | true =>
        rw [hax] at htree
        simp only [↓reduceIte, forceProbSlabCacheCPS_eq, forceCountBool_eq] at htree
        cases hokL : checkJointSubtreeFast (DInterval.sqrtChecked (DInterval.ofNat spec.n))
            (buildProbSlabCache spec.n lBox.pL lBox.pU) spec k lBox left with
        | false => rw [hokL] at htree; simp at htree
        | true =>
          rw [hokL] at htree; simp only [↓reduceIte] at htree
          rcases hor with hmemL | hmemR
          · exact checkJointSubtreeFast_sound hsv hyp hα0 hα1 hku left
              (buildProbSlabCache_valid _ _ _) hcvL hmemL hokL
          · exact checkJointSubtreeFast_sound hsv hyp hα0 hα1 hku right
              (buildProbSlabCache_valid _ _ _) hcvR hmemR htree

private theorem checkJointRootsAux_sound (spec : FiniteCountSpec) (rootBox : Box5Shift)
    (rootCache : ProbSlabCache) :
    ∀ (idx : Nat) (roots : List SlimCountTreeJ) (k : Nat),
      idx ≤ k → k ≤ spec.n →
      checkJointRootsAux (DInterval.sqrtChecked (DInterval.ofNat spec.n)) rootCache
        spec rootBox idx roots = true →
      ∃ t : SlimCountTreeJ,
        checkJointSubtreeFast (DInterval.sqrtChecked (DInterval.ofNat spec.n)) rootCache
          spec k rootBox t = true
  | idx, [], k, hge, hle, haux => by
    unfold checkJointRootsAux at haux
    have heq := Nat.eq_of_beq_eq_true haux
    change idx = spec.n + 1 at heq
    omega
  | idx, t :: ts, k, hge, hle, haux => by
    unfold checkJointRootsAux at haux
    have hble : Nat.ble idx spec.n = true := Nat.ble_eq_true_of_le (hge.trans hle)
    rw [hble] at haux
    simp only [↓reduceIte, forceCountBool_eq, forceCountNat_eq] at haux
    cases hok : checkJointSubtreeFast (DInterval.sqrtChecked (DInterval.ofNat spec.n)) rootCache
        spec idx rootBox t with
    | false => rw [hok] at haux; simp at haux
    | true =>
      rw [hok] at haux; simp only [↓reduceIte] at haux
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact ⟨t, hok⟩
      · exact checkJointRootsAux_sound spec rootBox rootCache (idx + 1) ts k hlt hle haux

/-- End-to-end `≤ spec.scoreCap.toReal` soundness theorem for `checkJointCountForestFast`. -/
theorem checkJointCountForestFast_sound {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List SlimCountTreeJ}
    (hforest : checkJointCountForestFast spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) ≤ spec.scoreCap.toReal := by
  unfold checkJointCountForestFast at hforest
  simp only [forceCountBool_eq, forceOptDICPS_eq, sqrtCheckedF_eq, forceProbSlabCacheCPS_eq] at hforest
  cases hsv : spec.valid with
  | false => rw [hsv] at hforest; simp at hforest
  | true =>
    rw [hsv] at hforest
    simp only [Bool.true_and, Bool.and_eq_true] at hforest
    rcases hforest with ⟨_, hroots⟩
    obtain ⟨hroot_cv, k, α, u, hk_le_n, hα0, hα1, hku, hroot_mem⟩ :=
      finite_rootBox_witness hsv hyp
    obtain ⟨t, ht_ok⟩ := checkJointRootsAux_sound spec spec.rootBoxShift
      (buildProbSlabCache spec.n spec.rootBoxShift.pL spec.rootBoxShift.pU) 0 roots k
      (Nat.zero_le k) hk_le_n hroots
    exact checkJointSubtreeFast_sound hsv hyp hα0 hα1 hku t
      (buildProbSlabCache_valid _ _ _) hroot_cv hroot_mem ht_ok

/-- Strict `< esseenConstant` soundness theorem for `checkJointCountForestFast`. -/
theorem checkJointCountForestFast_lt_esseenConstant {spec : FiniteCountSpec}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (hyp : FiniteCountHyp spec P H)
    {roots : List SlimCountTreeJ}
    (hcap_lt : URat.leVal spec.scoreCap ⟨409732183701, 1000000000000⟩ = true)
    (hforest : checkJointCountForestFast spec roots = true) :
    Real.sqrt (spec.n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P spec.n H - gaussianCDF (H / Real.sqrt (spec.n : ℝ))) < esseenConstant := by
  have hle := checkJointCountForestFast_sound hyp hforest
  have hspec_v : spec.valid = true := by
    unfold checkJointCountForestFast at hforest
    simp only [forceCountBool_eq] at hforest
    cases hsv : spec.valid
    · rw [hsv] at hforest; simp at hforest
    · rfl
  obtain ⟨_, _, hcap_v, _⟩ := finite_spec_valid_props hspec_v
  have hcap_le : spec.scoreCap.toReal ≤ (409732183701 / 1000000000000 : ℝ) :=
    (URat.toReal_le_of_leVal hcap_v rfl hcap_lt).trans_eq (by unfold URat.toReal; norm_num)
  exact (hle.trans hcap_le).trans_lt esseenConstant_gt_409732183701_div_1000000000000

end FiniteCountJoint

end BerryEsseen

end
