module

public import BerryEsseen.Certificates.FiniteCountHelpers

/-!
# Probabilistic & Bernstein Leaf Soundness Helpers for `checkFiniteCountForest`

Proves real soundness for the general-`n` probabilistic envelopes and degree-4 Bernstein
outgoing-quartic / Farkas dual checks in `BerryEsseen.Certificates.FiniteCountDefs`:

1. **General-`n` MGF maximization and own-count Chernoff bound** (`maxMgfNHiDI_sound`,
   `ownMgfUpperNDI_sound`).
2. **General-`n` incoming per-count hybrid Cantelli / Chernoff / Gaussian-drift envelope**
   (`incomingPerCountNDI_sound`).
3. **General-`n` centered Binomial–Gaussian MVT envelope** (`centeredBinomGaussNDI_sound`).
4. **General-`n` single-event outgoing witness bound** (`ownCdfSingleNDI_sound`).
5. **General-`n` outgoing-quartic degree-4 Bernstein upper bound and Farkas dual pieces**
   (`leaf_quartic_bernsteinN_bound`, `evalCoupledBernsteinNHi_sound`,
   `checkNormPieceN_sound_false`, `checkNormPieceN_sound_true`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

private theorem ptP_mem (s : SInt) : (⟨s, s⟩ : DInterval).mem s.toReal := ⟨le_rfl, le_rfl⟩

private theorem integrable_add_ptFC {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω => f ω + g ω) μ := hf.add hg

private theorem bernstein4BoundsDI_sound_eqFC {c : Coeffs5DI} {ulI uhI : DInterval}
    {bLo : SInt} {baseB : Coeffs5SInt}
    (heq : bernstein4BoundsDI c ulI uhI = (bLo, baseB))
    {c0 c1 c2 c3 c4 ul uh : ℝ}
    (hc0 : c.c0.mem c0) (hc1 : c.c1.mem c1) (hc2 : c.c2.mem c2)
    (hc3 : c.c3.mem c3) (hc4 : c.c4.mem c4)
    (hul : ulI.mem ul) (huh : uhI.mem uh) :
    ∃ bReal : Fin 5 → ℝ,
      (∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal) ∧
      (∀ t : ℝ, (∑ i : Fin 5, bReal i * bernsteinBasis 4 i.val t) =
        c0 + c1 * (ul + t * (uh - ul)) + c2 * (ul + t * (uh - ul)) ^ 2 +
          c3 * (ul + t * (uh - ul)) ^ 3 + c4 * (ul + t * (uh - ul)) ^ 4) := by
  obtain ⟨bReal, hb, hpoly, _⟩ := bernstein4BoundsDI_sound hc0 hc1 hc2 hc3 hc4 hul huh
  rw [heq] at hb
  exact ⟨bReal, fun i => (hb i).2, hpoly⟩

/-! ## 1. General-`n` MGF Product Maximization and Own-Count Chernoff Bound -/

theorem maxMgfNHiDI_sound {n j : Nat} (hj : j ≤ n) {r0S r1S : SInt} {alI ahI : DInterval}
    {al ah α : ℝ} (halI : alI.mem al) (hahI : ahI.mem ah)
    (hal0 : 0 ≤ al) (hah1 : ah ≤ 1) (hα : α ∈ Icc al ah)
    (hr0_nn : 0 ≤ r0S.toReal) (hr1_nn : 0 ≤ r1S.toReal) :
    (1 + r0S.toReal * (1 - α)) ^ (n - j) * (1 + r1S.toReal * α) ^ j ≤
      (maxMgfNHiDI n j r0S r1S alI ahI).toReal := by
  set r0 := r0S.toReal
  set r1 := r1S.toReal
  let f : ℝ → ℝ := fun x => (1 + r0 * (1 - x)) ^ (n - j) * (1 + r1 * x) ^ j
  let evalAt := fun aa : DInterval =>
    (DInterval.mul
      (DInterval.pow (DInterval.add (DInterval.ofNat 1)
        (DInterval.mul ⟨r0S, r0S⟩ (DInterval.sub (DInterval.ofNat 1) aa))) (Nat.sub n j))
      (DInterval.pow (DInterval.add (DInterval.ofNat 1) (DInterval.mul ⟨r1S, r1S⟩ aa)) j)).hi
  have heval_le : ∀ {x : ℝ} {aa : DInterval}, aa.mem x → f x ≤ (evalAt aa).toReal := by
    intro x aa haa
    have hm := DInterval.mem_mul
      (DInterval.mem_pow (DInterval.mem_add (DInterval.mem_ofNat 1)
        (DInterval.mem_mul (ptP_mem r0S) (DInterval.mem_sub (DInterval.mem_ofNat 1) haa))) (n - j))
      (DInterval.mem_pow (DInterval.mem_add (DInterval.mem_ofNat 1)
        (DInterval.mem_mul (ptP_mem r1S) haa)) j)
    change f x ≤ ((DInterval.mul
      (DInterval.pow (DInterval.add (DInterval.ofNat 1)
        (DInterval.mul ⟨r0S, r0S⟩ (DInterval.sub (DInterval.ofNat 1) aa))) (n - j))
      (DInterval.pow (DInterval.add (DInterval.ofNat 1) (DInterval.mul ⟨r1S, r1S⟩ aa)) j)).hi).toReal
    simpa [f] using hm.2
  set baseHi := SInt.max (evalAt alI) (evalAt ahI)
  have hbase_ge_al : f al ≤ baseHi.toReal := by
    dsimp [baseHi]; rw [SInt.toReal_max]; exact (heval_le halI).trans (le_max_left _ _)
  have hbase_ge_ah : f ah ≤ baseHi.toReal := by
    dsimp [baseHi]; rw [SInt.toReal_max]; exact (heval_le hahI).trans (le_max_right _ _)
  have hα0 : 0 ≤ α := hal0.trans hα.1
  have hα1 : α ≤ 1 := hα.2.trans hah1
  have hres_ge_base : baseHi.toReal ≤ (maxMgfNHiDI n j r0S r1S alI ahI).toReal := by
    unfold maxMgfNHiDI
    dsimp only [evalAt, baseHi]
    split_ifs <;> simp [SInt.toReal_max]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · have hle_al : f α ≤ f al := by
      dsimp [f]; simp only [pow_zero, mul_one]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hα.1]) n
    exact hle_al.trans (hbase_ge_al.trans hres_ge_base)
  rcases eq_or_lt_of_le hj with rfl | hj_lt
  · have hle_ah : f α ≤ f ah := by
      dsimp [f]; simp only [Nat.sub_self, pow_zero, one_mul]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hα.2]) j
    exact hle_ah.trans (hbase_ge_ah.trans hres_ge_base)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hj_pos.trans hj_lt)
  rcases eq_or_lt_of_le hr0_nn with hr00 | hr0_pos
  · have hle_ah : f α ≤ f ah := by
      dsimp [f]; rw [← hr00]; simp only [zero_mul, add_zero, one_pow, one_mul]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hα.2]) j
    exact hle_ah.trans (hbase_ge_ah.trans hres_ge_base)
  rcases eq_or_lt_of_le hr1_nn with hr10 | hr1_pos
  · have hle_al : f α ≤ f al := by
      dsimp [f]; rw [← hr10]; simp only [zero_mul, add_zero, one_pow, mul_one]
      exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [hα.1]) (n - j)
    exact hle_al.trans (hbase_ge_al.trans hres_ge_base)
  have hdf : ∀ x : ℝ, HasDerivAt f
      ((1 + r0 * (1 - x)) ^ (n - j - 1) * (1 + r1 * x) ^ (j - 1) *
        ((j : ℝ) * r1 * (1 + r0) - ((n - j : ℕ) : ℝ) * r0 - (n : ℝ) * (r0 * r1) * x)) x := by
    intro x
    have hd1 : HasDerivAt (fun y : ℝ => (1 + r0 * (1 - y)) ^ (n - j))
        (-(((n - j : ℕ) : ℝ) * r0) * (1 + r0 * (1 - x)) ^ (n - j - 1)) x := by
      have hin : HasDerivAt (fun y : ℝ => 1 + r0 * (1 - y)) (-r0) x := by
        simpa using (((hasDerivAt_id x).const_sub 1).const_mul r0).const_add 1
      exact (hin.pow (n - j)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ => (1 + r1 * y) ^ j)
        ((j : ℝ) * r1 * (1 + r1 * x) ^ (j - 1)) x := by
      have hin : HasDerivAt (fun y : ℝ => 1 + r1 * y) r1 x := by
        simpa using ((hasDerivAt_id x).const_mul r1).const_add 1
      exact (hin.pow j).congr_deriv (by ring)
    refine (hd1.mul hd2).congr_deriv ?_
    have hj1 : j = (j - 1) + 1 := by omega
    have hnj1 : n - j = (n - j - 1) + 1 := by omega
    have hpj : (1 + r1 * x) ^ j = (1 + r1 * x) ^ (j - 1) * (1 + r1 * x) := by
      conv_lhs => rw [hj1, pow_succ]
    have hpnj : (1 + r0 * (1 - x)) ^ (n - j) =
        (1 + r0 * (1 - x)) ^ (n - j - 1) * (1 + r0 * (1 - x)) := by
      conv_lhs => rw [hnj1, pow_succ]
    have hcast : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sub hj_lt.le]; ring
    rw [hpj, hpnj]
    linear_combination (-(1 + r0 * (1 - x)) ^ (n - j - 1) * (1 + r1 * x) ^ (j - 1) * r0 * r1 * x) * hcast
  set astar := ((j : ℝ) * r1 * (1 + r0) - ((n - j : ℕ) : ℝ) * r0) / ((n : ℝ) * (r0 * r1))
  have hden_real_pos : 0 < (n : ℝ) * (r0 * r1) := by positivity
  have hmono_left : ∀ {L R : ℝ}, 0 ≤ L → R ≤ 1 → R ≤ astar → MonotoneOn f (Icc L R) := by
    intro L R hL0 hR1 hRa
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc L R)
      (fun x _ => (hdf x).continuousAt.continuousWithinAt)
      (fun x _ => (hdf x).hasDerivWithinAt) fun x hx => ?_
    have hxi := interior_subset hx
    have hx0 : 0 ≤ 1 + r0 * (1 - x) := by nlinarith [hxi.2, hR1]
    have hx1 : 0 ≤ 1 + r1 * x := by nlinarith [hxi.1, hL0]
    have hlin : 0 ≤ (j : ℝ) * r1 * (1 + r0) - ((n - j : ℕ) : ℝ) * r0 - (n : ℝ) * (r0 * r1) * x := by
      have hmul := (le_div_iff₀ hden_real_pos).mp (hxi.2.trans hRa)
      linarith only [hmul]
    exact mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hx1 _)) hlin
  have hanti_right : ∀ {L R : ℝ}, 0 ≤ L → R ≤ 1 → astar ≤ L → AntitoneOn f (Icc L R) := by
    intro L R hL0 hR1 haL
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc L R)
      (fun x _ => (hdf x).continuousAt.continuousWithinAt)
      (fun x _ => (hdf x).hasDerivWithinAt) fun x hx => ?_
    have hxi := interior_subset hx
    have hx0 : 0 ≤ 1 + r0 * (1 - x) := by nlinarith [hxi.2, hR1]
    have hx1 : 0 ≤ 1 + r1 * x := by nlinarith [hxi.1, hL0]
    have hlin : (j : ℝ) * r1 * (1 + r0) - ((n - j : ℕ) : ℝ) * r0 - (n : ℝ) * (r0 * r1) * x ≤ 0 := by
      have hmul := (div_le_iff₀ hden_real_pos).mp (haL.trans hxi.1)
      linarith only [hmul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hx1 _)) hlin
  rcases le_or_gt astar al with ha_le_al | hal_lt_a
  · have hle : f α ≤ f al :=
      hanti_right hal0 hah1 ha_le_al ⟨le_rfl, hα.1.trans hα.2⟩ hα hα.1
    exact hle.trans (hbase_ge_al.trans hres_ge_base)
  rcases le_or_gt ah astar with hah_le_a | ha_lt_ah
  · have hle : f α ≤ f ah :=
      hmono_left hal0 hah1 hah_le_a hα ⟨hα.1.trans hα.2, le_rfl⟩ hα.2
    exact hle.trans (hbase_ge_ah.trans hres_ge_base)
  unfold maxMgfNHiDI
  dsimp only
  have hr0_pg : (⟨r0S, r0S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr hr0_pos
  have hr1_pg : (⟨r1S, r1S⟩ : DInterval).posGuard = true := (DInterval.posGuard_iff _).mpr hr1_pos
  simp only [hr0_pg, hr1_pg, Bool.and_self, ↓reduceIte]
  set den := DInterval.mulNat n (DInterval.mul ⟨r0S, r0S⟩ ⟨r1S, r1S⟩)
  have hden_m : den.mem ((n : ℝ) * (r0 * r1)) := by
    simpa using DInterval.mem_mulNat n (DInterval.mem_mul (ptP_mem r0S) (ptP_mem r1S))
  by_cases hden_pg : den.posGuard = true
  · simp only [hden_pg, ↓reduceIte]
    set num := DInterval.sub
      (DInterval.mul (DInterval.mulNat j ⟨r1S, r1S⟩) (DInterval.add (DInterval.ofNat 1) ⟨r0S, r0S⟩))
      (DInterval.mulNat (Nat.sub n j) ⟨r0S, r0S⟩)
    set st := DInterval.divPos num den
    have hnum_m : num.mem ((j : ℝ) * r1 * (1 + r0) - ((n - j : ℕ) : ℝ) * r0) := by
      have hm := DInterval.mem_sub
        (DInterval.mem_mul (DInterval.mem_mulNat j (ptP_mem r1S))
          (DInterval.mem_add (DInterval.mem_ofNat 1) (ptP_mem r0S)))
        (DInterval.mem_mulNat (n - j) (ptP_mem r0S))
      change (DInterval.sub
        (DInterval.mul (DInterval.mulNat j ⟨r1S, r1S⟩) (DInterval.add (DInterval.ofNat 1) ⟨r0S, r0S⟩))
        (DInterval.mulNat (n - j) ⟨r0S, r0S⟩)).mem _
      simpa [mul_assoc] using hm
    have hst_m : st.mem astar := DInterval.mem_divPos hden_pg hnum_m hden_m
    have hb_in : (SInt.ble alI.lo st.hi && SInt.ble st.lo ahI.hi) = true := by
      rw [Bool.and_eq_true, SInt.ble_iff_toReal_le, SInt.ble_iff_toReal_le]
      exact ⟨by linarith only [halI.1, hal_lt_a, hst_m.2],
             by linarith only [hst_m.1, ha_lt_ah, hahI.2]⟩
    simp only [hb_in, ↓reduceIte, SInt.toReal_max]
    have hclamp_m : (⟨SInt.max alI.lo st.lo, SInt.min ahI.hi st.hi⟩ : DInterval).mem astar := by
      constructor
      · dsimp; rw [SInt.toReal_max]; exact max_le (halI.1.trans hal_lt_a.le) hst_m.1
      · dsimp; rw [SInt.toReal_min]; exact le_min (ha_lt_ah.le.trans hahI.2) hst_m.2
    have hle_star : f α ≤ f astar := by
      rcases le_or_gt α astar with h1 | h2
      · exact hmono_left hal0 (ha_lt_ah.le.trans hah1) le_rfl ⟨hα.1, h1⟩ ⟨hal_lt_a.le, le_rfl⟩ h1
      · exact hanti_right (hal0.trans hal_lt_a.le) hah1 le_rfl ⟨le_rfl, ha_lt_ah.le⟩ ⟨h2.le, hα.2⟩ h2.le
    exact hle_star.trans ((heval_le hclamp_m).trans (le_max_right _ _))
  · simp only [hden_pg, Bool.false_eq_true, ↓reduceIte, SInt.toReal_max]
    have hhull_m : (⟨alI.lo, ahI.hi⟩ : DInterval).mem α :=
      ⟨halI.1.trans hα.1, hα.2.trans hahI.2⟩
    exact (heval_le hhull_m).trans (le_max_right _ _)

/-- Shared Bennett MGF pair soundness for a single Chernoff slope `z : Nat` at sample size `n`. -/
private theorem bennett_mgf_pair_bound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n z : Nat} (hn : 1 ≤ n)
    {hiI qLo plLo o0 a1 ez0 : DInterval}
    {p pl_lo_r q_lo_r hi_r lam α : ℝ}
    (hplLo_m : plLo.mem pl_lo_r) (hp_ge : pl_lo_r ≤ p)
    (hqLo_m : qLo.mem q_lo_r) (hq_ge : q_lo_r ≤ 1 - p)
    (hhiI : hiI.mem hi_r) (hlam_hi : lam ≤ hi_r) (hlam_nn : 0 ≤ lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ho0_m : o0.mem o0.lo.toReal) (ho0_pos : 0 < o0.lo.toReal)
    (ha1_m : a1.mem a1.lo.toReal) (ha1_nn : 0 ≤ a1.lo.toReal)
    (hLo0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0.lo.toReal ≤ x)
    (hLo1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1.lo.toReal ≤ x)
    (hs0_eq : (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = (1 - α) * (lam / (n : ℝ)))
    (hs1_eq : p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = α * (lam / (n : ℝ)))
    (hd0p : (DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)).posGuard = true)
    (hez0 : expPos64Checked (DInterval.mulNat z o0) = some ez0)
    {r1S : SInt}
    (hr1_opt : (if a1.posGuard then
        let den1 := DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)
        if !den1.posGuard then none
        else
          match expPos64Checked (DInterval.mulNat z a1) with
          | none => none
          | some ez1 =>
            some (DInterval.mul (DInterval.divPos hiI den1)
              (DInterval.sub (DInterval.sub ez1 (DInterval.ofNat 1)) (DInterval.mulNat z a1))).hi
      else if SInt.ble SInt.zero a1.lo then some SInt.zero else none) = some r1S) :
    let den0 := DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)
    let r0S := (DInterval.mul (DInterval.divPos hiI den0)
      (DInterval.sub (DInterval.sub ez0 (DInterval.ofNat 1)) (DInterval.mulNat z o0))).hi
    0 ≤ r0S.toReal ∧ 0 ≤ r1S.toReal ∧
    (∀ j ≤ n, ∀ d : ℝ,
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
      Real.exp (-(z : ℝ) * d) *
        ((1 + r0S.toReal * (1 - α)) ^ (n - j) * (1 + r1S.toReal * α) ^ j)) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hi_nn : 0 ≤ hi_r := hlam_nn.trans hlam_hi
  set den0 := DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)
  set zO0 := DInterval.mulNat z o0
  set za1 := DInterval.mulNat z a1
  have hzO0_m := DInterval.mem_mulNat z ho0_m
  have hez0_m := mem_expPos64Checked hez0 hzO0_m
  have hden0_m : den0.mem ((n : ℝ) * q_lo_r * o0.lo.toReal ^ 2) := by
    have hm := DInterval.mem_mul (DInterval.mem_mulNat n hqLo_m) (DInterval.mem_sq ho0_m)
    simpa [mul_assoc] using hm
  have hq_pos : 0 < q_lo_r := by
    have hd_pos := DInterval.pos_of_posGuard hd0p hden0_m
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hd_pos (sq_nonneg _)) hn_pos.le
  have h1p_pos : 0 < 1 - p := hq_pos.trans_le hq_ge
  have hs0_le : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤
      hi_r / ((n : ℝ) * q_lo_r) * (1 - α) := by
    have hs0_id : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
        lam / ((n : ℝ) * (1 - p)) * (1 - α) := by
      have hmul : (1 - p) * (lam / ((n : ℝ) * (1 - p)) * (1 - α)) = (1 - α) * (lam / (n : ℝ)) := by
        field_simp [h1p_pos.ne', hn_pos.ne']
      exact mul_left_cancel₀ h1p_pos.ne' (hs0_eq.trans hmul.symm)
    rw [hs0_id]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hα1)
    exact (div_le_div_of_nonneg_right hlam_hi (by positivity)).trans
      (div_le_div_of_nonneg_left hi_nn (by positivity)
        (mul_le_mul_of_nonneg_left hq_ge hn_pos.le))
  set r0_real := hi_r / ((n : ℝ) * q_lo_r * o0.lo.toReal ^ 2) *
    (Real.exp ((z : ℝ) * o0.lo.toReal) - 1 - (z : ℝ) * o0.lo.toReal)
  have hexp_rem0_nn : 0 ≤ Real.exp ((z : ℝ) * o0.lo.toReal) - 1 - (z : ℝ) * o0.lo.toReal := by
    rw [exp_sub_one_sub_eq_sq_mul_expQuadRemainder]
    exact mul_nonneg (sq_nonneg _) (expQuadRemainder_nonneg _)
  have hr0_real_nn : 0 ≤ r0_real := by dsimp [r0_real]; positivity
  set r0S := (DInterval.mul (DInterval.divPos hiI den0)
    (DInterval.sub (DInterval.sub ez0 (DInterval.ofNat 1)) zO0)).hi
  have hr0_le : r0_real ≤ r0S.toReal := by
    have hm := DInterval.mem_mul (DInterval.mem_divPos hd0p hhiI hden0_m)
      (DInterval.mem_sub (DInterval.mem_sub hez0_m (DInterval.mem_ofNat 1)) hzO0_m)
    simpa [r0_real, r0S] using hm.2
  have hm0_le : oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / ((n : ℝ) * q_lo_r) * (1 - α)) ≤
      1 + r0S.toReal * (1 - α) := by
    have hw0_nn : 0 ≤ hi_r / ((n : ℝ) * q_lo_r) * (1 - α) :=
      mul_nonneg (div_nonneg hi_nn (by positivity)) (sub_nonneg.mpr hα1)
    have hb := oneSidedMgfM_le_bennett (w := hi_r / ((n : ℝ) * q_lo_r) * (1 - α))
      ho0_pos (Nat.cast_nonneg z) hw0_nn
    have hid : (hi_r / ((n : ℝ) * q_lo_r) * (1 - α)) / o0.lo.toReal ^ 2 *
        (Real.exp ((z : ℝ) * o0.lo.toReal) - 1 - (z : ℝ) * o0.lo.toReal) =
        r0_real * (1 - α) := by dsimp [r0_real]; ring
    rw [hid] at hb
    linarith only [hb, mul_le_mul_of_nonneg_right hr0_le (sub_nonneg.mpr hα1)]
  cases ha1p : a1.posGuard with
  | true =>
    rw [ha1p] at hr1_opt; simp only [↓reduceIte] at hr1_opt
    set den1 := DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)
    cases hd1p : den1.posGuard with
    | false => rw [hd1p] at hr1_opt; simp at hr1_opt
    | true =>
      rw [hd1p] at hr1_opt; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr1_opt
      cases hez1 : expPos64Checked za1 with
      | none => rw [hez1] at hr1_opt; simp at hr1_opt
      | some ez1 =>
        rw [hez1] at hr1_opt; injection hr1_opt with h'; subst h'
        have ha1_pos : 0 < a1.lo.toReal := (DInterval.posGuard_iff a1).mp ha1p
        have hza1_m := DInterval.mem_mulNat z ha1_m
        have hez1_m := mem_expPos64Checked hez1 hza1_m
        have hden1_m : den1.mem ((n : ℝ) * pl_lo_r * a1.lo.toReal ^ 2) := by
          have hm := DInterval.mem_mul (DInterval.mem_mulNat n hplLo_m) (DInterval.mem_sq ha1_m)
          simpa [mul_assoc] using hm
        have hp_lo : 0 < pl_lo_r := by
          have hd_pos := DInterval.pos_of_posGuard hd1p hden1_m
          exact pos_of_mul_pos_right (pos_of_mul_pos_left hd_pos (sq_nonneg _)) hn_pos.le
        have hp_pos : 0 < p := hp_lo.trans_le hp_ge
        have hs1_le : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤
            hi_r / ((n : ℝ) * pl_lo_r) * α := by
          have hs1_id : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
              lam / ((n : ℝ) * p) * α := by
            have hmul : p * (lam / ((n : ℝ) * p) * α) = α * (lam / (n : ℝ)) := by
              field_simp [hp_pos.ne', hn_pos.ne']
            exact mul_left_cancel₀ hp_pos.ne' (hs1_eq.trans hmul.symm)
          rw [hs1_id]
          refine mul_le_mul_of_nonneg_right ?_ hα0
          exact (div_le_div_of_nonneg_right hlam_hi (by positivity)).trans
            (div_le_div_of_nonneg_left hi_nn (by positivity)
              (mul_le_mul_of_nonneg_left hp_ge hn_pos.le))
        set r1_real := hi_r / ((n : ℝ) * pl_lo_r * a1.lo.toReal ^ 2) *
          (Real.exp ((z : ℝ) * a1.lo.toReal) - 1 - (z : ℝ) * a1.lo.toReal)
        have hexp_rem1_nn :
            0 ≤ Real.exp ((z : ℝ) * a1.lo.toReal) - 1 - (z : ℝ) * a1.lo.toReal := by
          rw [exp_sub_one_sub_eq_sq_mul_expQuadRemainder]
          exact mul_nonneg (sq_nonneg _) (expQuadRemainder_nonneg _)
        have hr1_real_nn : 0 ≤ r1_real := by dsimp [r1_real]; positivity
        set r1S := (DInterval.mul (DInterval.divPos hiI den1)
          (DInterval.sub (DInterval.sub ez1 (DInterval.ofNat 1)) za1)).hi
        have hr1_le : r1_real ≤ r1S.toReal := by
          have hm := DInterval.mem_mul (DInterval.mem_divPos hd1p hhiI hden1_m)
            (DInterval.mem_sub (DInterval.mem_sub hez1_m (DInterval.mem_ofNat 1)) hza1_m)
          simpa [r1_real, r1S] using hm.2
        have hm1_le : oneSidedMgfM a1.lo.toReal (z : ℝ) (hi_r / ((n : ℝ) * pl_lo_r) * α) ≤
            1 + r1S.toReal * α := by
          have hw1_nn : 0 ≤ hi_r / ((n : ℝ) * pl_lo_r) * α :=
            mul_nonneg (div_nonneg hi_nn (by positivity)) hα0
          have hb := oneSidedMgfM_le_bennett (w := hi_r / ((n : ℝ) * pl_lo_r) * α)
            ha1_pos (Nat.cast_nonneg z) hw1_nn
          have hid : (hi_r / ((n : ℝ) * pl_lo_r) * α) / a1.lo.toReal ^ 2 *
              (Real.exp ((z : ℝ) * a1.lo.toReal) - 1 - (z : ℝ) * a1.lo.toReal) =
              r1_real * α := by dsimp [r1_real]; ring
          rw [hid] at hb
          linarith only [hb, mul_le_mul_of_nonneg_right hr1_le hα0]
        refine ⟨hr0_real_nn.trans hr0_le, hr1_real_nn.trans hr1_le, ?_⟩
        intro j hj d
        have hch := prob_commonNoiseSum_le_chernoff_oneSidedMgfM (d := d)
          (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
          (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
          (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
          ho0_pos ha1_pos (Nat.cast_nonneg z) hLo0 hLo1 hs0_le hs1_le hj
        dsimp only at hch
        have hm0_nn : 0 ≤ oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / ((n : ℝ) * q_lo_r) * (1 - α)) := by
          unfold oneSidedMgfM
          have : 0 ≤ hi_r / ((n : ℝ) * q_lo_r) * (1 - α) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hα1)
          positivity
        have hm1_nn : 0 ≤ oneSidedMgfM a1.lo.toReal (z : ℝ) (hi_r / ((n : ℝ) * pl_lo_r) * α) := by
          unfold oneSidedMgfM
          have : 0 ≤ hi_r / ((n : ℝ) * pl_lo_r) * α := by positivity
          positivity
        have hprod_le :
            (oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / ((n : ℝ) * q_lo_r) * (1 - α))) ^ (n - j) *
              (oneSidedMgfM a1.lo.toReal (z : ℝ) (hi_r / ((n : ℝ) * pl_lo_r) * α)) ^ j ≤
            (1 + r0S.toReal * (1 - α)) ^ (n - j) * (1 + r1S.toReal * α) ^ j :=
          mul_le_mul (pow_le_pow_left₀ hm0_nn hm0_le _) (pow_le_pow_left₀ hm1_nn hm1_le _)
            (pow_nonneg hm1_nn _) (pow_nonneg (hm0_nn.trans hm0_le) _)
        exact hch.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)
  | false =>
    rw [ha1p] at hr1_opt; simp only [Bool.false_eq_true, ↓reduceIte] at hr1_opt
    cases ha1b : SInt.ble SInt.zero a1.lo with
    | false => rw [ha1b] at hr1_opt; simp at hr1_opt
    | true =>
      rw [ha1b] at hr1_opt; simp only [↓reduceIte, Option.some.injEq] at hr1_opt; subst hr1_opt
      have ha1_zero : a1.lo.toReal = 0 := by
        have hnot : ¬ (0 < a1.lo.toReal) := fun hp =>
          Bool.false_ne_true (ha1p ▸ (DInterval.posGuard_iff a1).mpr hp)
        linarith only [ha1_nn, not_lt.mp hnot]
      have hs1_zero : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = 0 := by
        have hnn_u : ∀ᵐ x ∂Mixture.positiveSignNoise P, 0 ≤ x := by
          filter_upwards [hLo1] with x hx; linarith only [hx, ha1_zero]
        have hz_u := (integral_eq_zero_iff_of_nonneg_ae hnn_u
          (Mixture.signNoises_integrable hP).2).mp (Mixture.signNoises_centered hP).2
        have hz_sq : ∀ᵐ x ∂Mixture.positiveSignNoise P, x ^ 2 = 0 := by
          filter_upwards [hz_u] with x hx; simp only [Pi.zero_apply] at hx; simp [hx]
        rw [integral_congr_ae hz_sq, integral_zero]
      refine ⟨hr0_real_nn.trans hr0_le, by simp [SInt.toReal_zero], ?_⟩
      intro j hj d
      have hLo1_one : ∀ᵐ x ∂Mixture.positiveSignNoise P, -(1 : ℝ) ≤ x := by
        filter_upwards [hLo1] with x hx; linarith only [hx, ha1_zero]
      have hch := prob_commonNoiseSum_le_chernoff_oneSidedMgfM (d := d)
        (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
        (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
        (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
        ho0_pos zero_lt_one (Nat.cast_nonneg z) hLo0 hLo1_one hs0_le
        (by rw [hs1_zero] : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ 0) hj
      dsimp only at hch
      have hm1_eq : oneSidedMgfM 1 (z : ℝ) 0 = 1 := by unfold oneSidedMgfM; simp
      rw [hm1_eq, one_pow, mul_one] at hch
      have hm0_nn : 0 ≤ oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / ((n : ℝ) * q_lo_r) * (1 - α)) := by
        unfold oneSidedMgfM
        have : 0 ≤ hi_r / ((n : ℝ) * q_lo_r) * (1 - α) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hα1)
        positivity
      have hprod_le :
          (oneSidedMgfM o0.lo.toReal (z : ℝ) (hi_r / ((n : ℝ) * q_lo_r) * (1 - α))) ^ (n - j) ≤
            (1 + r0S.toReal * (1 - α)) ^ (n - j) * (1 + SInt.zero.toReal * α) ^ j := by
        simp only [SInt.toReal_zero, zero_mul, add_zero, one_pow, mul_one]
        exact pow_le_pow_left₀ hm0_nn hm0_le _
      exact hch.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)

/-- Configurable own-count Chernoff upper bound over an arbitrary exponent list `ownZs`. -/
def ownMgfUpperListNDI (ownZs : List Nat) (n k : Nat)
    (hiI qLo plLo o0 a1 alI ahI uhI : DInterval) : SInt :=
  let oneS := (DInterval.ofNat 1).lo
  if !SInt.blt uhI.hi SInt.zero || !o0.posGuard || !SInt.ble SInt.zero a1.lo then oneS
  else ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI ownZs oneS

/-- Own-count Chernoff upper bound `ownMgfUpperListNDI` on `P(W_k ≤ u)` across `u ≤ uh`. -/
theorem ownMgfUpperListNDI_sound {ownZs : List Nat} {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n)
    {hiI qLo plLo o0 a1 alI ahI uhI : DInterval}
    {pl_lo_r q_lo_r hi_r al ah α uh u : ℝ}
    (hplLo_m : plLo.mem pl_lo_r) (hp_ge : pl_lo_r ≤ (P (Ioi (0 : ℝ)) : ℝ))
    (hqLo_m : qLo.mem q_lo_r) (hq_ge : q_lo_r ≤ 1 - (P (Ioi (0 : ℝ)) : ℝ))
    (hhiI : hiI.mem hi_r) (hlam_hi : (n : ℝ) * Mixture.signNoiseBudget P ≤ hi_r)
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα : α ∈ Icc al ah)
    (ho0_m : o0.mem o0.lo.toReal) (ha1_m : a1.mem a1.lo.toReal)
    (huhI : uhI.mem uh) (hu_le : u ≤ uh)
    (hLo0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0.lo.toReal ≤ x)
    (hLo1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1.lo.toReal ≤ x)
    (hs0_eq : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hs1_eq : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P) :
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
    μ_pair.real {ω | commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) ≤ u} ≤
      (ownMgfUpperListNDI ownZs n k hiI qLo plLo o0 a1 alI ahI uhI).toReal := by
  dsimp only
  set μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  set P_own := μ_pair.real {ω | commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) ≤ u}
  have hP_le1 : P_own ≤ (DInterval.ofNat 1).lo.toReal := by
    rw [DInterval.toReal_ofNat_lo, Nat.cast_one]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  unfold ownMgfUpperListNDI
  dsimp only
  by_cases hg : (SInt.blt uhI.hi SInt.zero && o0.posGuard && SInt.ble SInt.zero a1.lo) = true
  · have hg_not : (!SInt.blt uhI.hi SInt.zero || !o0.posGuard || !SInt.ble SInt.zero a1.lo) = false := by
      simp only [Bool.and_eq_true] at hg
      rcases hg with ⟨⟨h1, h2⟩, h3⟩
      simp [h1, h2, h3]
    simp only [hg_not, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨_, ho0_pg⟩, ha1_b⟩
    have ho0_pos : 0 < o0.lo.toReal := (DInterval.posGuard_iff o0).mp ho0_pg
    have ha1_nn : 0 ≤ a1.lo.toReal := by
      have hb := (SInt.ble_iff_toReal_le SInt.zero a1.lo).mp ha1_b; rwa [SInt.toReal_zero] at hb
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hlam_nn : 0 ≤ (n : ℝ) * Mixture.signNoiseBudget P :=
      mul_nonneg hn_pos.le (Mixture.signNoiseBudget_nonneg P)
    have hs0_lam : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
        (1 - α) * (((n : ℝ) * Mixture.signNoiseBudget P) / (n : ℝ)) := by
      rw [mul_div_cancel_left₀ _ hn_pos.ne']; exact hs0_eq
    have hs1_lam : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
        α * (((n : ℝ) * Mixture.signNoiseBudget P) / (n : ℝ)) := by
      rw [mul_div_cancel_left₀ _ hn_pos.ne']; exact hs1_eq
    suffices hloop : ∀ (zs : List Nat) (best : SInt),
        P_own ≤ best.toReal →
        P_own ≤ (ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs best).toReal by
      exact hloop ownZs (DInterval.ofNat 1).lo hP_le1
    intro zs
    induction zs with
    | nil => intro best hbest; exact hbest
    | cons z zs ih =>
      intro best hbest
      unfold ownMgfUpperNLoopDI
      dsimp only
      by_cases hcap : SInt.ble (DInterval.ofNat 50).lo
          (SInt.max (DInterval.mulNat z o0).hi (DInterval.mulNat z a1).hi) = true
      · simp only [hcap, ↓reduceIte]
        exact ih best hbest
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        cases hd0p : (DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)).posGuard with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ih best hbest
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hez0 : expPos64Checked (DInterval.mulNat z o0) with
          | none => exact ih best hbest
          | some ez0 =>
            cases hezUh : expHiAnyChecked (DInterval.mulNat z uhI) with
            | none => exact ih best hbest
            | some ezUh =>
              dsimp only
              set r1Opt : Option SInt :=
                if a1.posGuard then
                  let den1 := DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)
                  if !den1.posGuard then none
                  else
                    match expPos64Checked (DInterval.mulNat z a1) with
                    | none => none
                    | some ez1 =>
                      some (DInterval.mul (DInterval.divPos hiI den1)
                        (DInterval.sub (DInterval.sub ez1 (DInterval.ofNat 1))
                          (DInterval.mulNat z a1))).hi
                else if SInt.ble SInt.zero a1.lo then some SInt.zero else none
              change P_own ≤ (match r1Opt with
                | none => ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs best
                | some r1 =>
                  let r0 := (DInterval.mul
                    (DInterval.divPos hiI (DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)))
                    (DInterval.sub (DInterval.sub ez0 (DInterval.ofNat 1)) (DInterval.mulNat z o0))).hi
                  let prod := maxMgfNHiDI n k r0 r1 alI ahI
                  let cand := (DInterval.mul ⟨prod, prod⟩ ⟨ezUh, ezUh⟩).hi
                  ownMgfUpperNLoopDI n k hiI qLo plLo o0 a1 alI ahI uhI zs (SInt.min best cand)).toReal
              cases hr1 : r1Opt with
              | none => exact ih best hbest
              | some r1 =>
                dsimp only
                obtain ⟨hr0_nn, hr1_nn, hch⟩ := bennett_mgf_pair_bound hP hn
                  hplLo_m hp_ge hqLo_m hq_ge hhiI hlam_hi hlam_nn
                  (hal0.trans hα.1) (hα.2.trans hah1) ho0_m ho0_pos ha1_m ha1_nn
                  hLo0 hLo1 hs0_lam hs1_lam hd0p hez0 hr1
                have hch_k := hch k hk (-u)
                have hexp_eq : -(z : ℝ) * (-u) = (z : ℝ) * u := by ring
                rw [neg_neg, hexp_eq] at hch_k
                set r0 := (DInterval.mul
                  (DInterval.divPos hiI (DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)))
                  (DInterval.sub (DInterval.sub ez0 (DInterval.ofNat 1)) (DInterval.mulNat z o0))).hi
                set prod := maxMgfNHiDI n k r0 r1 alI ahI
                have hmgf_le := maxMgfNHiDI_sound hk halI hahI hal0 hah1 hα hr0_nn hr1_nn
                have heUh_le := expHiAnyChecked_sound hezUh (DInterval.mem_mulNat z huhI)
                have hexp_u : Real.exp ((z : ℝ) * u) ≤ ezUh.toReal :=
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg z))).trans heUh_le
                have hmgf_nn : 0 ≤ (1 + r0.toReal * (1 - α)) ^ (n - k) * (1 + r1.toReal * α) ^ k := by
                  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr (hα.2.trans hah1)
                  have h2 : 0 ≤ α := hal0.trans hα.1
                  positivity
                have hcand_m := DInterval.mem_mul (ptP_mem prod) (ptP_mem ezUh)
                have hP_cand : P_own ≤ (DInterval.mul ⟨prod, prod⟩ ⟨ezUh, ezUh⟩).hi.toReal := by
                  have hm := mul_le_mul hmgf_le hexp_u (Real.exp_pos _).le (hmgf_nn.trans hmgf_le)
                  exact (hch_k.trans_eq (mul_comm _ _)).trans (hm.trans hcand_m.2)
                refine ih (SInt.min best (DInterval.mul ⟨prod, prod⟩ ⟨ezUh, ezUh⟩).hi) ?_
                rw [SInt.toReal_min]
                exact le_min hbest hP_cand
  · have hg_or : (!SInt.blt uhI.hi SInt.zero || !o0.posGuard || !SInt.ble SInt.zero a1.lo) = true := by
      cases h1 : SInt.blt uhI.hi SInt.zero <;>
        cases h2 : o0.posGuard <;>
        cases h3 : SInt.ble SInt.zero a1.lo <;>
        simp_all
    simp only [hg_or, ↓reduceIte]; exact hP_le1

/-- Own-count Chernoff upper bound `ownMgfUpperNDI` on `P(W_k ≤ u)` across `u ≤ uh`. -/
theorem ownMgfUpperNDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n)
    {hiI qLo plLo o0 a1 alI ahI uhI : DInterval}
    {pl_lo_r q_lo_r hi_r al ah α uh u : ℝ}
    (hplLo_m : plLo.mem pl_lo_r) (hp_ge : pl_lo_r ≤ (P (Ioi (0 : ℝ)) : ℝ))
    (hqLo_m : qLo.mem q_lo_r) (hq_ge : q_lo_r ≤ 1 - (P (Ioi (0 : ℝ)) : ℝ))
    (hhiI : hiI.mem hi_r) (hlam_hi : (n : ℝ) * Mixture.signNoiseBudget P ≤ hi_r)
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα : α ∈ Icc al ah)
    (ho0_m : o0.mem o0.lo.toReal) (ha1_m : a1.mem a1.lo.toReal)
    (huhI : uhI.mem uh) (hu_le : u ≤ uh)
    (hLo0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0.lo.toReal ≤ x)
    (hLo1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1.lo.toReal ≤ x)
    (hs0_eq : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hs1_eq : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P) :
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
    μ_pair.real {ω | commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) ≤ u} ≤
      (ownMgfUpperNDI n k hiI qLo plLo o0 a1 alI ahI uhI).toReal :=
  ownMgfUpperListNDI_sound (ownZs := [2, 4, 6, 8]) hP hn hk hplLo_m hp_ge hqLo_m hq_ge hhiI
    hlam_hi halI hahI hal0 hah1 hα ho0_m ha1_m huhI hu_le hLo0 hLo1 hs0_eq hs1_eq

/-! ## 2. General-`n` Incoming Per-Count Hybrid Envelope (`incomingPerCountNDI_sound`) -/

private theorem cantelli_u_sub_le_lipFC {v jk ul uh u lip : ℝ}
    (hv : 0 ≤ v) (_hdh_pos : 0 < jk - ul) (hdl_pos : 0 < jk - uh)
    (hu : u ∈ Icc ul uh)
    (hlip : ∀ d ∈ Icc (jk - uh) (jk - ul), 2 * v * d / (v + d ^ 2) ^ 2 ≤ lip) :
    v / (v + (jk - u) ^ 2) - v / (v + (jk - ul) ^ 2) ≤ lip * (u - ul) := by
  let g : ℝ → ℝ := fun x => v / (v + (jk - x) ^ 2) - lip * x
  let g' : ℝ → ℝ := fun x => 2 * v * (jk - x) / (v + (jk - x) ^ 2) ^ 2 - lip
  have hanti : AntitoneOn g (Icc ul u) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc ul u) ?_ ?_ ?_
    · intro x hx
      have hden_ne : v + (jk - x) ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hv
        (sq_pos_of_pos (by linarith only [hx.2, hu.2, hdl_pos]))).ne'
      dsimp [g]
      exact ((ContinuousAt.div continuousAt_const
        (continuousAt_const.add ((continuousAt_const.sub continuousAt_id).pow 2)) hden_ne).sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    · intro x hx
      have hxi := interior_subset hx
      have hden_ne : v + (jk - x) ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos hv
        (sq_pos_of_pos (by linarith only [hxi.2, hu.2, hdl_pos]))).ne'
      have hd1 : HasDerivAt (fun y : ℝ => v + (jk - y) ^ 2) (-2 * (jk - x)) x := by
        have hin : HasDerivAt (fun y : ℝ => jk - y) (-1) x := (hasDerivAt_id x).const_sub jk
        exact ((hin.pow 2).const_add v).congr_deriv (by ring)
      have hdq : HasDerivAt (fun y : ℝ => v / (v + (jk - y) ^ 2))
          (2 * v * (jk - x) / (v + (jk - x) ^ 2) ^ 2) x := by
        have hrew : (fun y : ℝ => v / (v + (jk - y) ^ 2)) = fun y => v * (v + (jk - y) ^ 2)⁻¹ := by
          funext y; ring
        rw [hrew]
        exact ((hd1.inv hden_ne).const_mul v).congr_deriv (by ring)
      have hdlip : HasDerivAt (fun y : ℝ => lip * y) lip x := by
        simpa using (hasDerivAt_id x).const_mul lip
      exact (hdq.sub hdlip).hasDerivWithinAt
    · intro x hx
      have hxi := interior_subset hx
      have hd_mem : jk - x ∈ Icc (jk - uh) (jk - ul) :=
        ⟨by linarith only [hxi.2, hu.2], by linarith only [hxi.1]⟩
      linarith only [hlip (jk - x) hd_mem]
  have hle := hanti ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
  dsimp [g] at hle; linarith only [hle]

private theorem cantelli_deriv_le_of_v_le_three_sqFC {v a d : ℝ}
    (hv : 0 ≤ v) (ha : 0 < a) (had : a ≤ d) (hv3 : v ≤ 3 * a ^ 2) :
    2 * v * d / (v + d ^ 2) ^ 2 ≤ 2 * v * a / (v + a ^ 2) ^ 2 := by
  have hd_pos : 0 < d := ha.trans_le had
  have hden_d : 0 < (v + d ^ 2) ^ 2 := by positivity
  have hden_a : 0 < (v + a ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_d hden_a]
  have hid : a * (v + d ^ 2) ^ 2 - d * (v + a ^ 2) ^ 2 =
      (d - a) * ((3 * a ^ 2 - v) * (a ^ 2 + v) +
        (d * a * (d ^ 2 + d * a + a ^ 2 + 2 * v) - a ^ 2 * (3 * a ^ 2 + 2 * v))) := by ring
  have hp1 : 0 ≤ (3 * a ^ 2 - v) * (a ^ 2 + v) := mul_nonneg (by linarith only [hv3]) (by positivity)
  have hp2 : a ^ 2 * (3 * a ^ 2 + 2 * v) ≤ d * a * (d ^ 2 + d * a + a ^ 2 + 2 * v) := by
    have hda : a ^ 2 ≤ d * a := by nlinarith [ha, had]
    have hsum : 3 * a ^ 2 + 2 * v ≤ d ^ 2 + d * a + a ^ 2 + 2 * v := by nlinarith [ha, had]
    exact mul_le_mul hda hsum (by positivity) (by positivity)
  have hdiff : 0 ≤ a * (v + d ^ 2) ^ 2 - d * (v + a ^ 2) ^ 2 := by
    rw [hid]; exact mul_nonneg (sub_nonneg.mpr had) (by linarith only [hp1, hp2])
  nlinarith [mul_nonneg (show 0 ≤ 2 * v by positivity) hdiff]

private theorem cantelli_deriv_le_of_three_sq_le_vFC {v d b : ℝ}
    (hd : 0 < d) (hdb : d ≤ b) (hv3 : 3 * b ^ 2 ≤ v) :
    2 * v * d / (v + d ^ 2) ^ 2 ≤ 2 * v * b / (v + b ^ 2) ^ 2 := by
  have hb_pos : 0 < b := hd.trans_le hdb
  have hv : 0 ≤ v := by nlinarith [sq_nonneg b, hv3]
  have hden_d : 0 < (v + d ^ 2) ^ 2 := by positivity
  have hden_b : 0 < (v + b ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden_d hden_b]
  have hid : b * (v + d ^ 2) ^ 2 - d * (v + b ^ 2) ^ 2 =
      (b - d) * ((v - 3 * b ^ 2) * (v + b ^ 2) +
        (b ^ 2 * (3 * b ^ 2 + 2 * v) - d * b * (d ^ 2 + d * b + b ^ 2 + 2 * v))) := by ring
  have hp1 : 0 ≤ (v - 3 * b ^ 2) * (v + b ^ 2) := mul_nonneg (by linarith only [hv3]) (by positivity)
  have hp2 : d * b * (d ^ 2 + d * b + b ^ 2 + 2 * v) ≤ b ^ 2 * (3 * b ^ 2 + 2 * v) := by
    have hdb2 : d * b ≤ b ^ 2 := by nlinarith [hd, hdb]
    have hsum : d ^ 2 + d * b + b ^ 2 + 2 * v ≤ 3 * b ^ 2 + 2 * v := by nlinarith [hd, hdb]
    exact mul_le_mul hdb2 hsum (by positivity) (by positivity)
  have hdiff : 0 ≤ b * (v + d ^ 2) ^ 2 - d * (v + b ^ 2) ^ 2 := by
    rw [hid]; exact mul_nonneg (sub_nonneg.mpr hdb) (by linarith only [hp1, hp2])
  nlinarith [mul_nonneg (show 0 ≤ 2 * v by positivity) hdiff]

private theorem cantelli_deriv_le_amgm_peakFC {v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    2 * v * d / (v + d ^ 2) ^ 2 ≤ (9 / 8 : ℝ) / Real.sqrt (3 * v) := by
  set r := Real.sqrt (3 * v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 3 * v := Real.sq_sqrt (by positivity)
  have hv_eq : v = r ^ 2 / 3 := by linarith only [hr_sq]
  have hden : 0 < (v + d ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden hr_pos]
  have hid : (9 / 8 : ℝ) * (v + d ^ 2) ^ 2 - 2 * v * d * r =
      (1 / 24 : ℝ) * (r - 3 * d) ^ 2 * (3 * r ^ 2 + 2 * r * d + 3 * d ^ 2) := by
    rw [hv_eq]; ring
  have hnn : 0 ≤ (1 / 24 : ℝ) * (r - 3 * d) ^ 2 * (3 * r ^ 2 + 2 * r * d + 3 * d ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity)
  linarith only [hid, hnn]

private theorem buildIncProductsNDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : Nat} (hn : 1 ≤ n)
    {hiI qLo plLo o0 a1 ulI uhI : DInterval}
    {p pl_lo_r q_lo_r hi_r lam α ul uh : ℝ}
    (hplLo_m : plLo.mem pl_lo_r) (hp_ge : pl_lo_r ≤ p)
    (hqLo_m : qLo.mem q_lo_r) (hq_ge : q_lo_r ≤ 1 - p)
    (hhiI : hiI.mem hi_r) (hlam_hi : lam ≤ hi_r) (hlam_nn : 0 ≤ lam)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ho0_m : o0.mem o0.lo.toReal) (ho0_pos : 0 < o0.lo.toReal)
    (ha1_m : a1.mem a1.lo.toReal) (ha1_nn : 0 ≤ a1.lo.toReal)
    (hul : ulI.mem ul) (huh : uhI.mem uh)
    (hLo0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0.lo.toReal ≤ x)
    (hLo1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1.lo.toReal ≤ x)
    (hs0_eq : (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) = (1 - α) * (lam / (n : ℝ)))
    (hs1_eq : p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) = α * (lam / (n : ℝ))) :
    ∀ {zs : List Nat} {prods : List IncMgfProd},
      buildIncProductsNDI n hiI qLo plLo o0 a1 ulI uhI zs = some prods →
      ∀ pr ∈ prods,
        0 ≤ pr.r0.toReal ∧ 0 ≤ pr.r1.toReal ∧
        Real.exp ((pr.z : ℝ) * ul) ≤ pr.fl.toReal ∧
        Real.exp ((pr.z : ℝ) * uh) ≤ pr.fh.toReal ∧
        (∀ j ≤ n, ∀ d : ℝ,
          (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
            {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
          Real.exp (-(pr.z : ℝ) * d) *
            ((1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j)) := by
  intro zs
  induction zs with
  | nil =>
    intro prods h pr hpr
    simp [buildIncProductsNDI] at h; subst h; simp at hpr
  | cons z zs ih =>
    intro prods h pr hpr
    unfold buildIncProductsNDI at h
    cases hrest : buildIncProductsNDI n hiI qLo plLo o0 a1 ulI uhI zs with
    | none => rw [hrest] at h; simp at h
    | some rest =>
      rw [hrest] at h; dsimp only at h
      by_cases hcap : SInt.ble (DInterval.ofNat 50).lo
          (SInt.max (DInterval.mulNat z o0).hi (DInterval.mulNat z a1).hi) = true
      · simp only [hcap, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ih hrest pr hpr
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h
        set den0 := DInterval.mul (DInterval.mulNat n qLo) (DInterval.sq o0)
        cases hd0p : den0.posGuard with
        | false => rw [hd0p] at h; simp at h
        | true =>
          rw [hd0p] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hez0 : expPos64Checked (DInterval.mulNat z o0) with
          | none => rw [hez0] at h; simp at h
          | some ez0 =>
            rw [hez0] at h
            cases hfl : expHiAnyChecked (DInterval.mulNat z ulI) with
            | none => rw [hfl] at h; simp at h
            | some fl =>
              rw [hfl] at h
              cases hfh : expHiAnyChecked (DInterval.mulNat z uhI) with
              | none => rw [hfh] at h; simp at h
              | some fh =>
                rw [hfh] at h; dsimp only at h
                have hfl_le := expHiAnyChecked_sound hfl (DInterval.mem_mulNat z hul)
                have hfh_le := expHiAnyChecked_sound hfh (DInterval.mem_mulNat z huh)
                set r0 := (DInterval.mul (DInterval.divPos hiI den0)
                  (DInterval.sub (DInterval.sub ez0 (DInterval.ofNat 1)) (DInterval.mulNat z o0))).hi
                set r1Opt : Option SInt :=
                  if a1.posGuard then
                    let den1 := DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)
                    if !den1.posGuard then none
                    else
                      match expPos64Checked (DInterval.mulNat z a1) with
                      | none => none
                      | some ez1 =>
                        some (DInterval.mul (DInterval.divPos hiI den1)
                          (DInterval.sub (DInterval.sub ez1 (DInterval.ofNat 1))
                            (DInterval.mulNat z a1))).hi
                  else if SInt.ble SInt.zero a1.lo then some SInt.zero else none
                have hh_eq : (match r1Opt with
                    | none => none
                    | some r1 => some (⟨z, r0, r1, fl, fh⟩ :: rest)) = some prods := by
                  dsimp only [r1Opt, r0, den0] at h ⊢
                  cases ha1g : a1.posGuard
                  · simp only [ha1g, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases hb0 : SInt.ble SInt.zero a1.lo <;> simp_all
                  · simp only [ha1g, ↓reduceIte] at h ⊢
                    cases hd1g : (DInterval.mul (DInterval.mulNat n plLo) (DInterval.sq a1)).posGuard
                    · simp [hd1g] at h ⊢
                    · simp only [hd1g, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases hez1 : expPos64Checked (DInterval.mulNat z a1) <;> simp_all
                cases hr1 : r1Opt with
                | none => rw [hr1] at hh_eq; cases hh_eq
                | some r1 =>
                  rw [hr1] at hh_eq; injection hh_eq with h'; subst h'
                  rcases List.mem_cons.mp hpr with rfl | hmem_rest
                  · obtain ⟨hr0_nn, hr1_nn, hch⟩ := bennett_mgf_pair_bound hP hn
                      hplLo_m hp_ge hqLo_m hq_ge hhiI hlam_hi hlam_nn hα0 hα1
                      ho0_m ho0_pos ha1_m ha1_nn hLo0 hLo1 hs0_eq hs1_eq hd0p hez0 hr1
                    exact ⟨hr0_nn, hr1_nn, hfl_le, hfh_le, hch⟩
                  · exact ih hrest pr hmem_rest

private theorem evalIncMgfNCands_sound {n j k : Nat} (hkj : k < j) (hjn : j ≤ n)
    {alI ahI : DInterval} {al ah α ul uh u Pj : ℝ}
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα : α ∈ Icc al ah) (hu : u ∈ Icc ul uh)
    {curRight curVal curLip : SInt}
    (hR0 : Pj ≤ curRight.toReal)
    (hL0 : Pj ≤ curVal.toReal + curLip.toReal * (u - ul)) :
    ∀ {prods : List IncMgfProd} {bestR bestL bestLip : SInt},
      (∀ pr ∈ prods,
        0 ≤ pr.r0.toReal ∧ 0 ≤ pr.r1.toReal ∧
        Real.exp ((pr.z : ℝ) * ul) ≤ pr.fl.toReal ∧
        Real.exp ((pr.z : ℝ) * uh) ≤ pr.fh.toReal ∧
        Pj ≤ Real.exp (-(pr.z : ℝ) * (((j : ℝ) - (k : ℝ)) - u)) *
          ((1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j)) →
      evalIncMgfNCands n j k alI ahI curRight curVal curLip prods = some (bestR, bestL, bestLip) →
      Pj ≤ bestR.toReal ∧ Pj ≤ bestL.toReal + bestLip.toReal * (u - ul) := by
  intro prods
  induction prods generalizing curRight curVal curLip with
  | nil =>
    intro bestR bestL bestLip _ h
    unfold evalIncMgfNCands at h; injection h with h'
    rcases Prod.mk.inj h' with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨hR0, hL0⟩
  | cons pr prs ih =>
    intro bestR bestL bestLip hprs h
    unfold evalIncMgfNCands at h
    set mgfHi := maxMgfNHiDI n j pr.r0 pr.r1 alI ahI
    cases heNeg : expNegNonnegChecked (DInterval.ofNat (Nat.mul pr.z (Nat.sub j k))) with
    | none => rw [heNeg] at h; simp at h
    | some eNeg =>
      rw [heNeg] at h; dsimp only at h
      obtain ⟨hr0_nn, hr1_nn, hfl_le, hfh_le, hPj_mgf⟩ := hprs pr List.mem_cons_self
      have hmgf_le := maxMgfNHiDI_sound hjn halI hahI hal0 hah1 hα hr0_nn hr1_nn
      have heNeg_m := mem_expNegNonnegChecked heNeg (DInterval.mem_ofNat (pr.z * (j - k)))
      have hjk_cast : ((pr.z * (j - k) : ℕ) : ℝ) = (pr.z : ℝ) * ((j : ℝ) - (k : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hkj.le]
      rw [hjk_cast] at heNeg_m
      set cHi := (DInterval.mul ⟨mgfHi, mgfHi⟩ ⟨eNeg.hi, eNeg.hi⟩).hi
      have hcHi_m := DInterval.mem_mul (ptP_mem mgfHi) (ptP_mem eNeg.hi)
      have hmgf_nn : 0 ≤ (1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j := by
        have hα0 : 0 ≤ α := hal0.trans hα.1
        have hα1 : α ≤ 1 := hα.2.trans hah1
        positivity
      have hcHi_ge :
          ((1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j) *
            Real.exp (-((pr.z : ℝ) * ((j : ℝ) - (k : ℝ)))) ≤ cHi.toReal := by
        have hm := mul_le_mul hmgf_le heNeg_m.2 (Real.exp_pos _).le (hmgf_nn.trans hmgf_le)
        exact hm.trans hcHi_m.2
      have hcHi_nn : 0 ≤ cHi.toReal :=
        (mul_nonneg hmgf_nn (Real.exp_pos _).le).trans hcHi_ge
      have hPj_C : Pj ≤ cHi.toReal * Real.exp ((pr.z : ℝ) * u) := by
        have hid : Real.exp (-(pr.z : ℝ) * (((j : ℝ) - (k : ℝ)) - u)) =
            Real.exp (-((pr.z : ℝ) * ((j : ℝ) - (k : ℝ)))) * Real.exp ((pr.z : ℝ) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hid] at hPj_mgf
        calc
          Pj ≤ (((1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j) *
                Real.exp (-((pr.z : ℝ) * ((j : ℝ) - (k : ℝ))))) * Real.exp ((pr.z : ℝ) * u) := by
              linarith only [hPj_mgf,
                show Real.exp (-((pr.z : ℝ) * ((j : ℝ) - (k : ℝ)))) * Real.exp ((pr.z : ℝ) * u) *
                  ((1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j) =
                  (((1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j) *
                    Real.exp (-((pr.z : ℝ) * ((j : ℝ) - (k : ℝ))))) * Real.exp ((pr.z : ℝ) * u) by ring]
          _ ≤ cHi.toReal * Real.exp ((pr.z : ℝ) * u) :=
              mul_le_mul_of_nonneg_right hcHi_ge (Real.exp_pos _).le
      set rCand := (DInterval.mul ⟨cHi, cHi⟩ ⟨pr.fh, pr.fh⟩).hi
      set lVal := (DInterval.mul ⟨cHi, cHi⟩ ⟨pr.fl, pr.fl⟩).hi
      set lLip := (DInterval.mul (DInterval.mulNat pr.z ⟨cHi, cHi⟩) ⟨pr.fh, pr.fh⟩).hi
      have hrCand_ge : Pj ≤ rCand.toReal := by
        have hexp_uh : Real.exp ((pr.z : ℝ) * u) ≤ Real.exp ((pr.z : ℝ) * uh) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg pr.z))
        have hm := DInterval.mem_mul (ptP_mem cHi) (ptP_mem pr.fh)
        exact hPj_C.trans ((mul_le_mul_of_nonneg_left (hexp_uh.trans hfh_le) hcHi_nn).trans hm.2)
      have hlAff_ge : Pj ≤ lVal.toReal + lLip.toReal * (u - ul) := by
        let gz : ℝ → ℝ := fun x => cHi.toReal * Real.exp ((pr.z : ℝ) * x) - lLip.toReal * x
        let gz' : ℝ → ℝ := fun x => cHi.toReal * ((pr.z : ℝ) * Real.exp ((pr.z : ℝ) * x)) - lLip.toReal
        have hm_lip := DInterval.mem_mul (DInterval.mem_mulNat pr.z (ptP_mem cHi)) (ptP_mem pr.fh)
        have hanti : AntitoneOn gz (Icc ul u) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := gz') (convex_Icc ul u) ?_ ?_ ?_
          · intro x _; dsimp [gz]; fun_prop
          · intro x _
            have hd_lin : HasDerivAt (fun y : ℝ => (pr.z : ℝ) * y) (pr.z : ℝ) x := by
              simpa using (hasDerivAt_id x).const_mul (pr.z : ℝ)
            have hd_e : HasDerivAt (fun y : ℝ => Real.exp ((pr.z : ℝ) * y))
                ((pr.z : ℝ) * Real.exp ((pr.z : ℝ) * x)) x :=
              ((Real.hasDerivAt_exp ((pr.z : ℝ) * x)).comp x hd_lin).congr_deriv (by ring)
            have hdlip : HasDerivAt (fun y : ℝ => lLip.toReal * y) lLip.toReal x := by
              simpa using (hasDerivAt_id x).const_mul lLip.toReal
            exact ((hd_e.const_mul cHi.toReal).sub hdlip).hasDerivWithinAt
          · intro x hx
            have hxi := interior_subset hx
            have hexp_x : Real.exp ((pr.z : ℝ) * x) ≤ pr.fh.toReal :=
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hxi.2.trans hu.2)
                (Nat.cast_nonneg pr.z))).trans hfh_le
            have hprod : cHi.toReal * ((pr.z : ℝ) * Real.exp ((pr.z : ℝ) * x)) ≤ lLip.toReal := by
              have h1 : ((pr.z : ℝ) * cHi.toReal) * Real.exp ((pr.z : ℝ) * x) ≤
                  ((pr.z : ℝ) * cHi.toReal) * pr.fh.toReal :=
                mul_le_mul_of_nonneg_left hexp_x (mul_nonneg (Nat.cast_nonneg pr.z) hcHi_nn)
              linarith only [h1, hm_lip.2,
                show cHi.toReal * ((pr.z : ℝ) * Real.exp ((pr.z : ℝ) * x)) =
                  ((pr.z : ℝ) * cHi.toReal) * Real.exp ((pr.z : ℝ) * x) by ring]
            dsimp [gz']; linarith only [hprod]
        have hgu := hanti ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
        dsimp [gz] at hgu
        have hm_val := DInterval.mem_mul (ptP_mem cHi) (ptP_mem pr.fl)
        have hval_ge : cHi.toReal * Real.exp ((pr.z : ℝ) * ul) ≤ lVal.toReal :=
          (mul_le_mul_of_nonneg_left hfl_le hcHi_nn).trans hm_val.2
        linarith only [hPj_C, hgu, hval_ge]
      have hnextR : Pj ≤ (SInt.min curRight rCand).toReal := by
        rw [SInt.toReal_min]; exact le_min hR0 hrCand_ge
      split_ifs at h with hlt
      · exact ih hnextR hlAff_ge (fun p hp => hprs p (List.mem_cons_of_mem _ hp)) h
      · exact ih hnextR hL0 (fun p hp => hprs p (List.mem_cons_of_mem _ hp)) h

def incomingLoopSelNDI (n k : Nat) (pl pu : URat)
    (pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval)
    (selProds : Nat → List IncMgfProd) : Nat → Nat → Option (SInt × SInt × SInt)
  | 0, _ => some (SInt.zero, SInt.zero, SInt.zero)
  | rem + 1, j =>
    let direct := DInterval.add (DInterval.mulNat (Nat.sub n j) s0I) (DInterval.mulNat j s1I)
    let one := DInterval.ofNat 1
    let coupled := DInterval.mul lamI
      (DInterval.add one
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat j) (DInterval.mulNat n pI))
            (DInterval.sub alphaI pI))
          nV))
    let vS := SInt.min direct.hi coupled.hi
    let dl := DInterval.sub (DInterval.ofNat (Nat.sub j k)) uhI
    let dh := DInterval.sub (DInterval.ofNat (Nat.sub j k)) ulI
    if SInt.ble SInt.zero vS && dl.posGuard && dh.posGuard then
      let vPt : DInterval := ⟨vS, vS⟩
      let dl2 := DInterval.sq dl
      let dh2 := DInterval.sq dh
      let denR := DInterval.add vPt dl2
      let denL := DInterval.add vPt dh2
      if denR.posGuard && denL.posGuard then
        let r0Cand := (DInterval.divPos vPt denR).hi
        let l0Val := (DInterval.divPos vPt denL).hi
        let lipOpt : Option SInt :=
          if Nat.beq vS.mag 0 then some SInt.zero
          else if SInt.ble vS (DInterval.mulNat 3 dl2).lo then
            let sqR := DInterval.sq denR
            if sqR.posGuard then
              some (DInterval.divPos (DInterval.mul (DInterval.mulNat 2 vPt) dl) sqR).hi
            else none
          else if SInt.ble (DInterval.mulNat 3 dh2).hi vS then
            let sqL := DInterval.sq denL
            if sqL.posGuard then
              some (DInterval.divPos (DInterval.mul (DInterval.mulNat 2 vPt) dh) sqL).hi
            else none
          else
            match DInterval.sqrtChecked (DInterval.mulNat 3 vPt) with
            | none => none
            | some sr3V =>
              if sr3V.posGuard then
                some (DInterval.divPos (DInterval.ofURat ⟨9, 8⟩) sr3V).hi
              else none
        match lipOpt with
        | none => none
        | some lip0 =>
          match evalIncMgfNCands n j k alI ahI r0Cand l0Val lip0 (selProds j),
                incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV selProds
                  rem (Nat.add j 1) with
          | some (bestR, bestL, bestLip), some (accR, accL, accLip) =>
            let (_, bjHi) := binomNMassBoundsDI n pl pu j
            let mjPt : DInterval := ⟨bjHi, bjHi⟩
            some (SInt.add (DInterval.mul mjPt ⟨bestR, bestR⟩).hi accR,
                  SInt.add (DInterval.mul mjPt ⟨bestL, bestL⟩).hi accL,
                  SInt.add (DInterval.mul mjPt ⟨bestLip, bestLip⟩).hi accLip)
          | _, _ => none
      else none
    else none

private theorem incomingLoopSelNDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : Nat} {pl pu : URat}
    {pI lamI alI ahI alphaI ulI uhI s0I s1I nV : DInterval}
    {selProds : Nat → List IncMgfProd}
    {al ah α ul uh u : ℝ}
    (hpl_v : pl.valid = true) (hpu_v : pu.valid = true) (hpu_le1 : pu.toReal ≤ 1)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pl.toReal pu.toReal)
    (hpI : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (hlamI : lamI.mem ((n : ℝ) * Mixture.signNoiseBudget P))
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα_box : α ∈ Icc al ah) (halphaI : alphaI.mem α)
    (hulI : ulI.mem ul) (huhI : uhI.mem uh) (hu : u ∈ Icc ul uh)
    (hs0I : s0I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1I : s1I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (hs0_eq : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hs1_eq : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hnV_m : nV.mem ((n : ℝ) * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)))))
    (hnV_pg : nV.posGuard = true)
    (hprs : ∀ idx, ∀ pr ∈ selProds idx,
      0 ≤ pr.r0.toReal ∧ 0 ≤ pr.r1.toReal ∧
      Real.exp ((pr.z : ℝ) * ul) ≤ pr.fl.toReal ∧
      Real.exp ((pr.z : ℝ) * uh) ≤ pr.fh.toReal ∧
      (∀ j ≤ n, ∀ d : ℝ,
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
        Real.exp (-(pr.z : ℝ) * d) *
          ((1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j))) :
    ∀ (rem j : Nat) {accR accL accLip : SInt},
      (0 < rem → k < j) → j + rem ≤ n + 1 →
      incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV selProds rem j =
        some (accR, accL, accLip) →
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
      let sumSub := ∑ idx ∈ Finset.Ico j (j + rem),
        signBinomWeight n p idx *
          μ_pair.real {ω | commonNoiseSum n idx (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((idx : ℝ) - (k : ℝ))}
      sumSub ≤ accR.toReal ∧ sumSub ≤ accL.toReal + accLip.toReal * (u - ul) := by
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s := Mixture.signNoiseBudget P
  set lam := (n : ℝ) * s
  set s0 := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1 := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  have hnV_pos : 0 < (n : ℝ) * (p * (1 - p)) := DInterval.pos_of_posGuard hnV_pg hnV_m
  intro rem
  induction rem with
  | zero =>
    intro j accR accL accLip _ _ h
    unfold incomingLoopSelNDI at h; injection h with h'
    rcases Prod.mk.inj h' with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    simp [SInt.toReal_zero]
  | succ rem ih =>
    intro j accR accL accLip hkj_fn hjrem h
    have hkj : k < j := hkj_fn (Nat.succ_pos rem)
    have hjn : j ≤ n := by omega
    unfold incomingLoopSelNDI at h
    dsimp only at h
    set direct := DInterval.add (DInterval.mulNat (Nat.sub n j) s0I) (DInterval.mulNat j s1I)
    set coupled := DInterval.mul lamI
      (DInterval.add (DInterval.ofNat 1)
        (DInterval.divPos
          (DInterval.mul (DInterval.sub (DInterval.ofNat j) (DInterval.mulNat n pI))
            (DInterval.sub alphaI pI))
          nV))
    set vS := SInt.min direct.hi coupled.hi
    set dl := DInterval.sub (DInterval.ofNat (Nat.sub j k)) uhI
    set dh := DInterval.sub (DInterval.ofNat (Nat.sub j k)) ulI
    by_cases hg1 : (SInt.ble SInt.zero vS && dl.posGuard && dh.posGuard) = true
    · simp only [hg1, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hg1
      rcases hg1 with ⟨⟨hvS_b, hdl_pg⟩, hdh_pg⟩
      have hvS_nn : 0 ≤ vS.toReal := by
        have hb := (SInt.ble_iff_toReal_le SInt.zero vS).mp hvS_b; rwa [SInt.toReal_zero] at hb
      set vj_real := ((n - j : ℕ) : ℝ) * s0 + (j : ℝ) * s1
      have hvj_dir : direct.mem vj_real :=
        DInterval.mem_add (DInterval.mem_mulNat (n - j) hs0I) (DInterval.mem_mulNat j hs1I)
      have hvj_coup_eq : vj_real =
          lam * (1 + ((j : ℝ) - (n : ℝ) * p) * (α - p) / ((n : ℝ) * (p * (1 - p)))) := by
        have hsub_n : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjn
        set D_np := (n : ℝ) * (p * (1 - p))
        have hD_ne : D_np ≠ 0 := hnV_pos.ne'
        have hstep1 : D_np * (lam * (1 + ((j : ℝ) - (n : ℝ) * p) * (α - p) / D_np)) =
            lam * (D_np + ((j : ℝ) - (n : ℝ) * p) * (α - p)) := by
          field_simp [hD_ne]
        have hmul : ((n : ℝ) * (p * (1 - p))) *
            (lam * (1 + ((j : ℝ) - (n : ℝ) * p) * (α - p) / ((n : ℝ) * (p * (1 - p))))) =
            ((n : ℝ) * (p * (1 - p))) * vj_real := by
          calc
            ((n : ℝ) * (p * (1 - p))) *
              (lam * (1 + ((j : ℝ) - (n : ℝ) * p) * (α - p) / ((n : ℝ) * (p * (1 - p)))))
              = lam * ((n : ℝ) * (p * (1 - p)) + ((j : ℝ) - (n : ℝ) * p) * (α - p)) := hstep1
            _ = (n : ℝ) * p * ((n : ℝ) - (j : ℝ)) * ((1 - α) * s) +
                (n : ℝ) * (1 - p) * (j : ℝ) * (α * s) := by
                  dsimp [lam]; ring
            _ = (n : ℝ) * p * ((n : ℝ) - (j : ℝ)) * ((1 - p) * s0) +
                (n : ℝ) * (1 - p) * (j : ℝ) * (p * s1) := by rw [← hs0_eq, ← hs1_eq]
            _ = ((n : ℝ) * (p * (1 - p))) * (((n - j : ℕ) : ℝ) * s0 + (j : ℝ) * s1) := by
                  rw [hsub_n]; ring
        exact (mul_left_cancel₀ hnV_pos.ne' hmul).symm
      have hvj_coup : coupled.mem vj_real := by
        rw [hvj_coup_eq]
        have hm := DInterval.mem_mul hlamI
          (DInterval.mem_add (DInterval.mem_ofNat 1)
            (DInterval.mem_divPos hnV_pg
              (DInterval.mem_mul
                (DInterval.mem_sub (DInterval.mem_ofNat j) (DInterval.mem_mulNat n hpI))
                (DInterval.mem_sub halphaI hpI))
              hnV_m))
        simpa using hm
      have hvj_le : vj_real ≤ vS.toReal := by
        dsimp [vS]; rw [SInt.toReal_min]; exact le_min hvj_dir.2 hvj_coup.2
      set jk : ℝ := (j : ℝ) - (k : ℝ)
      have hjk_nat : ((j - k : ℕ) : ℝ) = jk := Nat.cast_sub hkj.le
      have hdl_m : dl.mem (jk - uh) := by
        change (DInterval.sub (DInterval.ofNat (j - k)) uhI).mem (jk - uh)
        rw [← hjk_nat]; exact DInterval.mem_sub (DInterval.mem_ofNat (j - k)) huhI
      have hdh_m : dh.mem (jk - ul) := by
        change (DInterval.sub (DInterval.ofNat (j - k)) ulI).mem (jk - ul)
        rw [← hjk_nat]; exact DInterval.mem_sub (DInterval.mem_ofNat (j - k)) hulI
      have hdl_lo_pos : 0 < dl.lo.toReal := (DInterval.posGuard_iff dl).mp hdl_pg
      have hdh_lo_pos : 0 < dh.lo.toReal := (DInterval.posGuard_iff dh).mp hdh_pg
      have hd_lo_pos : 0 < jk - uh := hdl_lo_pos.trans_le hdl_m.1
      have hd_hi_pos : 0 < jk - ul := hdh_lo_pos.trans_le hdh_m.1
      have hdu_pos : 0 < jk - u := by linarith only [hu.2, hd_lo_pos]
      set vPt : DInterval := ⟨vS, vS⟩
      set dl2 := DInterval.sq dl
      set dh2 := DInterval.sq dh
      set denR := DInterval.add vPt dl2
      set denL := DInterval.add vPt dh2
      by_cases hg2 : (denR.posGuard && denL.posGuard) = true
      · simp only [hg2, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at hg2
        rcases hg2 with ⟨hdenR_pg, hdenL_pg⟩
        have hvPt_m : vPt.mem vS.toReal := ptP_mem vS
        have hdl2_m : dl2.mem ((jk - uh) ^ 2) := DInterval.mem_sq hdl_m
        have hdh2_m : dh2.mem ((jk - ul) ^ 2) := DInterval.mem_sq hdh_m
        have hdenR_m : denR.mem (vS.toReal + (jk - uh) ^ 2) := DInterval.mem_add hvPt_m hdl2_m
        have hdenL_m : denL.mem (vS.toReal + (jk - ul) ^ 2) := DInterval.mem_add hvPt_m hdh2_m
        set Pj : ℝ := μ_pair.real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ u - ((j : ℝ) - (k : ℝ))}
        have hPj_cant : Pj ≤ vS.toReal / (vS.toReal + (jk - u) ^ 2) := by
          have hc := prob_commonNoiseSum_le_cantelli
            (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
            (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
            (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
            hjn hvS_nn hvj_le hdu_pos
          have hev : -(jk - u) = u - ((j : ℝ) - (k : ℝ)) := by dsimp [jk]; ring
          simpa only [hev] using hc
        set r0Cand := (DInterval.divPos vPt denR).hi
        set l0Val := (DInterval.divPos vPt denL).hi
        have hr0_ge : Pj ≤ r0Cand.toReal := by
          have hsq_le : (jk - uh) ^ 2 ≤ (jk - u) ^ 2 :=
            pow_le_pow_left₀ hd_lo_pos.le (by linarith only [hu.2]) 2
          have hdiv_le : vS.toReal / (vS.toReal + (jk - u) ^ 2) ≤
              vS.toReal / (vS.toReal + (jk - uh) ^ 2) :=
            div_le_div_of_nonneg_left hvS_nn (by positivity) (by linarith only [hsq_le])
          exact hPj_cant.trans (hdiv_le.trans (DInterval.mem_divPos hdenR_pg hvPt_m hdenR_m).2)
        have hl0_m := DInterval.mem_divPos hdenL_pg hvPt_m hdenL_m
        split at h
        · cases h
        · rename_i lip0 hlip
          have hlip0_valid : ∀ d ∈ Icc (jk - uh) (jk - ul),
              2 * vS.toReal * d / (vS.toReal + d ^ 2) ^ 2 ≤ lip0.toReal := by
            by_cases hvz : Nat.beq vS.mag 0 = true
            · simp only [hvz, ↓reduceIte] at hlip; injection hlip with h'; subst h'
              intro d _
              have hm0 : vS.mag = 0 := Nat.eq_of_beq_eq_true hvz
              have hv0 : vS.toReal = 0 := by
                rcases vS with ⟨neg, mag⟩; dsimp at hm0; subst hm0
                simp [SInt.toReal, SInt.toInt]
              simp [hv0, SInt.toReal_zero]
            · simp only [hvz, Bool.false_eq_true, ↓reduceIte] at hlip
              have hv_pos : 0 < vS.toReal := by
                rcases eq_or_lt_of_le hvS_nn with hv_eq0 | hv_lt
                · exfalso; apply hvz
                  rcases vS with ⟨neg, mag⟩
                  unfold SInt.toReal SInt.toInt at hv_eq0
                  dsimp only at hv_eq0
                  have hG := prawitzGridScale_pos
                  have hint0 := (div_eq_zero_iff.mp hv_eq0.symm).resolve_right hG.ne'
                  have hint_z : (if neg = true then -(mag : ℤ) else (mag : ℤ)) = 0 := by
                    exact_mod_cast hint0
                  cases neg <;> simp at hint_z <;> simp [hint_z]
                · exact hv_lt
              by_cases hb1 : SInt.ble vS (DInterval.mulNat 3 dl2).lo = true
              · simp only [hb1, ↓reduceIte] at hlip
                set sqR := DInterval.sq denR
                cases hsqR : sqR.posGuard with
                | false => rw [hsqR] at hlip; simp at hlip
                | true =>
                  simp only [hsqR, ↓reduceIte] at hlip; injection hlip with h'; subst h'
                  intro d hd
                  have hv3 : vS.toReal ≤ 3 * (jk - uh) ^ 2 := by
                    have hle := (SInt.ble_iff_toReal_le _ _).mp hb1
                    have hm := (DInterval.mem_mulNat 3 hdl2_m).1
                    rw [Nat.cast_ofNat] at hm
                    exact hle.trans hm
                  have hstep := cantelli_deriv_le_of_v_le_three_sqFC hvS_nn hd_lo_pos hd.1 hv3
                  have hm := DInterval.mem_divPos hsqR
                    (DInterval.mem_mul (DInterval.mem_mulNat 2 hvPt_m) hdl_m)
                    (DInterval.mem_sq hdenR_m)
                  exact hstep.trans (by simpa [mul_assoc] using hm.2)
              · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hlip
                by_cases hb2 : SInt.ble (DInterval.mulNat 3 dh2).hi vS = true
                · simp only [hb2, ↓reduceIte] at hlip
                  set sqL := DInterval.sq denL
                  cases hsqL : sqL.posGuard with
                  | false => rw [hsqL] at hlip; simp at hlip
                  | true =>
                    simp only [hsqL, ↓reduceIte] at hlip; injection hlip with h'; subst h'
                    intro d hd
                    have hv3 : 3 * (jk - ul) ^ 2 ≤ vS.toReal := by
                      have hle := (SInt.ble_iff_toReal_le _ _).mp hb2
                      have hm := (DInterval.mem_mulNat 3 hdh2_m).2
                      rw [Nat.cast_ofNat] at hm
                      exact hm.trans hle
                    have hstep := cantelli_deriv_le_of_three_sq_le_vFC
                      (hd_lo_pos.trans_le hd.1) hd.2 hv3
                    have hm := DInterval.mem_divPos hsqL
                      (DInterval.mem_mul (DInterval.mem_mulNat 2 hvPt_m) hdh_m)
                      (DInterval.mem_sq hdenL_m)
                    exact hstep.trans (by simpa [mul_assoc] using hm.2)
                · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hlip
                  cases hsr3 : DInterval.sqrtChecked (DInterval.mulNat 3 vPt) with
                  | none => rw [hsr3] at hlip; simp at hlip
                  | some sr3V =>
                    rw [hsr3] at hlip; dsimp only at hlip
                    cases hsrp : sr3V.posGuard with
                    | false => rw [hsrp] at hlip; simp at hlip
                    | true =>
                      simp only [hsrp, ↓reduceIte] at hlip; injection hlip with h'; subst h'
                      intro d hd
                      have hstep := cantelli_deriv_le_amgm_peakFC hv_pos (hd_lo_pos.trans_le hd.1)
                      have hsr_m := DInterval.mem_sqrtChecked hsr3 (DInterval.mem_mulNat 3 hvPt_m)
                      have h98_m : (DInterval.ofURat ⟨9, 8⟩).mem (9 / 8 : ℝ) := by
                        have hm := DInterval.mem_ofURat (q := ⟨9, 8⟩) (by decide)
                        simpa [URat.toReal] using hm
                      have hm := DInterval.mem_divPos hsrp h98_m hsr_m
                      exact hstep.trans (by simpa using hm.2)
          have hl0_aff : Pj ≤ l0Val.toReal + lip0.toReal * (u - ul) := by
            have hcant_lip := cantelli_u_sub_le_lipFC hvS_nn hd_hi_pos hd_lo_pos hu hlip0_valid
            linarith only [hPj_cant, hl0_m.2, hcant_lip]
          cases hev : evalIncMgfNCands n j k alI ahI r0Cand l0Val lip0 (selProds j) with
          | none => rw [hev] at h; simp at h
          | some best =>
            rcases best with ⟨bestR, bestL, bestLip⟩
            rw [hev] at h
            cases hrec : incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV
                selProds rem (Nat.add j 1) with
            | none => rw [hrec] at h; simp at h
            | some rest =>
              rcases rest with ⟨restR, restL, restLip⟩
              rw [hrec] at h; dsimp only at h
              injection h with h'
              rcases Prod.mk.inj h' with ⟨rfl, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              have hprs_j : ∀ pr ∈ selProds j,
                  0 ≤ pr.r0.toReal ∧ 0 ≤ pr.r1.toReal ∧
                  Real.exp ((pr.z : ℝ) * ul) ≤ pr.fl.toReal ∧
                  Real.exp ((pr.z : ℝ) * uh) ≤ pr.fh.toReal ∧
                  Pj ≤ Real.exp (-(pr.z : ℝ) * (((j : ℝ) - (k : ℝ)) - u)) *
                    ((1 + pr.r0.toReal * (1 - α)) ^ (n - j) * (1 + pr.r1.toReal * α) ^ j) := by
                intro pr hpr
                obtain ⟨h1, h2, h3, h4, h5⟩ := hprs j pr hpr
                refine ⟨h1, h2, h3, h4, ?_⟩
                have hc := h5 j hjn (((j : ℝ) - (k : ℝ)) - u)
                have hev_eq : -(((j : ℝ) - (k : ℝ)) - u) = u - ((j : ℝ) - (k : ℝ)) := by ring
                simpa only [hev_eq] using hc
              obtain ⟨hbestR, hbestL⟩ :=
                evalIncMgfNCands_sound hkj hjn halI hahI hal0 hah1 hα_box hu hr0_ge hl0_aff hprs_j hev
              obtain ⟨hrestR, hrestL⟩ :=
                ih (j + 1) (fun _ => by omega) (by omega) hrec
              have hbj := (binomNMassBoundsDI_sound (by omega : 0 < n) hpl_v hpu_v hpu_le1 hp_box hjn).2
              set bjHi := (binomNMassBoundsDI n pl pu j).2
              have hbw_nn : 0 ≤ signBinomWeight n p j :=
                signBinomWeight_nonneg (pl.toReal_nonneg.trans hp_box.1) (hp_box.2.trans hpu_le1) j
              have hPj_nn : 0 ≤ Pj := measureReal_nonneg
              have hbj_nn : 0 ≤ bjHi.toReal := hbw_nn.trans hbj
              have htermR : signBinomWeight n p j * Pj ≤
                  (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestR, bestR⟩).hi.toReal := by
                have hm := DInterval.mem_mul (ptP_mem bjHi) (ptP_mem bestR)
                exact (mul_le_mul hbj hbestR hPj_nn hbj_nn).trans hm.2
              have hm_bL := DInterval.mem_mul (ptP_mem bjHi) (ptP_mem bestL)
              have hm_bLip := DInterval.mem_mul (ptP_mem bjHi) (ptP_mem bestLip)
              have htermL : signBinomWeight n p j * Pj ≤
                  (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestL, bestL⟩).hi.toReal +
                    (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestLip, bestLip⟩).hi.toReal * (u - ul) := by
                calc
                  signBinomWeight n p j * Pj
                    ≤ bjHi.toReal * (bestL.toReal + bestLip.toReal * (u - ul)) :=
                      mul_le_mul hbj hbestL hPj_nn hbj_nn
                  _ = bjHi.toReal * bestL.toReal + (bjHi.toReal * bestLip.toReal) * (u - ul) := by ring
                  _ ≤ (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestL, bestL⟩).hi.toReal +
                        (DInterval.mul ⟨bjHi, bjHi⟩ ⟨bestLip, bestLip⟩).hi.toReal * (u - ul) :=
                      add_le_add hm_bL.2 (mul_le_mul_of_nonneg_right hm_bLip.2 (sub_nonneg.mpr hu.1))
              have hsplit_sum :
                  (∑ idx ∈ Finset.Ico j (j + (rem + 1)),
                    signBinomWeight n p idx *
                      μ_pair.real {ω | commonNoiseSum n idx (fun i => (ω i).1) (fun i => (ω i).2) ≤
                        u - ((idx : ℝ) - (k : ℝ))}) =
                  signBinomWeight n p j * Pj +
                    ∑ idx ∈ Finset.Ico (j + 1) (j + 1 + rem),
                      signBinomWeight n p idx *
                        μ_pair.real {ω | commonNoiseSum n idx (fun i => (ω i).1) (fun i => (ω i).2) ≤
                          u - ((idx : ℝ) - (k : ℝ))} := by
                have heq_end : j + (rem + 1) = j + 1 + rem := by omega
                rw [heq_end, Finset.sum_eq_sum_Ico_succ_bot (by omega : j < j + 1 + rem)]
              dsimp only
              rw [hsplit_sum, SInt.toReal_add, SInt.toReal_add, SInt.toReal_add, add_mul]
              exact ⟨by linarith only [htermR, hrestR], by linarith only [htermL, hrestL]⟩
      · simp only [hg2, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hg1, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Configurable incoming per-count envelope parameterized by `incZs` and `mgfHorizon` (`j - k ≤ mgfHorizon`). -/
def incomingPerCountSlimNDI (incZs : List Nat) (mgfHorizon : Nat) (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    Option (SInt × SInt × SInt × SInt) :=
  let one := DInterval.ofNat 1
  let qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  let plLo : DInterval := ⟨plI.lo, plI.lo⟩
  let nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  if nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo then
    match buildIncProductsNDI n hiI qLo plLo o0 a1 ulI uhI incZs with
    | none => none
    | some prods =>
      let sel := fun j => if Nat.ble (Nat.sub j k) mgfHorizon then prods else []
      match incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV sel
              (Nat.sub n k) (Nat.add k 1) with
      | none => none
      | some (incR, incL, incLip) =>
        let t1 := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n puI)
        let t2 := DInterval.sub (DInterval.add (DInterval.ofNat k) uhI) (DInterval.mulNat n plI)
        let tHi := SInt.max (SInt.max (SInt.absVal t1.lo) (SInt.absVal t1.hi))
                            (SInt.max (SInt.absVal t2.lo) (SInt.absVal t2.hi))
        let expDen := DInterval.mulNat 2 (DInterval.add nVl ⟨loI.lo, loI.lo⟩)
        if !expDen.posGuard then none
        else
          let expArg := DInterval.divPos (DInterval.sq ⟨tHi, tHi⟩) expDen
          if SInt.blt expArg.hi (DInterval.ofNat 10).lo then
            match DInterval.sqrtChecked (DInterval.add nVh ⟨hiI.hi, hiI.hi⟩),
                  expNegNonnegChecked expArg with
            | some srDen, some eNeg =>
              if srDen.posGuard then
                let gaussLip := (DInterval.divPos (DInterval.mul phi0DI eNeg) srDen).lo
                let incTot := if SInt.ble incLip gaussLip then SInt.min incR incL else incR
                some (incTot, incL, incLip, gaussLip)
              else none
            | _, _ => none
          else
            some (incR, incL, incLip, SInt.zero)
  else none

private theorem incomingPerCountNDI_eq_slim (n k : Nat) (pl pu : URat)
    (plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval) :
    incomingPerCountNDI n k pl pu plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh =
      incomingPerCountSlimNDI [2, 3, 4, 6, 8] n n k pl pu
        plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh := by
  unfold incomingPerCountNDI incomingPerCountSlimNDI
  set nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  have hsel : ∀ (prods : List IncMgfProd) (rem j : Nat), j + rem ≤ n + 1 →
      incomingLoopNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV prods rem j =
        incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV
          (fun idx => if Nat.ble (Nat.sub idx k) n then prods else []) rem j := by
    intro prods rem
    induction rem with
    | zero => intros; rfl
    | succ rem' ih =>
      intro j hj
      unfold incomingLoopNDI incomingLoopSelNDI
      dsimp only
      have hle : Nat.ble (Nat.sub j k) n = true := Nat.ble_eq_true_of_le (by change j - k ≤ n; omega)
      rw [hle, ih (Nat.add j 1) (by change (j + 1) + rem' ≤ n + 1; omega)]
      simp only [↓reduceIte]
      convert rfl
  by_cases hg : (nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo) = true
  · simp only [hg, ↓reduceIte]
    cases buildIncProductsNDI n hiI (DInterval.sub (DInterval.ofNat 1) ⟨puI.hi, puI.hi⟩)
        ⟨plI.lo, plI.lo⟩ o0 a1 ulI uhI [2, 3, 4, 6, 8] with
    | none => rfl
    | some prods =>
      dsimp only
      by_cases hkn : k ≤ n
      · rw [hsel prods (Nat.sub n k) (Nat.add k 1) (by change (k + 1) + (n - k) ≤ n + 1; omega)]
        convert rfl
      · have h0 : Nat.sub n k = 0 := by change n - k = 0; omega
        rw [h0]; rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]

theorem incomingPerCountSlimNDI_sound {incZs : List Nat} {mgfHorizon : Nat}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n) {pl pu : URat}
    {plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval}
    {incTot incL incLip gaussLip : SInt}
    {hi_r al ah α ul uh u nvl_r nvh_r : ℝ}
    (h : incomingPerCountSlimNDI incZs mgfHorizon n k pl pu plI puI pI loI hiI lamI alI ahI alphaI ulI uhI
          s0I s1I o0 a1 nVl nVh = some (incTot, incL, incLip, gaussLip))
    (hpl_v : pl.valid = true) (hpu_v : pu.valid = true) (hpu_lt1 : pu.toReal < 1)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pl.toReal pu.toReal)
    (hplI : plI.mem pl.toReal) (hpuI : puI.mem pu.toReal)
    (hpI : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (hlo_le : loI.lo.toReal ≤ (n : ℝ) * Mixture.signNoiseBudget P)
    (hhiI : hiI.mem hi_r) (hhi_ge : (n : ℝ) * Mixture.signNoiseBudget P ≤ hi_r)
    (hlamI : lamI.mem ((n : ℝ) * Mixture.signNoiseBudget P))
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα_box : α ∈ Icc al ah) (halphaI : alphaI.mem α)
    (hulI : ulI.mem ul) (huhI : uhI.mem uh) (hu : u ∈ Icc ul uh)
    (hs0I : s0I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1I : s1I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_m : o0.mem o0.lo.toReal) (ha1_m : a1.mem a1.lo.toReal)
    (hLo0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0.lo.toReal ≤ x)
    (hLo1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1.lo.toReal ≤ x)
    (hs0_eq : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hs1_eq : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hnVl_m : nVl.mem nvl_r)
    (hnVl : nvl_r ≤ (n : ℝ) * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))))
    (hnVh_m : nVh.mem nvh_r)
    (hnVh : (n : ℝ) * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) ≤ nvh_r) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let sr := Real.sqrt (n : ℝ) * signScaleH P
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
    let incSum := ∑ j ∈ Finset.Ico (k + 1) (n + 1),
      signBinomWeight n p j *
        μ_pair.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))}
    incSum - gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / sr) ≤
        incTot.toReal - gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) ∧
      incSum - gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / sr) ≤
        incL.toReal - gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) +
          (incLip.toReal - gaussLip.toReal) * (u - ul) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s := Mixture.signNoiseBudget P
  set lam := (n : ℝ) * s
  set sr := Real.sqrt (n : ℝ) * signScaleH P
  set μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  have hlam_nn : 0 ≤ lam := mul_nonneg hn_pos.le hs_nn
  have hsr_pos : 0 < sr := mul_pos (Real.sqrt_pos.mpr hn_pos) (signScaleH_pos hP)
  have hsr_sq : sr ^ 2 = (n : ℝ) * (p * (1 - p)) + lam := by
    dsimp [sr, lam]
    have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
      exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
    have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p := by dsimp [p]; linarith only [hw]
    rw [mul_pow, Real.sq_sqrt hn_pos.le, signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance
    rw [hqc]; dsimp [p, s]; ring
  unfold incomingPerCountSlimNDI at h
  set one := DInterval.ofNat 1
  set qLo := DInterval.sub one ⟨puI.hi, puI.hi⟩
  set plLo : DInterval := ⟨plI.lo, plI.lo⟩
  set nV : DInterval := ⟨nVl.lo, nVh.hi⟩
  by_cases hg0 : (nV.posGuard && o0.posGuard && SInt.ble SInt.zero a1.lo) = true
  · simp only [hg0, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at hg0
    rcases hg0 with ⟨⟨hnV_pg, ho0_pg⟩, ha1_b⟩
    have ho0_pos : 0 < o0.lo.toReal := (DInterval.posGuard_iff o0).mp ho0_pg
    have ha1_nn : 0 ≤ a1.lo.toReal := by
      have hb := (SInt.ble_iff_toReal_le SInt.zero a1.lo).mp ha1_b; rwa [SInt.toReal_zero] at hb
    cases hprods : buildIncProductsNDI n hiI qLo plLo o0 a1 ulI uhI incZs with
    | none => rw [hprods] at h; simp at h
    | some prods =>
      rw [hprods] at h; dsimp only at h
      have hqLo_m : qLo.mem (1 - puI.hi.toReal) := by
        simpa [qLo, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptP_mem puI.hi)
      have hs0_lam : (1 - p) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
          (1 - α) * (lam / (n : ℝ)) := by
        dsimp [lam]; rw [mul_div_cancel_left₀ _ hn_pos.ne']; exact hs0_eq
      have hs1_lam : p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
          α * (lam / (n : ℝ)) := by
        dsimp [lam]; rw [mul_div_cancel_left₀ _ hn_pos.ne']; exact hs1_eq
      have hprs := buildIncProductsNDI_sound hP hn
        (ptP_mem plI.lo) (hplI.1.trans hp_box.1)
        hqLo_m (by linarith only [hp_box.2, hpuI.2])
        hhiI hhi_ge hlam_nn (hal0.trans hα_box.1) (hα_box.2.trans hah1)
        ho0_m ho0_pos ha1_m ha1_nn hulI huhI hLo0 hLo1 hs0_lam hs1_lam hprods
      set sel := fun j => if Nat.ble (Nat.sub j k) mgfHorizon then prods else []
      cases hloop : incomingLoopSelNDI n k pl pu pI lamI alI ahI alphaI ulI uhI s0I s1I nV sel
          (Nat.sub n k) (Nat.add k 1) with
      | none => rw [hloop] at h; simp at h
      | some incTriple =>
        rcases incTriple with ⟨incR, incL, incLip⟩
        rw [hloop] at h; dsimp only at h
        have hnV_mem : nV.mem ((n : ℝ) * (p * (1 - p))) :=
          ⟨hnVl_m.1.trans hnVl, hnVh.trans hnVh_m.2⟩
        obtain ⟨hloopR, hloopL⟩ := incomingLoopSelNDI_sound hP hpl_v hpu_v hpu_lt1.le hp_box hpI
          hlamI halI hahI hal0 hah1 hα_box halphaI hulI huhI hu hs0I hs1I hs0_eq hs1_eq
          hnV_mem hnV_pg
          (fun idx pr hpr => by
            dsimp [sel] at hpr
            split_ifs at hpr with hhz
            · exact hprs pr hpr
            · simp at hpr)
          (Nat.sub n k) (Nat.add k 1) (fun _ => Nat.lt_succ_self k)
          (by change (k + 1) + (n - k) ≤ n + 1; omega) hloop
        have hico_eq : Finset.Ico (Nat.add k 1) (Nat.add k 1 + Nat.sub n k) =
            Finset.Ico (k + 1) (n + 1) := by
          change Finset.Ico (k + 1) (k + 1 + (n - k)) = Finset.Ico (k + 1) (n + 1)
          rcases eq_or_lt_of_le hk with rfl | hlt
          · simp
          · congr 1; omega
        rw [hico_eq] at hloopR hloopL
        set incSum := ∑ j ∈ Finset.Ico (k + 1) (n + 1),
          signBinomWeight n p j *
            μ_pair.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
              u - ((j : ℝ) - (k : ℝ))}
        change incSum ≤ incR.toReal at hloopR
        change incSum ≤ incL.toReal + incLip.toReal * (u - ul) at hloopL
        have hPhi_mono : gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) ≤
            gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / sr) :=
          gaussianCDF_mono (div_le_div_of_nonneg_right (by linarith only [hu.1]) hsr_pos.le)
        set expDen := DInterval.mulNat 2 (DInterval.add nVl ⟨loI.lo, loI.lo⟩)
        cases hexpDen : expDen.posGuard with
        | false => rw [hexpDen] at h; simp at h
        | true =>
          simp only [hexpDen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          set t1 := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n puI)
          set t2 := DInterval.sub (DInterval.add (DInterval.ofNat k) uhI) (DInterval.mulNat n plI)
          set tHi := SInt.max (SInt.max (SInt.absVal t1.lo) (SInt.absVal t1.hi))
                              (SInt.max (SInt.absVal t2.lo) (SInt.absVal t2.hi))
          set expArg := DInterval.divPos (DInterval.sq ⟨tHi, tHi⟩) expDen
          by_cases hexp10 : SInt.blt expArg.hi (DInterval.ofNat 10).lo = true
          · simp only [hexp10, ↓reduceIte] at h
            cases hsrD : DInterval.sqrtChecked (DInterval.add nVh ⟨hiI.hi, hiI.hi⟩) with
            | none => rw [hsrD] at h; simp at h
            | some srDen =>
              rw [hsrD] at h
              cases heNeg : expNegNonnegChecked expArg with
              | none => rw [heNeg] at h; simp at h
              | some eNeg =>
                rw [heNeg] at h; dsimp only at h
                cases hsrDp : srDen.posGuard with
                | false => rw [hsrDp] at h; simp at h
                | true =>
                  simp only [hsrDp, ↓reduceIte] at h; injection h with h'
                  rcases Prod.mk.inj h' with ⟨hTot, h2⟩
                  rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
                  rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
                  set gLipS := (DInterval.divPos (DInterval.mul phi0DI eNeg) srDen).lo
                  have ht1_m : t1.mem ((k : ℝ) + ul - (n : ℝ) * pu.toReal) := by
                    simpa [t1] using DInterval.mem_sub
                      (DInterval.mem_add (DInterval.mem_ofNat k) hulI) (DInterval.mem_mulNat n hpuI)
                  have ht2_m : t2.mem ((k : ℝ) + uh - (n : ℝ) * pl.toReal) := by
                    simpa [t2] using DInterval.mem_sub
                      (DInterval.mem_add (DInterval.mem_ofNat k) huhI) (DInterval.mem_mulNat n hplI)
                  have htHi_ge : ∀ x ∈ Icc ul u, |(k : ℝ) + x - (n : ℝ) * p| ≤ tHi.toReal := by
                    intro x hx
                    have hnp_hi : (n : ℝ) * p ≤ (n : ℝ) * pu.toReal :=
                      mul_le_mul_of_nonneg_left hp_box.2 hn_pos.le
                    have hnp_lo : (n : ℝ) * pl.toReal ≤ (n : ℝ) * p :=
                      mul_le_mul_of_nonneg_left hp_box.1 hn_pos.le
                    have hx_lo : t1.lo.toReal ≤ (k : ℝ) + x - (n : ℝ) * p := by
                      linarith only [ht1_m.1, hx.1, hnp_hi]
                    have hx_hi : (k : ℝ) + x - (n : ℝ) * p ≤ t2.hi.toReal := by
                      linarith only [ht2_m.2, hx.2, hu.2, hnp_lo]
                    dsimp [tHi]
                    simp only [SInt.toReal_max, SInt.toReal_absVal]
                    have hm1 : |t1.lo.toReal| ≤
                        max (max |t1.lo.toReal| |t1.hi.toReal|) (max |t2.lo.toReal| |t2.hi.toReal|) :=
                      (le_max_left _ _).trans (le_max_left _ _)
                    have hm2 : |t2.hi.toReal| ≤
                        max (max |t1.lo.toReal| |t1.hi.toReal|) (max |t2.lo.toReal| |t2.hi.toReal|) :=
                      (le_max_right _ _).trans (le_max_right _ _)
                    rw [abs_le]
                    exact ⟨by linarith only [hx_lo, hm1, neg_abs_le t1.lo.toReal],
                           by linarith only [hx_hi, hm2, le_abs_self t2.hi.toReal]⟩
                  set denLo_val := 2 * (nvl_r + loI.lo.toReal)
                  have hexpDen_m : expDen.mem denLo_val := by
                    simpa [expDen, denLo_val] using DInterval.mem_mulNat 2
                      (DInterval.mem_add hnVl_m (ptP_mem loI.lo))
                  have hdenLo_pos : 0 < denLo_val := DInterval.pos_of_posGuard hexpDen hexpDen_m
                  have hdenLo_le : denLo_val ≤ 2 * sr ^ 2 := by
                    rw [hsr_sq]; dsimp [denLo_val]; linarith only [hnVl, hlo_le]
                  have hexpArg_m : expArg.mem (tHi.toReal ^ 2 / denLo_val) :=
                    DInterval.mem_divPos hexpDen (DInterval.mem_sq (ptP_mem tHi)) hexpDen_m
                  have heNeg_m := mem_expNegNonnegChecked heNeg hexpArg_m
                  have hsrHi_ge : sr ^ 2 ≤ nvh_r + hiI.hi.toReal := by
                    rw [hsr_sq]; linarith only [hnVh, hhi_ge, hhiI.2]
                  have hsrD_m := DInterval.mem_sqrtChecked hsrD
                    (DInterval.mem_add hnVh_m (ptP_mem hiI.hi))
                  have hgLip_m := DInterval.mem_divPos hsrDp
                    (DInterval.mem_mul mem_phi0DI heNeg_m) hsrD_m
                  have hgLip_deriv : ∀ x ∈ Icc ul u,
                      gLipS.toReal ≤ gaussianPDFReal 0 1 (((k : ℝ) + x - (n : ℝ) * p) / sr) / sr := by
                    intro x hx
                    have habs := htHi_ge x hx
                    have hsq_le : ((k : ℝ) + x - (n : ℝ) * p) ^ 2 ≤ tHi.toReal ^ 2 := by
                      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
                      rwa [sq_abs] at this
                    have harg_le : (((k : ℝ) + x - (n : ℝ) * p) / sr) ^ 2 / 2 ≤
                        tHi.toReal ^ 2 / denLo_val := by
                      have hid : (((k : ℝ) + x - (n : ℝ) * p) / sr) ^ 2 / 2 =
                          ((k : ℝ) + x - (n : ℝ) * p) ^ 2 / (2 * sr ^ 2) := by ring
                      rw [hid]
                      exact (div_le_div_of_nonneg_right hsq_le (by positivity)).trans
                        (div_le_div_of_nonneg_left (sq_nonneg _) hdenLo_pos hdenLo_le)
                    have hexp_ge : Real.exp (-(tHi.toReal ^ 2 / denLo_val)) ≤
                        Real.exp (-(((k : ℝ) + x - (n : ℝ) * p) / sr) ^ 2 / 2) :=
                      Real.exp_le_exp.mpr (by linarith only [harg_le])
                    have h2 : (gaussianPDFReal 0 1 0 * Real.exp (-(tHi.toReal ^ 2 / denLo_val))) /
                          Real.sqrt (nvh_r + hiI.hi.toReal) ≤
                        gaussianPDFReal 0 1 (((k : ℝ) + x - (n : ℝ) * p) / sr) / sr := by
                      rw [gaussianPDFReal_std_eq (((k : ℝ) + x - (n : ℝ) * p) / sr)]
                      have hnum_le : gaussianPDFReal 0 1 0 * Real.exp (-(tHi.toReal ^ 2 / denLo_val)) ≤
                          gaussianPDFReal 0 1 0 * Real.exp (-(((k : ℝ) + x - (n : ℝ) * p) / sr) ^ 2 / 2) :=
                        mul_le_mul_of_nonneg_left hexp_ge (gaussianPDFReal_nonneg 0 1 0)
                      have hsr_sqrt : sr ≤ Real.sqrt (nvh_r + hiI.hi.toReal) := by
                        rw [← Real.sqrt_sq hsr_pos.le]; exact Real.sqrt_le_sqrt hsrHi_ge
                      exact (div_le_div_of_nonneg_right hnum_le (Real.sqrt_nonneg _)).trans
                        (div_le_div_of_nonneg_left
                          (mul_nonneg (gaussianPDFReal_nonneg 0 1 0) (Real.exp_pos _).le)
                          hsr_pos hsr_sqrt)
                    exact hgLip_m.1.trans h2
                  have hPhi_lip : gLipS.toReal * (u - ul) ≤
                      gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / sr) -
                        gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) := by
                    let g : ℝ → ℝ := fun x =>
                      gaussianCDF (((k : ℝ) + x - (n : ℝ) * p) / sr) - gLipS.toReal * x
                    let g' : ℝ → ℝ := fun x =>
                      gaussianPDFReal 0 1 (((k : ℝ) + x - (n : ℝ) * p) / sr) / sr - gLipS.toReal
                    have hmono : MonotoneOn g (Icc ul u) := by
                      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc ul u) ?_ ?_ ?_
                      · intro x _; dsimp [g]
                        exact (((hasDerivAt_gaussianCDF _).continuousAt.comp
                          (by fun_prop : ContinuousAt (fun y : ℝ => ((k : ℝ) + y - (n : ℝ) * p) / sr) x)).sub
                          (continuousAt_const.mul continuousAt_id)).continuousWithinAt
                      · intro x _
                        have hin : HasDerivAt (fun y : ℝ => ((k : ℝ) + y - (n : ℝ) * p) / sr) (1 / sr) x := by
                          have h1 : HasDerivAt (fun y : ℝ => (k : ℝ) + y - (n : ℝ) * p) 1 x := by
                            simpa using ((hasDerivAt_id x).const_add (k : ℝ)).sub_const ((n : ℝ) * p)
                          exact h1.div_const sr
                        have hd_c : HasDerivAt (fun y : ℝ => gaussianCDF (((k : ℝ) + y - (n : ℝ) * p) / sr))
                            (gaussianPDFReal 0 1 (((k : ℝ) + x - (n : ℝ) * p) / sr) / sr) x :=
                          ((hasDerivAt_gaussianCDF _).comp x hin).congr_deriv (by ring)
                        have hdlip : HasDerivAt (fun y : ℝ => gLipS.toReal * y) gLipS.toReal x := by
                          simpa using (hasDerivAt_id x).const_mul gLipS.toReal
                        exact (hd_c.sub hdlip).hasDerivWithinAt
                      · intro x hx
                        dsimp [g']; linarith only [hgLip_deriv x (interior_subset hx)]
                    have hle := hmono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
                    dsimp [g] at hle; linarith only [hle]
                  have haff_bound :
                      incSum - gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / sr) ≤
                        incL.toReal - gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) +
                          (incLip.toReal - gLipS.toReal) * (u - ul) := by
                    linarith only [hloopL, hPhi_lip]
                  have htot_bound :
                      incSum - gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / sr) ≤
                        incTot.toReal - gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) := by
                    subst hTot
                    by_cases hcmp : SInt.ble incLip gLipS = true
                    · simp only [hcmp, ↓reduceIte, SInt.toReal_min]
                      have hle_lip := (SInt.ble_iff_toReal_le incLip gLipS).mp hcmp
                      have hneg_drift : (incLip.toReal - gLipS.toReal) * (u - ul) ≤ 0 :=
                        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle_lip]) (sub_nonneg.mpr hu.1)
                      rcases min_cases incR.toReal incL.toReal with ⟨hm, _⟩ | ⟨hm, _⟩
                      · rw [hm]; linarith only [hloopR, hPhi_mono]
                      · rw [hm]; linarith only [haff_bound, hneg_drift]
                    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
                      linarith only [hloopR, hPhi_mono]
                  exact ⟨htot_bound, haff_bound⟩
          · simp only [hexp10, Bool.false_eq_true, ↓reduceIte] at h
            injection h with h'
            rcases Prod.mk.inj h' with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
            rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
            rw [SInt.toReal_zero, sub_zero]
            exact ⟨by linarith only [hloopR, hPhi_mono], by linarith only [hloopL, hPhi_mono]⟩
  · simp [hg0] at h

/-- Incoming per-count hybrid Chebyshev + Bennett MGF + Gaussian Lipschitz envelope. -/
theorem incomingPerCountNDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n) {pl pu : URat}
    {plI puI pI loI hiI lamI alI ahI alphaI ulI uhI s0I s1I o0 a1 nVl nVh : DInterval}
    {incTot incL incLip gaussLip : SInt}
    {hi_r al ah α ul uh u nvl_r nvh_r : ℝ}
    (h : incomingPerCountNDI n k pl pu plI puI pI loI hiI lamI alI ahI alphaI ulI uhI
          s0I s1I o0 a1 nVl nVh = some (incTot, incL, incLip, gaussLip))
    (hpl_v : pl.valid = true) (hpu_v : pu.valid = true) (hpu_lt1 : pu.toReal < 1)
    (hp_box : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc pl.toReal pu.toReal)
    (hplI : plI.mem pl.toReal) (hpuI : puI.mem pu.toReal)
    (hpI : pI.mem (P (Ioi (0 : ℝ)) : ℝ))
    (hlo_le : loI.lo.toReal ≤ (n : ℝ) * Mixture.signNoiseBudget P)
    (hhiI : hiI.mem hi_r) (hhi_ge : (n : ℝ) * Mixture.signNoiseBudget P ≤ hi_r)
    (hlamI : lamI.mem ((n : ℝ) * Mixture.signNoiseBudget P))
    (halI : alI.mem al) (hahI : ahI.mem ah) (hal0 : 0 ≤ al) (hah1 : ah ≤ 1)
    (hα_box : α ∈ Icc al ah) (halphaI : alphaI.mem α)
    (hulI : ulI.mem ul) (huhI : uhI.mem uh) (hu : u ∈ Icc ul uh)
    (hs0I : s0I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1I : s1I.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ho0_m : o0.mem o0.lo.toReal) (ha1_m : a1.mem a1.lo.toReal)
    (hLo0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0.lo.toReal ≤ x)
    (hLo1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1.lo.toReal ≤ x)
    (hs0_eq : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hs1_eq : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P)
    (hnVl_m : nVl.mem nvl_r)
    (hnVl : nvl_r ≤ (n : ℝ) * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))))
    (hnVh_m : nVh.mem nvh_r)
    (hnVh : (n : ℝ) * ((P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ))) ≤ nvh_r) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let sr := Real.sqrt (n : ℝ) * signScaleH P
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
    let incSum := ∑ j ∈ Finset.Ico (k + 1) (n + 1),
      signBinomWeight n p j *
        μ_pair.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))}
    incSum - gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / sr) ≤
        incTot.toReal - gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) ∧
      incSum - gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / sr) ≤
        incL.toReal - gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / sr) +
          (incLip.toReal - gaussLip.toReal) * (u - ul) := by
  rw [incomingPerCountNDI_eq_slim] at h
  exact incomingPerCountSlimNDI_sound hP hn hk h hpl_v hpu_v hpu_lt1 hp_box hplI hpuI hpI
    hlo_le hhiI hhi_ge hlamI halI hahI hal0 hah1 hα_box halphaI hulI huhI hu hs0I hs1I
    ho0_m ha1_m hLo0 hLo1 hs0_eq hs1_eq hnVl_m hnVl hnVh_m hnVh

/-! ## 3. General-`n` Centered Binomial–Gaussian MVT Envelope (`centeredBinomGaussNDI_sound`) -/

private theorem choose_sub_mul_eqFC {n k : ℕ} (hk : k < n) :
    ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) = (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 by omega)
  have hsub : n - k = (n - 1 - k) + 1 := by omega
  have hn_succ : n = (n - 1) + 1 := by omega
  have hf1 : (n - k) * n.choose k * (k.factorial * (n - 1 - k).factorial) = n.factorial := by
    calc
      (n - k) * n.choose k * (k.factorial * (n - 1 - k).factorial)
        = n.choose k * k.factorial * ((n - k) * (n - 1 - k).factorial) := by ring
      _ = n.choose k * k.factorial * (n - k).factorial := by
            conv_rhs => rw [hsub, Nat.factorial_succ]; rw [← hsub]
      _ = n.factorial := h1
  have hf2 : n * (n - 1).choose k * (k.factorial * (n - 1 - k).factorial) = n.factorial := by
    calc
      n * (n - 1).choose k * (k.factorial * (n - 1 - k).factorial)
        = n * ((n - 1).choose k * k.factorial * (n - 1 - k).factorial) := by ring
      _ = n * (n - 1).factorial := by rw [h2]
      _ = n.factorial := by conv_rhs => rw [hn_succ, Nat.factorial_succ]; rw [ ← hn_succ]
  have heq_nat : (n - k) * n.choose k = n * (n - 1).choose k :=
    Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (hf1.trans hf2.symm)
  exact_mod_cast heq_nat

private theorem signBinomCDFN_deriv_eq_div {n k : Nat} (hk : k ≤ n) {x : ℝ} (hx1 : x ≠ 1) :
    HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (k + 1), signBinomWeight n t j)
      (-(((n - k : ℕ) : ℝ) * signBinomWeight n x k / (1 - x))) x := by
  have hsub1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have hfn : (fun t : ℝ => ∑ j ∈ Finset.range (k + 1), signBinomWeight k t j) = fun _ => 1 := by
      funext t; exact signBinomCDF_eq_one_of_le le_rfl t
    rw [hfn]; simpa using hasDerivAt_const x (1 : ℝ)
  · refine (hasDerivAt_signBinomCDF hlt x).congr_deriv ?_
    have habs := choose_sub_mul_eqFC hlt
    unfold signBinomWeight
    have hpow : (1 - x) ^ (n - k) = (1 - x) ^ (n - 1 - k) * (1 - x) := by
      have : n - k = (n - 1 - k) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow]
    have hdiv : ((n - k : ℕ) : ℝ) * ((Nat.choose n k : ℝ) * x ^ k * ((1 - x) ^ (n - 1 - k) * (1 - x))) / (1 - x) =
        ((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k) := by
      have : ((n - k : ℕ) : ℝ) * ((Nat.choose n k : ℝ) * x ^ k * ((1 - x) ^ (n - 1 - k) * (1 - x))) =
          (((n - k : ℕ) : ℝ) * (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k)) * (1 - x) := by ring
      rw [this, mul_div_cancel_right₀ _ hsub1]
    rw [hdiv, habs]; ring

private theorem centeredBinomGaussNEndDI_sound {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n)
    {pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd : DInterval} {out : SInt}
    {pl_r pu_r p pm w ul lam0 nvl_r nvh_r : ℝ}
    (h : centeredBinomGaussNEndDI n k pI pmI wI vmI cdfMid bd ulI nVl nVh lamEnd = some out)
    (hpl0 : 0 < pl_r) (hpu1 : pu_r < 1) (hp_box : p ∈ Icc pl_r pu_r)
    (hpm_eq : pm = (pl_r + pu_r) / 2) (hw_eq : w = (pu_r - pl_r) / 2)
    (hpI : ∀ x ∈ Icc pl_r pu_r, pI.mem x)
    (hpmI : pmI.mem pm) (hwI : wI.mem w)
    (hvmI : vmI.mem (pm * (1 - pm)))
    (hcdfMid : cdfMid.mem (∑ j ∈ Finset.range (k + 1), signBinomWeight n pm j))
    (hbd : ∀ x ∈ Icc pl_r pu_r, bd.mem (-(((n - k : ℕ) : ℝ) * signBinomWeight n x k / (1 - x))))
    (hulI : ulI.mem ul)
    (hnVl_m : nVl.mem nvl_r) (hnVl : ∀ x ∈ Icc pl_r pu_r, nvl_r ≤ (n : ℝ) * (x * (1 - x)))
    (hnVh_m : nVh.mem nvh_r) (hnVh : ∀ x ∈ Icc pl_r pu_r, (n : ℝ) * (x * (1 - x)) ≤ nvh_r)
    (hlam0_nn : 0 ≤ lam0) (hlamEnd : lamEnd.mem lam0) :
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
        gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam0)) ≤
      out.toReal := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  unfold centeredBinomGaussNEndDI at h
  set denLo := (DInterval.add nVl lamEnd).lo
  set denHi := (DInterval.add nVh lamEnd).hi
  by_cases hb0 : SInt.ble denLo denHi = true
  · simp only [hb0, ↓reduceIte] at h
    set denC : DInterval := ⟨denLo, denHi⟩
    cases hdcp : denC.posGuard with
    | false => rw [hdcp] at h; simp at h
    | true =>
      simp only [hdcp, ↓reduceIte] at h
      cases hsr : DInterval.sqrtChecked denC with
      | none => rw [hsr] at h; simp at h
      | some srC =>
        rw [hsr] at h; dsimp only at h
        cases hsrp : srC.posGuard with
        | false => rw [hsrp] at h; simp at h
        | true =>
          simp only [hsrp, ↓reduceIte] at h
          set numC := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n pI)
          set twoDen := DInterval.mulNat 2 denC
          set twoDenSr := DInterval.mul twoDen srC
          by_cases htd : (twoDen.posGuard && twoDenSr.posGuard) = true
          · simp only [htd, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at htd
            rcases htd with ⟨htd_pg, htds_pg⟩
            cases hePhi : expNegNonnegChecked (DInterval.divPos (DInterval.sq numC) twoDen) with
            | none => rw [hePhi] at h; simp at h
            | some ePhi =>
              rw [hePhi] at h; dsimp only at h
              set phiC := DInterval.mul phi0DI ePhi
              set one := DInterval.ofNat 1
              set termInner := DInterval.add
                (DInterval.divPos (DInterval.ofNat n) srC)
                (DInterval.divPos
                  (DInterval.mul (DInterval.mulNat n numC) (DInterval.sub one (DInterval.mulNat 2 pI)))
                  twoDenSr)
              set derivC := DInterval.add bd (DInterval.mul phiC termInner)
              set devMag := SInt.max (SInt.absVal derivC.lo) (SInt.absVal derivC.hi)
              set devS := (DInterval.mul ⟨devMag, devMag⟩ wI).hi
              set numMid := DInterval.sub (DInterval.add (DInterval.ofNat k) ulI) (DInterval.mulNat n pmI)
              set denMid := DInterval.add (DInterval.mulNat n vmI) lamEnd
              cases hnorm : normalLowerAnyDI numMid denMid with
              | none => rw [hnorm] at h; simp at h
              | some normMidLo =>
                rw [hnorm] at h; injection h with h'; subst h'
                have hpm_box : pm ∈ Icc pl_r pu_r := by
                  rw [hpm_eq]; exact ⟨by linarith only [hp_box.1, hp_box.2], by linarith only [hp_box.1, hp_box.2]⟩
                have hp_sub_pm : |p - pm| ≤ w := by
                  rw [hpm_eq, hw_eq, abs_le]
                  exact ⟨by linarith only [hp_box.1], by linarith only [hp_box.2]⟩
                let f : ℝ → ℝ := fun x =>
                  (∑ j ∈ Finset.range (k + 1), signBinomWeight n x j) -
                    gaussianCDF (((k : ℝ) + ul - (n : ℝ) * x) / Real.sqrt ((n : ℝ) * (x * (1 - x)) + lam0))
                let f' : ℝ → ℝ := fun x =>
                  -(((n - k : ℕ) : ℝ) * signBinomWeight n x k / (1 - x)) +
                    gaussianPDFReal 0 1 (((k : ℝ) + ul - (n : ℝ) * x) / Real.sqrt ((n : ℝ) * (x * (1 - x)) + lam0)) *
                      ((n : ℝ) / Real.sqrt ((n : ℝ) * (x * (1 - x)) + lam0) +
                        (n : ℝ) * ((k : ℝ) + ul - (n : ℝ) * x) * (1 - 2 * x) /
                          (2 * ((n : ℝ) * (x * (1 - x)) + lam0) * Real.sqrt ((n : ℝ) * (x * (1 - x)) + lam0)))
                have hdenC_m : ∀ x ∈ Icc pl_r pu_r, denC.mem ((n : ℝ) * (x * (1 - x)) + lam0) := by
                  intro x hx
                  have hlo := (DInterval.mem_add hnVl_m hlamEnd).1
                  have hhi := (DInterval.mem_add hnVh_m hlamEnd).2
                  have h1 : nvl_r + lam0 ≤ (n : ℝ) * (x * (1 - x)) + lam0 := by
                    have := hnVl x hx; linarith only [this]
                  have h2 : (n : ℝ) * (x * (1 - x)) + lam0 ≤ nvh_r + lam0 := by
                    have := hnVh x hx; linarith only [this]
                  exact ⟨hlo.trans h1, h2.trans hhi⟩
                have hf_deriv : ∀ x ∈ Icc pl_r pu_r, HasDerivAt f (f' x) x := by
                  intro x hx
                  have hx_pos : 0 < x := hpl0.trans_le hx.1
                  have hx_lt1 : x < 1 := hx.2.trans_lt hpu1
                  set Dx := (n : ℝ) * (x * (1 - x)) + lam0
                  have hDx_pos : 0 < Dx := by
                    have : 0 < x * (1 - x) := mul_pos hx_pos (sub_pos.mpr hx_lt1)
                    dsimp [Dx]; positivity
                  have hSx_pos : 0 < Real.sqrt Dx := Real.sqrt_pos.mpr hDx_pos
                  have hd_bin := signBinomCDFN_deriv_eq_div hk hx_lt1.ne
                  have hd_N : HasDerivAt (fun y : ℝ => (k : ℝ) + ul - (n : ℝ) * y) (-(n : ℝ)) x := by
                    have h1 : HasDerivAt (fun y : ℝ => (n : ℝ) * y) (n : ℝ) x := by
                      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
                    exact (h1.const_sub ((k : ℝ) + ul)).congr_deriv (by ring)
                  have hd_D : HasDerivAt (fun y : ℝ => (n : ℝ) * (y * (1 - y)) + lam0)
                      ((n : ℝ) * (1 - 2 * x)) x := by
                    have hrew : (fun y : ℝ => (n : ℝ) * (y * (1 - y)) + lam0) =
                        fun y => ((n : ℝ) * y - (n : ℝ) * y ^ 2) + lam0 := by funext y; ring
                    rw [hrew]
                    have h1 : HasDerivAt (fun y : ℝ => (n : ℝ) * y) (n : ℝ) x := by
                      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
                    have h2 : HasDerivAt (fun y : ℝ => (n : ℝ) * y ^ 2) (2 * (n : ℝ) * x) x :=
                      ((hasDerivAt_pow 2 x).const_mul (n : ℝ)).congr_deriv (by ring)
                    exact ((h1.sub h2).add_const lam0).congr_deriv (by ring)
                  have hd_S : HasDerivAt (fun y : ℝ => Real.sqrt ((n : ℝ) * (y * (1 - y)) + lam0))
                      ((n : ℝ) * (1 - 2 * x) / (2 * Real.sqrt Dx)) x :=
                    hd_D.sqrt hDx_pos.ne'
                  have hd_quot : HasDerivAt
                      (fun y : ℝ => ((k : ℝ) + ul - (n : ℝ) * y) / Real.sqrt ((n : ℝ) * (y * (1 - y)) + lam0))
                      (-((n : ℝ) / Real.sqrt Dx +
                        (n : ℝ) * ((k : ℝ) + ul - (n : ℝ) * x) * (1 - 2 * x) /
                          (2 * Dx * Real.sqrt Dx))) x := by
                    refine (hd_N.div hd_S hSx_pos.ne').congr_deriv ?_
                    change (-(n : ℝ) * Real.sqrt Dx -
                        ((k : ℝ) + ul - (n : ℝ) * x) * ((n : ℝ) * (1 - 2 * x) / (2 * Real.sqrt Dx))) /
                        Real.sqrt Dx ^ 2 =
                      -((n : ℝ) / Real.sqrt Dx +
                        (n : ℝ) * ((k : ℝ) + ul - (n : ℝ) * x) * (1 - 2 * x) / (2 * Dx * Real.sqrt Dx))
                    set S := Real.sqrt Dx
                    have hsqS : S ^ 2 = Dx := Real.sq_sqrt hDx_pos.le
                    have hDx_ne : Dx ≠ 0 := hDx_pos.ne'
                    have hS_ne : S ≠ 0 := hSx_pos.ne'
                    clear_value S Dx
                    field_simp [hDx_ne, hS_ne]
                    rw [hsqS]; ring
                  have hd_Phi := (hasDerivAt_gaussianCDF _).comp x hd_quot
                  exact (hd_bin.sub hd_Phi).congr_deriv (by dsimp [f', Dx]; ring)
                have hf'_bound : ∀ x ∈ Icc pl_r pu_r, ‖f' x‖ ≤ devMag.toReal := by
                  intro x hx
                  have hx_pos : 0 < x := hpl0.trans_le hx.1
                  have hx_lt1 : x < 1 := hx.2.trans_lt hpu1
                  set Dx := (n : ℝ) * (x * (1 - x)) + lam0
                  have hDx_pos : 0 < Dx := by
                    have : 0 < x * (1 - x) := mul_pos hx_pos (sub_pos.mpr hx_lt1)
                    dsimp [Dx]; positivity
                  set Sx := Real.sqrt Dx
                  set Nx := (k : ℝ) + ul - (n : ℝ) * x
                  have hden_x := hdenC_m x hx
                  have hsr_x := DInterval.mem_sqrtChecked hsr hden_x
                  have hnum_x : numC.mem Nx := by
                    simpa [numC, Nx] using DInterval.mem_sub
                      (DInterval.mem_add (DInterval.mem_ofNat k) hulI)
                      (DInterval.mem_mulNat n (hpI x hx))
                  have h2den_x : twoDen.mem (2 * Dx) := by
                    simpa [twoDen] using DInterval.mem_mulNat 2 hden_x
                  have h2densr_x : twoDenSr.mem (2 * Dx * Sx) :=
                    DInterval.mem_mul h2den_x hsr_x
                  have harg_eq : Nx ^ 2 / (2 * Dx) = (Nx / Sx) ^ 2 / 2 := by
                    have hsqS : Sx ^ 2 = Dx := Real.sq_sqrt hDx_pos.le
                    have hSx_ne : Sx ≠ 0 := (Real.sqrt_pos.mpr hDx_pos).ne'
                    field_simp [hDx_pos.ne', hSx_ne]
                    rw [hsqS]
                  have hePhi_x := mem_expNegNonnegChecked hePhi
                    (DInterval.mem_divPos htd_pg (DInterval.mem_sq hnum_x) h2den_x)
                  have hphi_x : phiC.mem (gaussianPDFReal 0 1 (Nx / Sx)) := by
                    rw [gaussianPDFReal_std_eq, neg_div, ← harg_eq]
                    exact DInterval.mem_mul mem_phi0DI hePhi_x
                  have hinner_x : termInner.mem ((n : ℝ) / Sx + (n : ℝ) * Nx * (1 - 2 * x) / (2 * Dx * Sx)) := by
                    have ht1 := DInterval.mem_divPos hsrp (DInterval.mem_ofNat n) hsr_x
                    have ht2 := DInterval.mem_divPos htds_pg
                      (DInterval.mem_mul (DInterval.mem_mulNat n hnum_x)
                        (DInterval.mem_sub (DInterval.mem_ofNat 1) (DInterval.mem_mulNat 2 (hpI x hx))))
                      h2densr_x
                    simpa [termInner, one, mul_assoc] using DInterval.mem_add ht1 ht2
                  have hderiv_x : derivC.mem (f' x) :=
                    DInterval.mem_add (hbd x hx) (DInterval.mem_mul hphi_x hinner_x)
                  rw [Real.norm_eq_abs, abs_le]
                  dsimp [devMag]
                  simp only [SInt.toReal_max, SInt.toReal_absVal]
                  exact ⟨by linarith only [hderiv_x.1, neg_abs_le derivC.lo.toReal,
                              le_max_left |derivC.lo.toReal| |derivC.hi.toReal|],
                         by linarith only [hderiv_x.2, le_abs_self derivC.hi.toReal,
                              le_max_right |derivC.lo.toReal| |derivC.hi.toReal|]⟩
                have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (fun x hx => (hf_deriv x hx).hasDerivWithinAt) hf'_bound
                  (convex_Icc pl_r pu_r) hpm_box hp_box
                rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
                have hdevMag_nn : 0 ≤ devMag.toReal := by
                  dsimp [devMag]; rw [SInt.toReal_max, SInt.toReal_absVal]
                  exact (abs_nonneg _).trans (le_max_left _ _)
                have hdev_le : |f p - f pm| ≤ devS.toReal := by
                  have hm := DInterval.mem_mul (ptP_mem devMag) hwI
                  exact hmvt.trans ((mul_le_mul_of_nonneg_left hp_sub_pm hdevMag_nn).trans hm.2)
                have hnumMid_m : numMid.mem ((k : ℝ) + ul - (n : ℝ) * pm) := by
                  simpa [numMid] using DInterval.mem_sub
                    (DInterval.mem_add (DInterval.mem_ofNat k) hulI) (DInterval.mem_mulNat n hpmI)
                have hdenMid_m : denMid.mem ((n : ℝ) * (pm * (1 - pm)) + lam0) := by
                  simpa [denMid] using DInterval.mem_add (DInterval.mem_mulNat n hvmI) hlamEnd
                have hnorm_lo := normalLowerAnyDI_sound hnorm hnumMid_m hdenMid_m
                have hfpm_le : f pm ≤ (DInterval.sub cdfMid ⟨normMidLo, normMidLo⟩).hi.toReal := by
                  have hm := DInterval.mem_sub hcdfMid (ptP_mem normMidLo)
                  dsimp [f]; linarith only [hm.2, hnorm_lo]
                rw [SInt.toReal_add]
                have hf_diff : f p - f pm ≤ |f p - f pm| := le_abs_self _
                dsimp [f] at hfpm_le hf_diff
                linarith only [hfpm_le, hf_diff, hdev_le]
          · simp [htd] at h
  · simp [hb0] at h

theorem centeredBinomGaussNDI_sound {n k : Nat} (hn : 1 ≤ n) (hk : k ≤ n) {pl pu : URat}
    {plI puI pI loI hiI ulI nVl nVh : DInterval} {out : SInt}
    {p lo_r hi_r lam ul u nvl_r nvh_r : ℝ}
    (h : centeredBinomGaussNDI n k pl pu plI puI pI loI hiI ulI nVl nVh = some out)
    (hpl_pos : pl.pos = true) (hpu_v : pu.valid = true) (hpu_lt1 : pu.toReal < 1)
    (hp_box : p ∈ Icc pl.toReal pu.toReal)
    (hplI : plI.mem pl.toReal) (hpuI : puI.mem pu.toReal)
    (hpI : ∀ x ∈ Icc pl.toReal pu.toReal, pI.mem x)
    (hlo_nn : 0 ≤ lo_r) (hloI : loI.mem lo_r) (hhiI : hiI.mem hi_r)
    (hlam : lam ∈ Icc lo_r hi_r)
    (hulI : ulI.mem ul) (hu_ge : ul ≤ u)
    (hnVl_m : nVl.mem nvl_r)
    (hnVl : ∀ x ∈ Icc pl.toReal pu.toReal, nvl_r ≤ (n : ℝ) * (x * (1 - x)))
    (hnVh_m : nVh.mem nvh_r)
    (hnVh : ∀ x ∈ Icc pl.toReal pu.toReal, (n : ℝ) * (x * (1 - x)) ≤ nvh_r) :
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
        gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam)) ≤
      out.toReal := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpl_v : pl.valid = true := URat.valid_of_pos hpl_pos
  have hpl_gt0 : 0 < pl.toReal := URat.toReal_pos_of_pos hpl_pos
  unfold centeredBinomGaussNDI at h
  dsimp only at h
  set pmI := DInterval.divNat (DInterval.add plI puI) 2
  set wI := DInterval.divNat (DInterval.sub puI plI) 2
  set one := DInterval.ofNat 1
  set oneSubP := DInterval.sub one pI
  cases hosp : oneSubP.posGuard with
  | false => simp [hosp] at h
  | true =>
    simp only [hosp, ↓reduceIte] at h
    set cdfMid := binomNCdfMidAux n pmI (Nat.add k 1)
    set bk := binomNMassBoundsDI n pl pu k
    set bd := DInterval.neg (DInterval.divPos (DInterval.mulNat (Nat.sub n k) ⟨bk.1, bk.2⟩) oneSubP)
    set vmI := DInterval.mul pmI (DInterval.sub one pmI)
    cases hLo : centeredBinomGaussNEndDI n k pI pmI wI vmI cdfMid bd ulI nVl nVh loI with
    | none => rw [hLo] at h; simp at h
    | some ansLo =>
      rw [hLo] at h
      cases hHi : centeredBinomGaussNEndDI n k pI pmI wI vmI cdfMid bd ulI nVl nVh hiI with
      | none => rw [hHi] at h; simp at h
      | some ansHi =>
        rw [hHi] at h; injection h with h'; subst h'
        set pm := (pl.toReal + pu.toReal) / 2
        set w := (pu.toReal - pl.toReal) / 2
        have hpmI : pmI.mem pm := DInterval.mem_divNat (DInterval.mem_add hplI hpuI) (by decide)
        have hwI : wI.mem w := DInterval.mem_divNat (DInterval.mem_sub hpuI hplI) (by decide)
        have hvmI : vmI.mem (pm * (1 - pm)) := by
          simpa [vmI, one] using DInterval.mem_mul hpmI (DInterval.mem_sub (DInterval.mem_ofNat 1) hpmI)
        have hcdfMid : cdfMid.mem (∑ j ∈ Finset.range (k + 1), signBinomWeight n pm j) :=
          mem_binomNCdfMidAux hpmI (k + 1)
        have hbd : ∀ x ∈ Icc pl.toReal pu.toReal,
            bd.mem (-(((n - k : ℕ) : ℝ) * signBinomWeight n x k / (1 - x))) := by
          intro x hx
          have hbk_x := binomNMassBoundsDI_sound hn hpl_v hpu_v hpu_lt1.le hx hk
          have hosp_x : oneSubP.mem (1 - x) := by
            simpa [oneSubP, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (hpI x hx)
          exact DInterval.mem_neg
            (DInterval.mem_divPos hosp (DInterval.mem_mulNat (n - k) hbk_x) hosp_x)
        have hendLo := centeredBinomGaussNEndDI_sound hn hk hLo hpl_gt0 hpu_lt1 hp_box rfl rfl
          hpI hpmI hwI hvmI hcdfMid hbd hulI hnVl_m hnVl hnVh_m hnVh hlo_nn hloI
        have hendHi := centeredBinomGaussNEndDI_sound hn hk hHi hpl_gt0 hpu_lt1 hp_box rfl rfl
          hpI hpmI hwI hvmI hcdfMid hbd hulI hnVl_m hnVl hnVh_m hnVh
          (hlo_nn.trans (hlam.1.trans hlam.2)) hhiI
        have hp_pos : 0 < p := hpl_gt0.trans_le hp_box.1
        have hp_lt1 : p < 1 := hp_box.2.trans_lt hpu_lt1
        have hv_pos : 0 < (n : ℝ) * (p * (1 - p)) := by
          have : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt1)
          positivity
        have hden_lam_pos : 0 < Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam) :=
          Real.sqrt_pos.mpr (by linarith only [hv_pos, hlo_nn, hlam.1])
        have hden_lo_pos : 0 < Real.sqrt ((n : ℝ) * (p * (1 - p)) + lo_r) :=
          Real.sqrt_pos.mpr (by linarith only [hv_pos, hlo_nn])
        have hu_step : gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam)) ≤
            gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam)) :=
          gaussianCDF_mono (div_le_div_of_nonneg_right (by linarith only [hu_ge]) hden_lam_pos.le)
        rw [SInt.toReal_max]
        rcases le_or_gt 0 ((k : ℝ) + ul - (n : ℝ) * p) with hnum_nn | hnum_neg
        · have harg : ((k : ℝ) + ul - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1 - p)) + hi_r) ≤
              ((k : ℝ) + ul - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam) :=
            div_le_div_of_nonneg_left hnum_nn hden_lam_pos
              (Real.sqrt_le_sqrt (by linarith only [hlam.2]))
          have hPhi := (gaussianCDF_mono harg).trans hu_step
          exact (by linarith only [hendHi, hPhi] : _ ≤ ansHi.toReal).trans (le_max_right _ _)
        · have harg : ((k : ℝ) + ul - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1 - p)) + lo_r) ≤
              ((k : ℝ) + ul - (n : ℝ) * p) / Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam) := by
            rw [div_le_div_iff₀ hden_lo_pos hden_lam_pos]
            have hle_s : Real.sqrt ((n : ℝ) * (p * (1 - p)) + lo_r) ≤
                Real.sqrt ((n : ℝ) * (p * (1 - p)) + lam) :=
              Real.sqrt_le_sqrt (by linarith only [hlam.1])
            nlinarith [hnum_neg, hle_s]
          have hPhi := (gaussianCDF_mono harg).trans hu_step
          exact (by linarith only [hendLo, hPhi] : _ ≤ ansLo.toReal).trans (le_max_left _ _)

/-! ## 4. General-`n` Single-Event Outgoing Witness Bound (`ownCdfSingleNDI_sound`) -/

private theorem finiteSingleBufferAt_valid (bIdx : Nat) :
    (finiteSingleBufferAt bIdx).valid = true := by
  unfold finiteSingleBufferAt
  rcases bIdx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | bIdx <;> rfl

/-- Zero-buffer (`B = 0`) single-event lower bound when `(n - k) * ∫ x^2 ∂ν₀ ≤ 0` (`S₀ = 0` a.e.). -/
private theorem prob_commonNoiseSum_gt_ge_single_event_zero
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hInt₀_sq : Integrable (fun x : ℝ => x ^ 2) ν₀)
    {a₁ r u : ℝ} (hBound₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x)
    (_hr0 : 0 ≤ r) (_hr1 : r ≤ 1)
    {n k : ℕ} (hk : k ≤ n)
    (hv0_np : ((n - k : ℕ) : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₀) ≤ 0)
    (hr_tail : r ≤ ν₁.real {x | u + ((k : ℝ) - 1) * a₁ < x}) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    1 - (1 - r) ^ k ≤
      μ.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
  dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  set b : ℝ := u + ((k : ℝ) - 1) * a₁
  let S_hi : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  have hcard_hi : S_hi.card = k := by
    have he : S_hi.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range k := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range, S_hi]
      exact ⟨fun ⟨i, hi, hm⟩ => hm ▸ hi, fun hm => ⟨⟨m, lt_of_lt_of_le hm hk⟩, hm, rfl⟩⟩
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, he, Finset.card_range]
  have hae_fst_zero : ∀ᵐ ω ∂μ, ∀ i : Fin n, ¬ i.val < k → (ω i).1 = 0 := by
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · exact Filter.Eventually.of_forall fun _ i hni => False.elim (hni i.isLt)
    · have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk_lt
      have hs0_nn : 0 ≤ ∫ x : ℝ, x ^ 2 ∂ν₀ := integral_nonneg fun _ => sq_nonneg _
      have hs0_z : (∫ x : ℝ, x ^ 2 ∂ν₀) = 0 := by nlinarith [hv0_np, hnk_pos, hs0_nn]
      have hz_sq := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => sq_nonneg x) hInt₀_sq).mp hs0_z
      have hz_id : ∀ᵐ x ∂ν₀, x = 0 := by
        filter_upwards [hz_sq] with x hx
        simp only [Pi.zero_apply, sq_eq_zero_iff] at hx; exact hx
      rw [ae_all_iff]
      intro i
      filter_upwards [Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i hz_id] with ω hω _
      exact hω
  let E_all_le : Set (Fin n → ℝ × ℝ) := ⋂ i ∈ S_hi, {ω | (ω i).2 ≤ b}
  have hE_all_meas : MeasurableSet E_all_le :=
    S_hi.measurableSet_biInter fun i _ =>
      measurableSet_le (measurable_snd.comp (measurable_pi_apply i)) measurable_const
  have hind_snd : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ × ℝ) => (ω i).2) μ :=
    (Mixture.pairedNoiseLaw_independent ν₀ ν₁ n).comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hprod_le : μ E_all_le = ∏ i ∈ S_hi, μ {ω | (ω i).2 ≤ b} :=
    hind_snd.measure_inter_preimage_eq_mul S_hi (fun _ _ => measurableSet_Iic)
  have hsingle_le : ∀ i ∈ S_hi, μ.real {ω | (ω i).2 ≤ b} ≤ 1 - r := by
    intro i _
    have hp_m := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
    have hm_snd : Measurable (fun ω : Fin n → ℝ × ℝ => (ω i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    have hpre : {ω : Fin n → ℝ × ℝ | (ω i).2 ≤ b} = (fun ω => (ω i).2) ⁻¹' Iic b := rfl
    have hmap_eq : μ.real {ω | (ω i).2 ≤ b} = ν₁.real (Iic b) := by
      rw [hpre, ← map_measureReal_apply hm_snd measurableSet_Iic, hp_m.map_eq]
    have hcompl : ν₁.real (Iic b) + ν₁.real {x | b < x} = 1 := by
      have hc : (Iic b)ᶜ = {x : ℝ | b < x} := compl_Iic
      rw [← hc, measureReal_compl measurableSet_Iic, probReal_univ]
      ring
    linarith only [hmap_eq, hcompl, hr_tail]
  have hE_all_real_le : μ.real E_all_le ≤ (1 - r) ^ k := by
    rw [measureReal_def, hprod_le, ENNReal.toReal_prod]
    have hpow : (∏ i ∈ S_hi, (μ {ω | (ω i).2 ≤ b}).toReal) ≤ ∏ _i ∈ S_hi, (1 - r) := by
      classical
      revert hsingle_le
      refine Finset.induction_on S_hi (by simp) ?_
      intro a s ha ih hle
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hle a (Finset.mem_insert_self a s))
        (ih fun j hj => hle j (Finset.mem_insert_of_mem hj))
        (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (ENNReal.toReal_nonneg.trans (hle a (Finset.mem_insert_self a s)))
    rwa [Finset.prod_const, hcard_hi] at hpow
  have hae_ge_neg : ∀ᵐ ω ∂μ, ∀ i ∈ S_hi, -a₁ ≤ (ω i).2 := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i hBound₁] with ω hω _
    exact hω
  have hsub_ae : E_all_leᶜ ≤ᵐ[μ]
      {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
    filter_upwards [hae_ge_neg, hae_fst_zero] with ω hω hfst hnot
    have hexists : ∃ i ∈ S_hi, b < (ω i).2 := by
      by_contra hno
      apply hnot
      exact mem_biInter fun i hi => not_lt.mp fun hgt => hno ⟨i, hi, hgt⟩
    obtain ⟨i₀, hi₀, hgt⟩ := hexists
    have hW_eq : commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) =
        ∑ i ∈ S_hi, (ω i).2 := by
      unfold commonNoiseSum
      have hunion : S_hi ∪ (Finset.univ.filter fun i : Fin n => ¬ i.val < k) = Finset.univ := by
        ext i; simp only [S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have hdisj : Disjoint S_hi (Finset.univ.filter fun i : Fin n => ¬ i.val < k) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      rw [← hunion, Finset.sum_union hdisj]
      have hz_lo : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k),
          if i.val < k then (ω i).2 else (ω i).1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hni := (Finset.mem_filter.mp hi).2
        simp [hni, hfst i hni]
      rw [hz_lo, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [(Finset.mem_filter.mp hi).2]
    have hsplit_sum : (∑ i ∈ S_hi, (ω i).2) = (ω i₀).2 + ∑ i ∈ S_hi.erase i₀, (ω i).2 :=
      (Finset.add_sum_erase _ _ hi₀).symm
    have hrest_ge : -(((k - 1 : ℕ) : ℝ) * a₁) ≤ ∑ i ∈ S_hi.erase i₀, (ω i).2 := by
      have hle := Finset.sum_le_sum fun i (hi : i ∈ S_hi.erase i₀) =>
        hω i (Finset.mem_of_mem_erase hi)
      rw [Finset.sum_const, Finset.card_erase_of_mem hi₀, hcard_hi, nsmul_eq_mul] at hle
      linarith only [hle]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk_pos
    rw [hk1] at hrest_ge
    change u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
    rw [hW_eq, hsplit_sum]
    dsimp [b] at hgt
    linarith only [hgt, hrest_ge]
  have hcompl_prob : μ.real E_all_leᶜ = 1 - μ.real E_all_le := by
    rw [measureReal_compl hE_all_meas, probReal_univ]
  have hmono : μ.real E_all_leᶜ ≤
      μ.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  linarith only [hE_all_real_le, hcompl_prob, hmono]

/-- Soundness of `ownCdfSingleNDI`: `1 - upB.toReal ≤ P(W_k > u)`. -/
theorem ownCdfSingleNDI_sound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k bIdx : Nat} (hk : k ≤ n)
    {uhI s0 s1 : DInterval} {o1S a0S a1S upB : SInt} {uh u : ℝ}
    (h : ownCdfSingleNDI n k bIdx uhI s0 s1 o1S a0S a1S = some upB)
    (huhI : uhI.mem uh) (hu_le : u ≤ uh)
    (hs0 : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1 : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (ha0S_nn : 0 ≤ a0S.toReal) (ha1S_nn : 0 ≤ a1S.toReal) (ho1S_nn : 0 ≤ o1S.toReal)
    (hIn0 : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a0S.toReal)
    (hbdd1 : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x ∧ x ≤ o1S.toReal) :
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
    1 - upB.toReal ≤
      μ_pair.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
  dsimp only
  unfold ownCdfSingleNDI at h
  cases hk0 : Nat.beq k 0 with
  | true => rw [hk0] at h; simp at h
  | false =>
    rw [hk0] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    have hk_pos : 1 ≤ k := by
      rcases k with _ | k'
      · simp at hk0
      · omega
    set one := DInterval.ofNat 1
    set oneS := one.lo
    set bU := finiteSingleBufferAt bIdx
    set bI_buf := DInterval.ofURat bU
    set a0Pt : DInterval := ⟨a0S, a0S⟩
    set a1Pt : DInterval := ⟨a1S, a1S⟩
    set o1Pt : DInterval := ⟨o1S, o1S⟩
    set bThresh := DInterval.add (DInterval.add uhI bI_buf) (DInterval.mulNat (Nat.sub k 1) a1Pt)
    set probLo : SInt :=
      if SInt.blt bThresh.hi (SInt.negate a1S) then oneS
      else if SInt.ble o1S bThresh.hi then SInt.zero
      else
        let bHiPt : DInterval := ⟨bThresh.hi, bThresh.hi⟩
        let num := DInterval.sub ⟨s1.lo, s1.lo⟩ (DInterval.mul a1Pt bHiPt)
        let den := DInterval.mul (DInterval.add o1Pt a1Pt) (DInterval.sub o1Pt bHiPt)
        if den.posGuard then SInt.maxZero (SInt.min oneS (DInterval.divPos num den).lo)
        else SInt.zero
    set oneSubP := DInterval.sub one ⟨probLo, probLo⟩
    set powHi := (DInterval.pow ⟨oneSubP.hi, oneSubP.hi⟩ k).hi
    set unionLo := SInt.maxZero (SInt.sub oneS powHi)
    set v0Hi := (DInterval.mulNat (Nat.sub n k) s0).hi
    set bufLo : SInt :=
      if Nat.beq bU.num 0 then
        if SInt.ble v0Hi SInt.zero then oneS else SInt.zero
      else
        let b2 := DInterval.sq bI_buf
        let den1 := DInterval.add ⟨v0Hi, v0Hi⟩ b2
        let den2 := DInterval.add bI_buf (DInterval.mulNat (Nat.sub n k) a0Pt)
        let c1 := if den1.posGuard then (DInterval.divPos b2 den1).lo else SInt.zero
        let c2 := if den2.posGuard then (DInterval.divPos bI_buf den2).lo else SInt.zero
        SInt.max c1 c2
    set bestLo := (DInterval.mul ⟨unionLo, unionLo⟩ ⟨bufLo, bufLo⟩).lo
    have hupB_eq : SInt.sub oneS bestLo = upB := h
    clear h
    have hbU_v : bU.valid = true := finiteSingleBufferAt_valid bIdx
    set B := bU.toReal
    have hB_nn : 0 ≤ B := bU.toReal_nonneg
    have hbI_m : bI_buf.mem B := DInterval.mem_ofURat hbU_v
    have honeS_eq : oneS.toReal = 1 := by
      dsimp [oneS, one]; rw [DInterval.toReal_ofNat_lo, Nat.cast_one]
    have hlhs_eq : 1 - upB.toReal = bestLo.toReal := by
      rw [← hupB_eq, SInt.toReal_sub, honeS_eq]; ring
    rw [hlhs_eq]
    -- 1. Single-copy tail bound `probLo.toReal ≤ ν₁.real {x | u + B + (k - 1) * a1S < x}`:
    set ν₀ := Mixture.negativeSignNoise P
    set ν₁ := Mixture.positiveSignNoise P
    set b_act := u + B + ((k : ℝ) - 1) * a1S.toReal
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk_pos
    have hbTh_m : bThresh.mem (uh + B + ((k : ℝ) - 1) * a1S.toReal) := by
      have hm := DInterval.mem_add (DInterval.mem_add huhI hbI_m)
        (DInterval.mem_mulNat (k - 1) (ptP_mem a1S))
      change (DInterval.add (DInterval.add uhI bI_buf)
        (DInterval.mulNat (k - 1) a1Pt)).mem _ at hm
      rwa [hk1_cast] at hm
    have hb_act_le : b_act ≤ bThresh.hi.toReal := by
      dsimp [b_act]; linarith only [hu_le, hbTh_m.2]
    have hmono_tail : ν₁.real {x | bThresh.hi.toReal < x} ≤ ν₁.real {x | b_act < x} :=
      measureReal_mono fun x hx => lt_of_le_of_lt hb_act_le hx
    obtain ⟨h1_one, h1_quad⟩ := single_copy_prob_gt_ge (μ := ν₁) measurable_id
      (Mixture.signNoises_centered hP).2 ha1S_nn ho1S_nn hbdd1
    have hprobLo : 0 ≤ probLo.toReal ∧ probLo.toReal ≤ 1 ∧
        probLo.toReal ≤ ν₁.real {x | b_act < x} := by
      dsimp only [probLo]
      by_cases hc1 : SInt.blt bThresh.hi (SInt.negate a1S) = true
      · simp only [hc1, ↓reduceIte, honeS_eq]
        have hlt := (SInt.blt_iff_toReal_lt _ _).mp hc1
        rw [SInt.toReal_negate] at hlt
        exact ⟨zero_le_one, le_rfl, (h1_one hlt).symm.le.trans hmono_tail⟩
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        have hge_neg : -a1S.toReal ≤ bThresh.hi.toReal := by
          by_contra hnot
          apply hc1
          rw [SInt.blt_iff_toReal_lt, SInt.toReal_negate]
          exact lt_of_not_ge hnot
        by_cases hc2 : SInt.ble o1S bThresh.hi = true
        · simp only [hc2, ↓reduceIte, SInt.toReal_zero]
          exact ⟨le_rfl, zero_le_one, measureReal_nonneg⟩
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
          have hlt_o1 : bThresh.hi.toReal < o1S.toReal := by
            by_contra hnot
            apply hc2
            rw [SInt.ble_iff_toReal_le]
            exact le_of_not_gt hnot
          set bHiPt : DInterval := ⟨bThresh.hi, bThresh.hi⟩
          set num := DInterval.sub ⟨s1.lo, s1.lo⟩ (DInterval.mul a1Pt bHiPt)
          set den := DInterval.mul (DInterval.add o1Pt a1Pt) (DInterval.sub o1Pt bHiPt)
          by_cases hdpg : den.posGuard = true
          · simp only [hdpg, ↓reduceIte]
            rw [SInt.toReal_maxZero, SInt.toReal_min, honeS_eq]
            have hnn_mz : 0 ≤ max 0 (min 1 (DInterval.divPos num den).lo.toReal) := le_max_left _ _
            have hle1_mz : max 0 (min 1 (DInterval.divPos num den).lo.toReal) ≤ 1 :=
              max_le zero_le_one (min_le_left _ _)
            have hnum_m := DInterval.mem_sub (ptP_mem s1.lo)
              (DInterval.mem_mul (ptP_mem a1S) (ptP_mem bThresh.hi))
            have hden_m := DInterval.mem_mul
              (DInterval.mem_add (ptP_mem o1S) (ptP_mem a1S))
              (DInterval.mem_sub (ptP_mem o1S) (ptP_mem bThresh.hi))
            have hdiv_m := DInterval.mem_divPos hdpg hnum_m hden_m
            have hden_pos : 0 < (o1S.toReal + a1S.toReal) * (o1S.toReal - bThresh.hi.toReal) :=
              mul_pos (by linarith only [ha1S_nn, hge_neg, hlt_o1]) (by linarith only [hlt_o1])
            have hq_le : (DInterval.divPos num den).lo.toReal ≤
                ((∫ x : ℝ, x ^ 2 ∂ν₁) - a1S.toReal * bThresh.hi.toReal) /
                  ((o1S.toReal + a1S.toReal) * (o1S.toReal - bThresh.hi.toReal)) :=
              hdiv_m.1.trans (div_le_div_of_nonneg_right
                (by linarith only [hs1.1]) hden_pos.le)
            have htail_ge := (h1_quad hge_neg hlt_o1).trans hmono_tail
            refine ⟨hnn_mz, hle1_mz, max_le measureReal_nonneg ?_⟩
            exact (min_le_right _ _).trans (hq_le.trans ((le_max_right _ _).trans htail_ge))
          · simp only [hdpg, Bool.false_eq_true, ↓reduceIte, SInt.toReal_zero]
            exact ⟨le_rfl, zero_le_one, measureReal_nonneg⟩
    -- 2. Union bound `unionLo.toReal ≤ 1 - (1 - probLo.toReal)^k`:
    have hunion_bnds : 0 ≤ unionLo.toReal ∧ unionLo.toReal ≤ 1 - (1 - probLo.toReal) ^ k := by
      dsimp [unionLo]
      rw [SInt.toReal_maxZero, SInt.toReal_sub, honeS_eq]
      have hosp_m : oneSubP.mem (1 - probLo.toReal) := by
        simpa [oneSubP, one] using DInterval.mem_sub (DInterval.mem_ofNat 1) (ptP_mem probLo)
      have hpow_m := DInterval.mem_pow (ptP_mem oneSubP.hi) k
      have h1sub_nn : 0 ≤ 1 - probLo.toReal := sub_nonneg.mpr hprobLo.2.1
      have h1sub_le1 : 1 - probLo.toReal ≤ 1 := by linarith only [hprobLo.1]
      have hpow_le : (1 - probLo.toReal) ^ k ≤ powHi.toReal :=
        (pow_le_pow_left₀ h1sub_nn hosp_m.2 k).trans hpow_m.2
      have hpow_le1 : (1 - probLo.toReal) ^ k ≤ 1 := pow_le_one₀ h1sub_nn h1sub_le1
      exact ⟨le_max_left _ _, max_le (sub_nonneg.mpr hpow_le1) (by linarith only [hpow_le])⟩
    -- 3. Split on `bU.num = 0` (`B = 0`) vs `bU.num > 0` (`0 < B`):
    set s0_r := ∫ x : ℝ, x ^ 2 ∂ν₀
    have hs0_nn : 0 ≤ s0_r := integral_nonneg fun _ => sq_nonneg _
    have hv0_m : (DInterval.mulNat (Nat.sub n k) s0).mem (((n - k : ℕ) : ℝ) * s0_r) :=
      DInterval.mem_mulNat (n - k) hs0
    have hv0Hi_ge : ((n - k : ℕ) : ℝ) * s0_r ≤ v0Hi.toReal := hv0_m.2
    have hBound1_lo : ∀ᵐ x ∂ν₁, -a1S.toReal ≤ x := by
      filter_upwards [hbdd1] with x hx; exact hx.1
    by_cases hnum0 : Nat.beq bU.num 0 = true
    · have hB_zero : B = 0 := by
        have hm0 : bU.num = 0 := Nat.eq_of_beq_eq_true hnum0
        dsimp [B]; unfold URat.toReal; simp [hm0]
      by_cases hv0_le0 : SInt.ble v0Hi SInt.zero = true
      · have hbuf_eq : bufLo = oneS := by dsimp [bufLo]; simp [hnum0, hv0_le0]
        have hv0_np : ((n - k : ℕ) : ℝ) * s0_r ≤ 0 := by
          have hb := (SInt.ble_iff_toReal_le v0Hi SInt.zero).mp hv0_le0
          rw [SInt.toReal_zero] at hb
          exact hv0Hi_ge.trans hb
        have htail0 : probLo.toReal ≤ ν₁.real {x | u + ((k : ℝ) - 1) * a1S.toReal < x} := by
          have hb_eq : b_act = u + ((k : ℝ) - 1) * a1S.toReal := by dsimp [b_act]; rw [hB_zero]; ring
          exact hb_eq ▸ hprobLo.2.2
        have hgt0 := prob_commonNoiseSum_gt_ge_single_event_zero ν₀ ν₁
          (Mixture.signNoises_integrable_sq hP).1 hBound1_lo hprobLo.1 hprobLo.2.1
          hk hv0_np htail0
        have hbest_m := DInterval.mem_mul (ptP_mem unionLo) (ptP_mem bufLo)
        dsimp only [bestLo]
        rw [hbuf_eq, honeS_eq, mul_one] at hbest_m
        rw [hbuf_eq]
        exact hbest_m.1.trans (hunion_bnds.2.trans hgt0)
      · have hbuf_eq : bufLo = SInt.zero := by dsimp [bufLo]; simp [hnum0, hv0_le0]
        have hbest_m := DInterval.mem_mul (ptP_mem unionLo) (ptP_mem bufLo)
        dsimp only [bestLo]
        rw [hbuf_eq, SInt.toReal_zero, mul_zero] at hbest_m
        rw [hbuf_eq]
        exact hbest_m.1.trans measureReal_nonneg
    · have hB_pos : 0 < B := by
        have hne : bU.num ≠ 0 := fun h0 => hnum0 (by simp [h0])
        have hpos_n : 0 < (bU.num : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        exact div_pos hpos_n (bU.den_pos_of_valid hbU_v)
      have hbuf_eq : bufLo =
          (let b2 := DInterval.sq bI_buf
           let den1 := DInterval.add ⟨v0Hi, v0Hi⟩ b2
           let den2 := DInterval.add bI_buf (DInterval.mulNat (Nat.sub n k) a0Pt)
           let c1 := if den1.posGuard then (DInterval.divPos b2 den1).lo else SInt.zero
           let c2 := if den2.posGuard then (DInterval.divPos bI_buf den2).lo else SInt.zero
           SInt.max c1 c2) := by dsimp [bufLo]; simp [hnum0]
      set b2 := DInterval.sq bI_buf
      set den1 := DInterval.add ⟨v0Hi, v0Hi⟩ b2
      set den2 := DInterval.add bI_buf (DInterval.mulNat (Nat.sub n k) a0Pt)
      set c1 := if den1.posGuard then (DInterval.divPos b2 den1).lo else SInt.zero
      set c2 := if den2.posGuard then (DInterval.divPos bI_buf den2).lo else SInt.zero
      have hc1_le : c1.toReal ≤ B ^ 2 / (((n - k : ℕ) : ℝ) * s0_r + B ^ 2) := by
        dsimp [c1]; split_ifs with hd1
        · have hm := DInterval.mem_divPos hd1 (DInterval.mem_sq hbI_m)
            (DInterval.mem_add (ptP_mem v0Hi) (DInterval.mem_sq hbI_m))
          exact hm.1.trans (div_le_div_of_nonneg_left (sq_nonneg B)
            (by positivity) (by linarith only [hv0Hi_ge]))
        · rw [SInt.toReal_zero]; positivity
      have hc2_le : c2.toReal ≤ B / (B + ((n - k : ℕ) : ℝ) * a0S.toReal) := by
        dsimp [c2]; split_ifs with hd2
        · have hm := DInterval.mem_divPos hd2 hbI_m
            (DInterval.mem_add hbI_m (DInterval.mem_mulNat (n - k) (ptP_mem a0S)))
          exact hm.1
        · rw [SInt.toReal_zero]; positivity
      have hbuf_le : bufLo.toReal ≤
          max (B ^ 2 / (((n - k : ℕ) : ℝ) * s0_r + B ^ 2))
              (B / (B + ((n - k : ℕ) : ℝ) * a0S.toReal)) := by
        rw [hbuf_eq]; dsimp only; rw [SInt.toReal_max]
        exact max_le_max hc1_le hc2_le
      have hgt := prob_commonNoiseSum_gt_ge_single_event ν₀ ν₁
        (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_centered hP).1
        ha0S_nn ha1S_nn hs0_nn le_rfl hIn0 hBound1_lo
        hprobLo.1 hprobLo.2.1 hk hB_pos hprobLo.2.2
      have hbest_m := DInterval.mem_mul (ptP_mem unionLo) (ptP_mem bufLo)
      rcases le_or_gt 0 bufLo.toReal with hbuf_nn | hbuf_neg
      · exact hbest_m.1.trans ((mul_le_mul hunion_bnds.2 hbuf_le hbuf_nn
          (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hprobLo.2.1)
            (by linarith only [hprobLo.1])))).trans hgt)
      · exact hbest_m.1.trans ((mul_nonpos_of_nonneg_of_nonpos hunion_bnds.1 hbuf_neg.le).trans
          measureReal_nonneg)

/-! ## 5. General-`n` Outgoing-Quartic Bernstein Bound & Farkas Dual Helpers -/

section IrreducibleProbHelpers

attribute [local irreducible]
  bernstein4BoundsDI
  evalDualLinearHiDI
  concave4DI
  quarticKDI
  DInterval.mul DInterval.divPos DInterval.invPos DInterval.sq DInterval.pow
  DInterval.mulNat DInterval.divNat DInterval.sqrtChecked
  DInterval.ofURat DInterval.ofSRat DInterval.hullURat
  DInterval.add DInterval.sub DInterval.neg DInterval.ofNat DInterval.posGuard
  SInt.add SInt.sub SInt.min SInt.max SInt.maxZero SInt.negate SInt.absVal SInt.ble SInt.blt

theorem leaf_quartic_bernsteinN_bound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k aa20 : Nat} (hn : 1 ≤ n) (hk : k ≤ n) (haa : 1 ≤ aa20)
    {H ul uh u : ℝ}
    (hku : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {ulI uhI s0 s1 vInt : DInterval}
    {bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS o0S o1S a0S a1S : SInt}
    (hbk_nn : 0 ≤ bkLo.toReal) (hbk_le : bkLo.toReal ≤ signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) k)
    (hcum : (∑ j ∈ Finset.range (k + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) ≤ cumBkHi.toReal)
    (hnorm : normLoS.toReal ≤ gaussianCDF (((k : ℝ) + ul - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
      (Real.sqrt (n : ℝ) * signScaleH P)))
    (hcent : (∑ j ∈ Finset.range (k + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) -
      gaussianCDF (((k : ℝ) + ul - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
        (Real.sqrt (n : ℝ) * signScaleH P)) ≤ centHiS.toReal)
    (hinc_aff : (∑ j ∈ Finset.Ico (k + 1) (n + 1),
      signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j *
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
          {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            u - ((j : ℝ) - (k : ℝ))}) -
      gaussianCDF (((k : ℝ) + u - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) / (Real.sqrt (n : ℝ) * signScaleH P)) ≤
      incLeftS.toReal -
        gaussianCDF (((k : ℝ) + ul - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
          (Real.sqrt (n : ℝ) * signScaleH P)) +
        (incLipS.toReal - gaussLipS.toReal) * (u - ul))
    (hulI : ulI.mem ul) (huhI : uhI.mem uh) (hu : u ∈ Icc ul uh)
    (hs0 : s0.mem (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P))
    (hs1 : s1.mem (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P))
    (hvInt : vInt.mem (Mixture.signCountVariance P n k))
    (ho0_nn : 0 ≤ o0S.toReal) (ho1_nn : 0 ≤ o1S.toReal)
    (ha0S_nn : 0 ≤ a0S.toReal) (ha1S_nn : 0 ≤ a1S.toReal)
    (hbdd0S : ∀ᵐ x ∂Mixture.negativeSignNoise P, -o0S.toReal ≤ x ∧ x ≤ a0S.toReal)
    (hbdd1S : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a1S.toReal ≤ x ∧ x ≤ o1S.toReal)
    (hdQ_pg : (DInterval.mul quarticKDI (DInterval.pow (DInterval.ofURat ⟨aa20, 20⟩) 4)).posGuard = true) :
    let aa := DInterval.ofURat ⟨aa20, 20⟩
    let denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
    let o0 : DInterval := ⟨o0S, o0S⟩
    let o1 : DInterval := ⟨o1S, o1S⟩
    let a0Pt : DInterval := ⟨a0S, a0S⟩
    let a1Pt : DInterval := ⟨a1S, a1S⟩
    let massLo : DInterval := ⟨bkLo, bkLo⟩
    let baseB := buildLeafQuarticBaseBNDI n k ulI uhI s0 s1 vInt aa denomQ o0 o1 a0Pt a1Pt
      bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS
    let a_r := (⟨aa20, 20⟩ : URat).toReal
    let D_Q := outgoingQuarticK * a_r ^ 4
    let m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    let cx_r : Fin 5 → ℝ := fun i =>
      ((n - k : ℕ) : ℝ) * bkLo.toReal *
        (a0S.toReal - o0S.toReal - 4 * (ul + (i.val : ℝ) / 4 * (uh - ul))) / D_Q
    let cy_r : Fin 5 → ℝ := fun i =>
      (k : ℝ) * bkLo.toReal *
        (o1S.toReal - a1S.toReal - 4 * (ul + (i.val : ℝ) / 4 * (uh - ul))) / D_Q
    ∃ (bReal : Fin 5 → ℝ) (t : ℝ),
      t ∈ Icc (0 : ℝ) 1 ∧
      (∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal) ∧
      (∀ i : Fin 5,
        let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
        (DInterval.divPos
          (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
            (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ).mem (cx_r i) ∧
        (DInterval.divPos
          (DInterval.mul (DInterval.mulNat k massLo)
            (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ).mem (cy_r i)) ∧
      rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)) ≤
        ∑ i : Fin 5, (bReal i + cx_r i * m0 + cy_r i * m1) * bernsteinBasis 4 i.val t := by
  dsimp (config := { iota := false, proj := false }) only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  set one := DInterval.ofNat 1
  set aa := DInterval.ofURat ⟨aa20, 20⟩
  set denomQ := DInterval.mul quarticKDI (DInterval.pow aa 4)
  set driftS := SInt.sub incLipS gaussLipS
  set baseIntS := SInt.add (SInt.min (SInt.sub cumBkHi normLoS) centHiS) incLeftS
  set interI := DInterval.sub ⟨baseIntS, baseIntS⟩ (DInterval.mul ⟨driftS, driftS⟩ ulI)
  set massLo : DInterval := ⟨bkLo, bkLo⟩
  set j4 := DInterval.add
    (DInterval.mulNat (Nat.sub n k) (DInterval.sq s0))
    (DInterval.mulNat k (DInterval.sq s1))
  set suppCost := DInterval.add
    (DInterval.mulNat (Nat.sub n k) (DInterval.mul (DInterval.mul ⟨o0S, o0S⟩ ⟨a0S, a0S⟩) s0))
    (DInterval.mulNat k (DInterval.mul (DInterval.mul ⟨a1S, a1S⟩ ⟨o1S, o1S⟩) s1))
  set conc := concave4DI vInt aa
  set negMass := DInterval.neg massLo
  set sc0 := DInterval.add
    (DInterval.divPos
      (DInterval.mul negMass (DInterval.sub (DInterval.add conc (DInterval.mulNat 3 j4)) suppCost))
      denomQ) interI
  set sc1 := DInterval.add
    (DInterval.divPos
      (DInterval.mul negMass (DInterval.neg (DInterval.mulNat 2 (DInterval.pow aa 3))))
      denomQ) ⟨driftS, driftS⟩
  set sc2 := DInterval.divPos
    (DInterval.mul negMass (DInterval.sub (DInterval.mulNat 3 (DInterval.sq aa)) (DInterval.mulNat 6 vInt)))
    denomQ
  set sc4 := DInterval.divPos (DInterval.mul negMass (DInterval.neg one)) denomQ
  set p := (P (Ioi (0 : ℝ)) : ℝ)
  set s0_r := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1_r := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set m0 := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set m1 := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set m40 := ∫ x : ℝ, x ^ 4 ∂Mixture.negativeSignNoise P
  set m41 := ∫ x : ℝ, x ^ 4 ∂Mixture.positiveSignNoise P
  set V_k := Mixture.signCountVariance P n k
  set μ := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  set W : (Fin n → ℝ × ℝ) → ℝ := fun ω => commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
  set a_r := (⟨aa20, 20⟩ : URat).toReal
  have ha_pos : 0 < a_r := by
    dsimp [a_r]; unfold URat.toReal
    have : (1 : ℝ) ≤ (aa20 : ℝ) := by exact_mod_cast haa
    positivity
  set D_Q := outgoingQuarticK * a_r ^ 4
  have hDQ_pos : 0 < D_Q := mul_pos outgoingQuarticK_pos (pow_pos ha_pos 4)
  set A_max := max (max o0S.toReal a0S.toReal) (max a1S.toReal o1S.toReal)
  have hA_nn : 0 ≤ A_max := le_max_of_le_left (le_max_of_le_left ho0_nn)
  have hB0_abs : ∀ᵐ x ∂Mixture.negativeSignNoise P, |x| ≤ A_max := by
    filter_upwards [hbdd0S] with x hx
    exact abs_le.mpr ⟨by linarith only [hx.1, le_max_left o0S.toReal a0S.toReal,
                                         le_max_left (max o0S.toReal a0S.toReal) (max a1S.toReal o1S.toReal)],
                      hx.2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hB1_abs : ∀ᵐ x ∂Mixture.positiveSignNoise P, |x| ≤ A_max := by
    filter_upwards [hbdd1S] with x hx
    exact abs_le.mpr ⟨by linarith only [hx.1, le_max_left a1S.toReal o1S.toReal,
                                         le_max_right (max o0S.toReal a0S.toReal) (max a1S.toReal o1S.toReal)],
                      hx.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨hW_int, hW1, hW2, hW3, hW4⟩ := commonNoiseSum_moments_up_to_four
    (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) hA_nn hB0_abs hB1_abs
    (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2 n k hk
  change ∀ r : ℕ, Integrable (fun ω => W ω ^ r) μ at hW_int
  change (∫ ω, W ω ∂μ) = 0 at hW1
  change (∫ ω, W ω ^ 2 ∂μ) = V_k at hW2
  change (∫ ω, W ω ^ 3 ∂μ) = ((n - k : ℕ) : ℝ) * m0 + (k : ℝ) * m1 at hW3
  change (∫ ω, W ω ^ 4 ∂μ) = ((n - k : ℕ) : ℝ) * m40 + (k : ℝ) * m41 +
    3 * (V_k ^ 2 - ((n - k : ℕ) : ℝ) * s0_r ^ 2 - (k : ℝ) * s1_r ^ 2) at hW4
  obtain ⟨_, _, _, _, _, _, _, _, _, hm40_le⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).1 ho0_nn ha0S_nn hbdd0S
  obtain ⟨_, _, _, _, _, _, _, _, _, hm41_le⟩ :=
    bounded_centered_measure_moments _ (Mixture.signNoises_centered hP).2 ha1S_nn ho1_nn hbdd1S
  change m40 ≤ (a0S.toReal - o0S.toReal) * m0 + o0S.toReal * a0S.toReal * s0_r at hm40_le
  change m41 ≤ (o1S.toReal - a1S.toReal) * m1 + a1S.toReal * o1S.toReal * s1_r at hm41_le
  have hWm : Measurable W :=
    measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) k
  have hPout_ge := prob_gt_ge_outgoingQuartic (μ := μ) hWm (fun r _ => hW_int r) u ha_pos
  have hG_int_eq : (∫ ω, outgoingQuarticG a_r (W ω - u) ∂μ) =
      -(∫ ω, W ω ^ 4 ∂μ) + 4 * u * (∫ ω, W ω ^ 3 ∂μ) +
        (3 * a_r ^ 2 - 6 * u ^ 2) * (∫ ω, W ω ^ 2 ∂μ) +
        (-u ^ 4 + 3 * a_r ^ 2 * u ^ 2 - 2 * a_r ^ 3 * u) := by
    have hexp : (fun ω => outgoingQuarticG a_r (W ω - u)) =
        fun ω =>
          ((-1 : ℝ) * W ω ^ 4 + (4 * u) * W ω ^ 3) +
          ((3 * a_r ^ 2 - 6 * u ^ 2) * W ω ^ 2 +
            ((4 * u ^ 3 - 6 * a_r ^ 2 * u + 2 * a_r ^ 3) * W ω +
              (-u ^ 4 + 3 * a_r ^ 2 * u ^ 2 - 2 * a_r ^ 3 * u))) := by
      funext ω; unfold outgoingQuarticG; ring
    have hW1_i : Integrable W μ :=
      (hW_int 1).congr (Filter.Eventually.of_forall fun ω => pow_one (W ω))
    have hi4 : Integrable (fun ω => (-1 : ℝ) * W ω ^ 4) μ := (hW_int 4).const_mul (-1 : ℝ)
    have hi3 : Integrable (fun ω => (4 * u) * W ω ^ 3) μ := (hW_int 3).const_mul (4 * u)
    have hi2 : Integrable (fun ω => (3 * a_r ^ 2 - 6 * u ^ 2) * W ω ^ 2) μ :=
      (hW_int 2).const_mul (3 * a_r ^ 2 - 6 * u ^ 2)
    have hi1 : Integrable (fun ω => (4 * u ^ 3 - 6 * a_r ^ 2 * u + 2 * a_r ^ 3) * W ω) μ :=
      hW1_i.const_mul (4 * u ^ 3 - 6 * a_r ^ 2 * u + 2 * a_r ^ 3)
    have hi0 : Integrable (fun _ : Fin n → ℝ × ℝ => -u ^ 4 + 3 * a_r ^ 2 * u ^ 2 - 2 * a_r ^ 3 * u) μ :=
      integrable_const _
    rw [hexp, integral_add (integrable_add_ptFC hi4 hi3) (integrable_add_ptFC hi2 (integrable_add_ptFC hi1 hi0)),
        integral_add hi4 hi3, integral_add hi2 (integrable_add_ptFC hi1 hi0), integral_add hi1 hi0,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        hW1, integral_const, probReal_univ, one_smul]
    ring
  set J4_r := ((n - k : ℕ) : ℝ) * s0_r ^ 2 + (k : ℝ) * s1_r ^ 2
  set supp_r := ((n - k : ℕ) : ℝ) * (o0S.toReal * a0S.toReal * s0_r) +
    (k : ℝ) * (a1S.toReal * o1S.toReal * s1_r)
  set Q_num := ((3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * J4_r) - supp_r) +
    (-2 * a_r ^ 3) * u + (3 * a_r ^ 2 - 6 * V_k) * u ^ 2 + (-1) * u ^ 4 -
    ((n - k : ℕ) : ℝ) * (a0S.toReal - o0S.toReal - 4 * u) * m0 -
    (k : ℝ) * (o1S.toReal - a1S.toReal - 4 * u) * m1
  have hQ_le_int : Q_num ≤ ∫ ω, outgoingQuarticG a_r (W ω - u) ∂μ := by
    rw [hG_int_eq, hW4, hW3, hW2]
    have hm0_t := mul_le_mul_of_nonneg_left hm40_le (Nat.cast_nonneg (n - k))
    have hm1_t := mul_le_mul_of_nonneg_left hm41_le (Nat.cast_nonneg k)
    dsimp [Q_num, J4_r, supp_r]
    linarith only [hm0_t, hm1_t,
      show ((n - k : ℕ) : ℝ) * ((a0S.toReal - o0S.toReal) * m0 + o0S.toReal * a0S.toReal * s0_r) =
        ((n - k : ℕ) : ℝ) * ((a0S.toReal - o0S.toReal) * m0) +
          ((n - k : ℕ) : ℝ) * (o0S.toReal * a0S.toReal * s0_r) by ring,
      show (k : ℝ) * ((o1S.toReal - a1S.toReal) * m1 + a1S.toReal * o1S.toReal * s1_r) =
        (k : ℝ) * ((o1S.toReal - a1S.toReal) * m1) +
          (k : ℝ) * (a1S.toReal * o1S.toReal * s1_r) by ring,
      show ((n - k : ℕ) : ℝ) * (a0S.toReal - o0S.toReal - 4 * u) * m0 +
          (k : ℝ) * (o1S.toReal - a1S.toReal - 4 * u) * m1 +
          4 * u * (((n - k : ℕ) : ℝ) * m0 + (k : ℝ) * m1) =
        ((n - k : ℕ) : ℝ) * ((a0S.toReal - o0S.toReal) * m0) +
          (k : ℝ) * ((o1S.toReal - a1S.toReal) * m1) by ring,
      show (3 * a_r ^ 2 - 6 * u ^ 2) * V_k + (-u ^ 4 + 3 * a_r ^ 2 * u ^ 2 - 2 * a_r ^ 3 * u) -
          3 * (V_k ^ 2 - (((n - k : ℕ) : ℝ) * s0_r ^ 2 + (k : ℝ) * s1_r ^ 2)) =
        (3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * (((n - k : ℕ) : ℝ) * s0_r ^ 2 + (k : ℝ) * s1_r ^ 2)) +
          (-2 * a_r ^ 3) * u + (3 * a_r ^ 2 - 6 * V_k) * u ^ 2 + (-1) * u ^ 4 by ring,
      show V_k ^ 2 - ((n - k : ℕ) : ℝ) * s0_r ^ 2 - (k : ℝ) * s1_r ^ 2 =
        V_k ^ 2 - (((n - k : ℕ) : ℝ) * s0_r ^ 2 + (k : ℝ) * s1_r ^ 2) by ring]
  have hQ_le_Pout : Q_num / D_Q ≤ μ.real {ω | u < W ω} :=
    (div_le_div_of_nonneg_right hQ_le_int hDQ_pos.le).trans hPout_ge
  have hloss_le : -signBinomWeight n p k * μ.real {ω | u < W ω} ≤ -bkLo.toReal * (Q_num / D_Q) := by
    rcases le_or_gt 0 (Q_num / D_Q) with hq0 | hqneg
    · have := mul_le_mul hbk_le hQ_le_Pout hq0 (hbk_nn.trans hbk_le)
      linarith only [this]
    · have h1 : -signBinomWeight n p k * μ.real {ω | u < W ω} ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hbk_nn, hbk_le]) measureReal_nonneg
      have h2 : 0 ≤ -bkLo.toReal * (Q_num / D_Q) := by nlinarith [hbk_nn, hqneg]
      exact h1.trans h2
  have hraw_count := rawSumCDF_le_signCount_outgoing_incoming hP hk hku
  change rawSumCDF P n H ≤
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
    signBinomWeight n p k * μ.real {ω | u < W ω} +
    ∑ j ∈ Finset.Ico (k + 1) (n + 1),
      signBinomWeight n p j *
        μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))} at hraw_count
  have hH_sr : H / Real.sqrt (n : ℝ) = ((k : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * signScaleH P) := by
    have hh_pos := signScaleH_pos hP
    have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    field_simp [hh_pos.ne', hsn.ne']
    linarith only [hku]
  have hbase_le : (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
      gaussianCDF (((k : ℝ) + ul - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * signScaleH P)) ≤
      (SInt.min (SInt.sub cumBkHi normLoS) centHiS).toReal := by
    rw [SInt.toReal_min, SInt.toReal_sub]
    exact le_min (by linarith only [hcum, hnorm]) hcent
  have hdiff_poly :
      rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)) ≤
        ((-bkLo.toReal * ((3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * J4_r) - supp_r) / D_Q +
            (baseIntS.toReal - driftS.toReal * ul)) +
          (-bkLo.toReal * (-2 * a_r ^ 3) / D_Q + driftS.toReal) * u +
          (-bkLo.toReal * (3 * a_r ^ 2 - 6 * V_k) / D_Q) * u ^ 2 +
          0 * u ^ 3 +
          (-bkLo.toReal * (-1) / D_Q) * u ^ 4) +
        (((n - k : ℕ) : ℝ) * bkLo.toReal * (a0S.toReal - o0S.toReal - 4 * u) / D_Q) * m0 +
        ((k : ℝ) * bkLo.toReal * (o1S.toReal - a1S.toReal - 4 * u) / D_Q) * m1 := by
    rw [hH_sr]
    have hb_eq : baseIntS.toReal =
        (SInt.min (SInt.sub cumBkHi normLoS) centHiS).toReal + incLeftS.toReal :=
      SInt.toReal_add _ _
    have hdr_eq : driftS.toReal = incLipS.toReal - gaussLipS.toReal := SInt.toReal_sub _ _
    have hrhs :
        ((-bkLo.toReal * ((3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * J4_r) - supp_r) / D_Q +
            (baseIntS.toReal - driftS.toReal * ul)) +
          (-bkLo.toReal * (-2 * a_r ^ 3) / D_Q + driftS.toReal) * u +
          (-bkLo.toReal * (3 * a_r ^ 2 - 6 * V_k) / D_Q) * u ^ 2 +
          0 * u ^ 3 +
          (-bkLo.toReal * (-1) / D_Q) * u ^ 4) +
        (((n - k : ℕ) : ℝ) * bkLo.toReal * (a0S.toReal - o0S.toReal - 4 * u) / D_Q) * m0 +
        ((k : ℝ) * bkLo.toReal * (o1S.toReal - a1S.toReal - 4 * u) / D_Q) * m1 =
        -bkLo.toReal * (Q_num / D_Q) +
          ((SInt.min (SInt.sub cumBkHi normLoS) centHiS).toReal +
            incLeftS.toReal + (incLipS.toReal - gaussLipS.toReal) * (u - ul)) := by
      rw [hb_eq, hdr_eq]; dsimp [Q_num]; field_simp [hDQ_pos.ne']; ring
    rw [hrhs]
    linarith only [hraw_count, hloss_le, hinc_aff, hbase_le]
  have haa_m : aa.mem a_r := DInterval.mem_ofURat rfl
  have hdQ_m : denomQ.mem D_Q := DInterval.mem_mul mem_quarticKDI (DInterval.mem_pow haa_m 4)
  have hnegM_m : negMass.mem (-bkLo.toReal) := DInterval.mem_neg (ptP_mem bkLo)
  have hconc_m : conc.mem (3 * a_r ^ 2 * V_k - 3 * V_k ^ 2) :=
    concave4DI_sound hvInt haa_m
  have hj4_m : j4.mem J4_r :=
    DInterval.mem_add (DInterval.mem_mulNat (n - k) (DInterval.mem_sq hs0))
      (DInterval.mem_mulNat k (DInterval.mem_sq hs1))
  have hsupp_m : suppCost.mem supp_r :=
    DInterval.mem_add
      (DInterval.mem_mulNat (n - k)
        (DInterval.mem_mul (DInterval.mem_mul (ptP_mem o0S) (ptP_mem a0S)) hs0))
      (DInterval.mem_mulNat k
        (DInterval.mem_mul (DInterval.mem_mul (ptP_mem a1S) (ptP_mem o1S)) hs1))
  have hinter_m : interI.mem (baseIntS.toReal - driftS.toReal * ul) :=
    DInterval.mem_sub (ptP_mem baseIntS) (DInterval.mem_mul (ptP_mem driftS) hulI)
  have hsc0_m : sc0.mem (-bkLo.toReal * ((3 * a_r ^ 2 * V_k - 3 * V_k ^ 2 + 3 * J4_r) - supp_r) / D_Q +
      (baseIntS.toReal - driftS.toReal * ul)) := DInterval.mem_add
    (DInterval.mem_divPos hdQ_pg
      (DInterval.mem_mul hnegM_m
        (DInterval.mem_sub (DInterval.mem_add hconc_m (by simpa using DInterval.mem_mulNat 3 hj4_m))
          hsupp_m)) hdQ_m) hinter_m
  have hsc1_m : sc1.mem (-bkLo.toReal * (-2 * a_r ^ 3) / D_Q + driftS.toReal) := DInterval.mem_add
    (DInterval.mem_divPos hdQ_pg
      (DInterval.mem_mul hnegM_m
        (by convert DInterval.mem_neg (DInterval.mem_mulNat 2 (DInterval.mem_pow haa_m 3)) using 1
            push_cast; ring))
      hdQ_m) (ptP_mem driftS)
  have hsc2_m : sc2.mem (-bkLo.toReal * (3 * a_r ^ 2 - 6 * V_k) / D_Q) := DInterval.mem_divPos hdQ_pg
    (DInterval.mem_mul hnegM_m
      (DInterval.mem_sub (by simpa using DInterval.mem_mulNat 3 (DInterval.mem_sq haa_m))
        (by simpa using DInterval.mem_mulNat 6 hvInt))) hdQ_m
  have hsc4_m : sc4.mem (-bkLo.toReal * (-1) / D_Q) := DInterval.mem_divPos hdQ_pg
    (DInterval.mem_mul hnegM_m
      (by simpa using DInterval.mem_neg (DInterval.mem_ofNat 1))) hdQ_m
  rcases hbern_eq : bernstein4BoundsDI ⟨sc0, sc1, sc2, DInterval.zero, sc4⟩ ulI uhI with ⟨bLo, baseB⟩
  have hbb_eq : buildLeafQuarticBaseBNDI n k ulI uhI s0 s1 vInt aa denomQ
      ⟨o0S, o0S⟩ ⟨o1S, o1S⟩ ⟨a0S, a0S⟩ ⟨a1S, a1S⟩
      bkLo cumBkHi normLoS centHiS incLeftS incLipS gaussLipS = baseB := by
    unfold buildLeafQuarticBaseBNDI
    dsimp (config := { iota := false, proj := false }) only
    rw [hbern_eq]
  rw [hbb_eq]
  obtain ⟨bReal, hb_bnds, hpoly_id⟩ := bernstein4BoundsDI_sound_eqFC hbern_eq
    hsc0_m hsc1_m hsc2_m DInterval.mem_zero hsc4_m hulI huhI
  have ht_exists : ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ ul + t * (uh - ul) = u := by
    rcases eq_or_lt_of_le (hu.1.trans hu.2) with heq | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith only [heq, hu.1, hu.2]⟩
    · have hpos : 0 < uh - ul := sub_pos.mpr hlt
      exact ⟨(u - ul) / (uh - ul),
        ⟨div_nonneg (sub_nonneg.mpr hu.1) hpos.le, (div_le_one hpos).mpr (by linarith only [hu.2])⟩,
        by field_simp [hpos.ne']; ring⟩
  obtain ⟨t, ht_mem, htu⟩ := ht_exists
  refine ⟨bReal, t, ht_mem, hb_bnds, ?_, ?_⟩
  · intro i
    set ph_r := ul + (i.val : ℝ) / 4 * (uh - ul)
    have hph_m : (DInterval.add ulI (DInterval.divNat
        (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)).mem ph_r := by
      have hm := DInterval.mem_add hulI
        (DInterval.mem_divNat (DInterval.mem_mulNat i.val (DInterval.mem_sub huhI hulI))
          (by decide : 1 ≤ 4))
      convert hm using 1; push_cast; ring
    refine ⟨?_, ?_⟩
    · have hm := DInterval.mem_divPos hdQ_pg
        (DInterval.mem_mul (DInterval.mem_mulNat (n - k) (ptP_mem bkLo))
          (DInterval.mem_sub (DInterval.mem_sub (ptP_mem a0S) (ptP_mem o0S))
            (by simpa using DInterval.mem_mulNat 4 hph_m))) hdQ_m
      simpa [mul_assoc] using hm
    · have hm := DInterval.mem_divPos hdQ_pg
        (DInterval.mem_mul (DInterval.mem_mulNat k (ptP_mem bkLo))
          (DInterval.mem_sub (DInterval.mem_sub (ptP_mem o1S) (ptP_mem a1S))
            (by simpa using DInterval.mem_mulNat 4 hph_m))) hdQ_m
      simpa [mul_assoc] using hm
  · have hcx_sum := bernstein4_affine_sum
      (((n - k : ℕ) : ℝ) * bkLo.toReal * (a0S.toReal - o0S.toReal) / D_Q)
      (-4 * (((n - k : ℕ) : ℝ) * bkLo.toReal) / D_Q) ul uh t
    have hcy_sum := bernstein4_affine_sum
      ((k : ℝ) * bkLo.toReal * (o1S.toReal - a1S.toReal) / D_Q)
      (-4 * ((k : ℝ) * bkLo.toReal) / D_Q) ul uh t
    have hpoly_t := hpoly_id t
    rw [htu] at hpoly_t hcx_sum hcy_sum
    have hsum_split :
        (∑ i : Fin 5,
          (bReal i +
            (((n - k : ℕ) : ℝ) * bkLo.toReal *
              (a0S.toReal - o0S.toReal - 4 * (ul + (i.val : ℝ) / 4 * (uh - ul))) / D_Q) * m0 +
            ((k : ℝ) * bkLo.toReal *
              (o1S.toReal - a1S.toReal - 4 * (ul + (i.val : ℝ) / 4 * (uh - ul))) / D_Q) * m1) *
          bernsteinBasis 4 i.val t) =
        (∑ i : Fin 5, bReal i * bernsteinBasis 4 i.val t) +
        (∑ i : Fin 5,
          (((n - k : ℕ) : ℝ) * bkLo.toReal * (a0S.toReal - o0S.toReal) / D_Q +
            (-4 * (((n - k : ℕ) : ℝ) * bkLo.toReal) / D_Q) *
              (ul + (i.val : ℝ) / 4 * (uh - ul))) * bernsteinBasis 4 i.val t) * m0 +
        (∑ i : Fin 5,
          ((k : ℝ) * bkLo.toReal * (o1S.toReal - a1S.toReal) / D_Q +
            (-4 * ((k : ℝ) * bkLo.toReal) / D_Q) *
              (ul + (i.val : ℝ) / 4 * (uh - ul))) * bernsteinBasis 4 i.val t) * m1 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum_split, hpoly_t, hcx_sum, hcy_sum]
    refine hdiff_poly.trans_eq ?_
    ring

theorem evalCoupledBernsteinNHi_sound
    {n k : Nat} {m0Box m1Box : DInterval}
    {planes : List (DInterval × DInterval × DInterval)}
    {baseB : Coeffs5SInt} {ulI uhI massLo a0Pt o0 a1Pt o1 denomQ : DInterval}
    {dw : DualWeights5}
    {m0 m1 : ℝ} {bReal cx_r cy_r : Fin 5 → ℝ}
    (hm0 : m0Box.mem m0) (hm1 : m1Box.mem m1) (hpl : PlaneListValid m0 m1 planes)
    (hb : ∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal)
    (hcxy : ∀ i : Fin 5,
      let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
          (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ).mem (cx_r i) ∧
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat k massLo)
          (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ).mem (cy_r i)) :
    ∀ i : Fin 5,
      bReal i + cx_r i * m0 + cy_r i * m1 ≤
        (evalCoupledBernsteinNHi n k m0Box m1Box planes baseB ulI uhI massLo
          a0Pt o0 a1Pt o1 denomQ dw).toReal := by
  intro i
  obtain ⟨hcxi, hcyi⟩ := hcxy i
  have hdual := evalDualLinearHiDI_sound hm0 hm1 hpl hcxi hcyi
    (bS := baseB.get i.val) (ws := dw.get i.val)
  have hbi := hb i
  have hstep : bReal i + cx_r i * m0 + cy_r i * m1 ≤
      (let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
       let cxI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
           (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
       let cyI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat k massLo)
           (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ
       evalDualLinearHiDI m0Box m1Box planes (baseB.get i.val) cxI cyI (dw.get i.val)).toReal := by
    dsimp only
    linarith only [hbi, hdual]
  unfold evalCoupledBernsteinNHi
  dsimp only
  simp only [SInt.toReal_max]
  rcases i with ⟨_ | _ | _ | _ | _ | iv, hi_lt⟩
  · exact hstep.trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _))))
  · exact hstep.trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _))))
  · exact hstep.trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · exact hstep.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact hstep.trans (le_max_right _ _)
  · omega

theorem checkNormPieceN_sound_false
    {n k : Nat} {m0Box m1Box : DInterval}
    {planesP : List (DInterval × DInterval × DInterval)}
    {baseB : Coeffs5SInt} {ulI uhI massLo a0Pt o0 a1Pt o1 denomQ sqNHi capDI cDen cxRho cyRho : DInterval}
    {rhoLoS offsetLoS : SInt} {dw : DualWeights5}
    {m0 m1 sqN_r cap_r : ℝ} {bReal cx_r cy_r : Fin 5 → ℝ}
    (hok : checkNormPieceN n k false m0Box m1Box planesP baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
             sqNHi capDI rhoLoS offsetLoS cDen cxRho cyRho dw = true)
    (hm0 : m0Box.mem m0) (hm1 : m1Box.mem m1) (hpl : PlaneListValid m0 m1 planesP)
    (hsqN_nn : 0 ≤ sqN_r) (hsqN : sqNHi.mem sqN_r) (hcap : capDI.mem cap_r)
    (hb : ∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal)
    (hcxy : ∀ i : Fin 5,
      let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
          (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ).mem (cx_r i) ∧
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat k massLo)
          (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ).mem (cy_r i)) :
    ∀ i : Fin 5, sqN_r * (bReal i + cx_r i * m0 + cy_r i * m1) - cap_r * rhoLoS.toReal ≤ 0 := by
  unfold checkNormPieceN at hok
  simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  intro i
  have hi_ok :
      (let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
       let cxI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
           (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
       let cyI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat k massLo)
           (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ
       let basePt : DInterval := ⟨baseB.get i.val, baseB.get i.val⟩
       let b1 := (DInterval.sub (DInterval.mul sqNHi basePt) (DInterval.mul capDI ⟨rhoLoS, rhoLoS⟩)).hi
       let ub := evalDualLinearHiDI m0Box m1Box planesP b1
         (DInterval.mul sqNHi cxI) (DInterval.mul sqNHi cyI) (dw.get i.val)
       SInt.ble ub SInt.zero) = true := by
    rcases i with ⟨_ | _ | _ | _ | _ | iv, hi_lt⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · omega
  dsimp only at hi_ok
  obtain ⟨hcxi, hcyi⟩ := hcxy i
  have hb1_m := DInterval.mem_sub
    (DInterval.mem_mul hsqN (ptP_mem (baseB.get i.val)))
    (DInterval.mem_mul hcap (ptP_mem rhoLoS))
  have hdual := evalDualLinearHiDI_sound hm0 hm1 hpl
    (DInterval.mem_mul hsqN hcxi) (DInterval.mem_mul hsqN hcyi)
    (bS := (DInterval.sub (DInterval.mul sqNHi ⟨baseB.get i.val, baseB.get i.val⟩)
      (DInterval.mul capDI ⟨rhoLoS, rhoLoS⟩)).hi)
    (ws := dw.get i.val)
  have hub_le := (SInt.ble_iff_toReal_le _ SInt.zero).mp hi_ok
  rw [SInt.toReal_zero] at hub_le
  have hbi_le := mul_le_mul_of_nonneg_left (hb i) hsqN_nn
  linarith only [hb1_m.2, hdual, hub_le, hbi_le,
    show sqN_r * (bReal i + cx_r i * m0 + cy_r i * m1) =
      sqN_r * bReal i + (sqN_r * cx_r i) * m0 + (sqN_r * cy_r i) * m1 by ring]

theorem checkNormPieceN_sound_true
    {n k : Nat} {m0Box m1Box : DInterval}
    {planesP : List (DInterval × DInterval × DInterval)}
    {baseB : Coeffs5SInt} {ulI uhI massLo a0Pt o0 a1Pt o1 denomQ sqNHi capDI cDen cxRho cyRho : DInterval}
    {rhoLoS offsetLoS : SInt} {dw : DualWeights5}
    {m0 m1 sqN_r c_r cx0_r cy0_r : ℝ} {bReal cx_r cy_r : Fin 5 → ℝ}
    (hok : checkNormPieceN n k true m0Box m1Box planesP baseB ulI uhI massLo a0Pt o0 a1Pt o1 denomQ
             sqNHi capDI rhoLoS offsetLoS cDen cxRho cyRho dw = true)
    (hm0 : m0Box.mem m0) (hm1 : m1Box.mem m1) (hpl : PlaneListValid m0 m1 planesP)
    (hsqN_nn : 0 ≤ sqN_r) (hsqN : sqNHi.mem sqN_r) (hcDen : cDen.mem c_r)
    (hcxRho : cxRho.mem cx0_r) (hcyRho : cyRho.mem cy0_r)
    (hb : ∀ i : Fin 5, bReal i ≤ (baseB.get i.val).toReal)
    (hcxy : ∀ i : Fin 5,
      let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
          (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ).mem (cx_r i) ∧
      (DInterval.divPos
        (DInterval.mul (DInterval.mulNat k massLo)
          (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ).mem (cy_r i)) :
    ∀ i : Fin 5,
      sqN_r * (bReal i + cx_r i * m0 + cy_r i * m1) -
        c_r * (offsetLoS.toReal + cx0_r * m0 + cy0_r * m1) ≤ 0 := by
  unfold checkNormPieceN at hok
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  intro i
  have hi_ok :
      (let phI := DInterval.add ulI (DInterval.divNat (DInterval.mulNat i.val (DInterval.sub uhI ulI)) 4)
       let cxI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat (Nat.sub n k) massLo)
           (DInterval.sub (DInterval.sub a0Pt o0) (DInterval.mulNat 4 phI))) denomQ
       let cyI := DInterval.divPos
         (DInterval.mul (DInterval.mulNat k massLo)
           (DInterval.sub (DInterval.sub o1 a1Pt) (DInterval.mulNat 4 phI))) denomQ
       let basePt : DInterval := ⟨baseB.get i.val, baseB.get i.val⟩
       let b2 := (DInterval.sub (DInterval.mul sqNHi basePt) (DInterval.mul cDen ⟨offsetLoS, offsetLoS⟩)).hi
       let ub := evalDualLinearHiDI m0Box m1Box planesP b2
         (DInterval.sub (DInterval.mul sqNHi cxI) (DInterval.mul cDen cxRho))
         (DInterval.sub (DInterval.mul sqNHi cyI) (DInterval.mul cDen cyRho)) (dw.get i.val)
       SInt.ble ub SInt.zero) = true := by
    rcases i with ⟨_ | _ | _ | _ | _ | iv, hi_lt⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · omega
  dsimp only at hi_ok
  obtain ⟨hcxi, hcyi⟩ := hcxy i
  have hb2_m := DInterval.mem_sub
    (DInterval.mem_mul hsqN (ptP_mem (baseB.get i.val)))
    (DInterval.mem_mul hcDen (ptP_mem offsetLoS))
  have hdual := evalDualLinearHiDI_sound hm0 hm1 hpl
    (DInterval.mem_sub (DInterval.mem_mul hsqN hcxi) (DInterval.mem_mul hcDen hcxRho))
    (DInterval.mem_sub (DInterval.mem_mul hsqN hcyi) (DInterval.mem_mul hcDen hcyRho))
    (bS := (DInterval.sub (DInterval.mul sqNHi ⟨baseB.get i.val, baseB.get i.val⟩)
      (DInterval.mul cDen ⟨offsetLoS, offsetLoS⟩)).hi)
    (ws := dw.get i.val)
  have hub_le := (SInt.ble_iff_toReal_le _ SInt.zero).mp hi_ok
  rw [SInt.toReal_zero] at hub_le
  have hbi_le := mul_le_mul_of_nonneg_left (hb i) hsqN_nn
  linarith only [hb2_m.2, hdual, hub_le, hbi_le,
    show sqN_r * (bReal i + cx_r i * m0 + cy_r i * m1) -
        c_r * (offsetLoS.toReal + cx0_r * m0 + cy0_r * m1) =
      (sqN_r * bReal i - c_r * offsetLoS.toReal) +
        (sqN_r * cx_r i - c_r * cx0_r) * m0 +
        (sqN_r * cy_r i - c_r * cy0_r) * m1 by ring]

end IrreducibleProbHelpers

end BerryEsseen
