module

public import Sharp.BinomialWindow

/-! The two endpoints of a phase interval may each have their own
probability partition. Interpolating their verified lower bounds with
the signed Gaussian curvature recovers the gain at every interior phase. -/

@[expose] public section
noncomputable section
open BerryEsseen ProbabilityTheory Set
namespace Sharp

def CountRectangle.endpoint (r : CountRectangle) (d : CountDomain) (x : ℚ) : EndpointTarget :=
  ⟨r.count,r.probability.lo,r.probability.hi,x,r.witness.val.gainAt d.separation x⟩

def CountRectangle.checkCurvatureAt (r : CountRectangle) (d : CountDomain) (n : ℕ) : Bool :=
  let den := n*r.variance.lo
  let root := RationalRoot.lower den
  let curvature := 2*r.witness.val.gain₂/d.separation^2
  let neg := max 0 (-(r.offsetAt d n).lo-r.phase.lo)
  decide (0 < r.count ∧ r.count < n ∧ 0 < r.probability.lo ∧ r.probability.hi < 1 ∧
    r.phase.lo < r.phase.hi ∧ 0 < d.separation ∧ 0 < den ∧ 0 < root ∧ 0 < (r.massRangeAt n).lo ∧
    0 ≤ curvature ∧ min (243/1000) ((39895/100000)*(neg/root)) ≤ curvature*(den*(r.massRangeAt n).lo))

theorem CountRectangle.referenceAt {n : ℕ} {r : CountRectangle} {d : CountDomain} (test : r.checkCurvatureAt d n)
    {left right : List Endpoint}
    (hl : (r.endpoint d r.phase.lo).chain n r.probability.lo left)
    (hr : (r.endpoint d r.phase.hi).chain n r.probability.lo right)
    {p u : ℝ} (mass : r.probability.Contains p) (phase : r.phase.Contains u)
    (delta : (r.offsetAt d n).Contains (r.count-n*p)) :
    let s := r.witness.val
    s.allowance (-u/(d.separation:ℝ)) - s.credit ≤ referenceGain (r.count-n*p)
      (Real.sqrt (n*(p*(1-p)))) (binomialMass n r.count p)
      (esseenConstant*bernoulliMoment (p*(1-p))/Real.sqrt n -
        ∑ j ∈ Finset.range (r.count+1), binomialMass n j p) u := by
  intro s
  obtain ⟨kpos,kn,pl,ph,ends,sep,den,root,mp,curv,cap⟩ := of_decide_eq_true test
  have l := (r.endpoint d r.phase.lo).sound hl mass
  have h := (r.endpoint d r.phase.hi).sound hr mass
  let f := referenceGain (r.count-n*p) (Real.sqrt (n*(p*(1-p)))) (binomialMass n r.count p)
      (esseenConstant*bernoulliMoment (p*(1-p))/Real.sqrt n -
        ∑ j ∈ Finset.range (r.count+1), binomialMass n j p)
  change ((s.gainAt d.separation r.phase.lo:ℚ):ℝ) ≤ f r.phase.lo at l
  change ((s.gainAt d.separation r.phase.hi:ℚ):ℝ) ≤ f r.phase.hi at h
  let v := n*r.variance.lo
  let m := (r.massRangeAt n).lo
  let D := (r.offsetAt d n).lo
  have vp : (0:ℝ) < v := (Rat.cast_pos (K:=ℝ)).mpr den
  have vr : (v:ℝ) ≤ n*(p*(1-p)) := by
    change ((n*r.variance.lo:ℚ):ℝ) ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_left (varianceMin_sound mass) (Nat.cast_nonneg n)
  have rootLo := (RationalRoot.real_bounds den.le).1.trans (Real.sqrt_le_sqrt vr)
  have massLo := (r.massRangeAt_sound mass pl.le ph.le kpos kn).1
  have limit := (Rat.cast_le (K:=ℝ)).mpr cap
  have curvature := (Rat.cast_nonneg (K:=ℝ)).mpr curv
  push_cast at limit curvature
  have e : (0:ℝ) < d.separation := by exact_mod_cast sep
  have ab : (r.phase.lo:ℝ) < r.phase.hi := by exact_mod_cast ends
  have q := gaussian_gain_chord ab phase l h (curvature := 2*(s.gain₂:ℝ)/(d.separation:ℝ)^2) (fun x hx =>
    enclosed_gaussian_curvature hx.1 delta.1 ((Rat.cast_pos (K:=ℝ)).mpr root) rootLo vp
      (by rw [Real.sq_sqrt (vp.trans_le vr).le]; exact vr)
      ((Rat.cast_pos (K:=ℝ)).mpr mp) massLo curvature (by simpa only [v,Rat.cast_mul,Rat.cast_natCast] using limit))
  simp only [Phase.gainAt,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,Rat.cast_div] at q
  have id := quadratic_gain_identity (s.gain₀:ℝ) s.gain₁ s.gain₂ ab e (u := u)
  unfold Phase.allowance
  dsimp only at id
  rw [add_sub_cancel_right,id]
  exact q

end Sharp
