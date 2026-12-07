module

public import BerryEsseen.Certificates.SignedMesh.Coarse
public import BerryEsseen.Analysis.StationaryExteriorScore
import all BerryEsseen.Analysis.StationaryExteriorScore
import all BerryEsseen.Certificates.EarlierBinary.DirectedGap

/-! # A binomial score reserve on both sides of the mean

For a count within 0.63 of the mean, the same count is within 0.65 of
both endpoints of its probability cell. Directed endpoint prices and the
second-derivative chord bound give a strict reserve for every probability
in the cell, including both endpoints. -/

@[expose] public section
noncomputable section
namespace BerryEsseen.BinaryGrid.SignedMesh
open Set

private theorem pointPass_sound {n k a : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (ha : 0 < a) (had : a < denominator) (accept : pointPass n k a = true) :
    binaryRightScore ((a:ℝ)/denominator) n k ≤ 409685/1000000 := by
  let d := denominator
  let p := (a:ℝ)/d
  let hi := sqrtHi n a a d
  let f := relativeCdfUpper n a d k
  let g := gaussianTicks ((k:ℤ)*d-(n:ℤ)*a) (sqrtLo n a a d) hi
  let den := denomLo a a d
  have hdR : (0:ℝ) < d := by norm_num [d,denominator]
  have hp : p ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr ha) hdR, (div_lt_one hdR).mpr (Nat.cast_lt.mpr had)⟩
  have exactP : (d:ℝ)*p = a := by dsimp [p]; field_simp
  have span := sqrtGrid_sound (n:=n) (a:=a) (b:=a) (d:=d) le_rfl had.le hp exactP.ge exactP.le
  have hs := span.2
  have hf := relativeCdfUpper_sound (d:=d) ha had hk
  change (unit:ℝ)*(∑ j ∈ Finset.range (k+1), bernoulliSumMass p n j) ≤ f at hf
  have hg := gaussianTicks_sound (k:=k) (by decide : 0 < d) hn hp exactP.le span
  change (g:ℝ)/unit ≤ gaussianCDF (bernoulliSumAtom p n k) at hg
  have hw := denomLo_sound had.le exactP.ge exactP.le
  change (den:ℝ) ≤ 2*(d:ℝ)^2*(p^2+(1-p)^2) at hw
  have hb : 2000000*d*hi*(f-g) ≤ 409685*unit^2*den := of_decide_eq_true accept
  have u : (0:ℝ) < unit := by norm_num [unit]
  have upper : binaryRightError p n k ≤ ((f-g:ℕ):ℝ)/unit := by
    apply (le_div_iff₀ u).2
    have sub : (f:ℝ)-g ≤ ((f-g:ℕ):ℝ) := by
      by_cases le : g ≤ f
      · rw [Nat.cast_sub le]
      · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
        exact sub_nonpos.mpr (Nat.cast_le.mpr (by omega))
    have lower := (div_le_iff₀ u).mp hg
    unfold binaryRightError
    linarith only [hf,lower,sub]
  let S := Real.sqrt ((n:ℝ)*(p*(1-p)))
  let W := p^2+(1-p)^2
  have hW : 0 < W := by dsimp [W]; positivity [hp.1]
  have cost : 2000000*(d:ℝ)*hi*((f-g:ℕ):ℝ) ≤ 409685*(unit:ℝ)^2*den := by exact_mod_cast hb
  change (d:ℝ)*(unit:ℝ)*S ≤ hi at hs
  have hs' := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (f-g) (α:=ℝ))
  have hr := (le_div_iff₀ u).mp upper
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ (d:ℝ)*(unit:ℝ)*S by positivity)
  have joined : (d:ℝ)*(unit:ℝ)^2*(S*binaryRightError p n k) ≤ hi*((f-g:ℕ):ℝ) := by
    nlinarith only [hs',hr']
  have price : S*binaryRightError p n k ≤ (409685/1000000)*W := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2000000*(d:ℝ)^2*(unit:ℝ)^2)
    calc
      _ = 2000000*(d:ℝ)*((d:ℝ)*(unit:ℝ)^2*(S*binaryRightError p n k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left joined (by positivity)
      _ = 2000000*(d:ℝ)*hi*((f-g:ℕ):ℝ) := by ring
      _ ≤ _ := cost
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 409685*(unit:ℝ)^2 by positivity)
      _ = _ := by dsimp only [W]; ring
  rw [binaryRightScore,rhoB_eq_sq_add_sq_div_sqrt,div_div_eq_mul_div,← Real.sqrt_mul (Nat.cast_nonneg n)]
  change S / W * binaryRightError p n k ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ hW]
  exact price

private theorem endpoint_sound {n k a : ℕ} (hn : 47 ≤ n) (hk : k ≤ n)
    (hal : 7600 ≤ a) (hah : a ≤ 9400) (pass : endpoint n a = true) {p : ℝ}
    {e : ℝ} (near : |(a:ℝ)-denominator*p| ≤ e) (allow : (n:ℝ)*e ≤ 400)
    (phase : (n:ℝ)*p-k ∈ Icc (-(63/100)) (63/100)) :
    binaryRightScore ((a:ℝ)/denominator) n k ≤ 409685/1000000 := by
  obtain ⟨left,right⟩ := abs_le.mp near
  norm_num [denominator] at left right
  have l := mul_le_mul_of_nonneg_left left (Nat.cast_nonneg n (α:=ℝ))
  have r := mul_le_mul_of_nonneg_left right (Nat.cast_nonneg n (α:=ℝ))
  have lower : 100*k*20000 ≤ 100*n*a+65*20000 := by
    exact_mod_cast (show 100*(k:ℝ)*20000 ≤ 100*n*a+65*20000 by linarith only [l,phase.1,allow])
  have upper : 100*n*a ≤ (100*k+65)*20000 := by
    exact_mod_cast (show 100*(n:ℝ)*a ≤ (100*k+65)*20000 by linarith only [r,phase.2,allow])
  rw [Nat.mul_assoc 100 n a] at lower upper
  have below : n*a/20000 < k+1 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
  have above : k ≤ n*a/20000+1 := by
    by_contra! h
    have hdiv := Nat.lt_mul_div_succ (n*a) (by decide : 0 < 20000)
    omega
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp pass
  have guard : candidate n k a = true := by
    rcases (show k = n*a/20000 ∨ k = n*a/20000+1 by omega) with eq | eq
    · simpa only [eq,denominator] using first
    · simpa only [eq,denominator] using second
  rw [← Nat.mul_assoc 100 n a] at lower upper
  simp only [candidate,denominator,not_lt_of_ge upper,not_lt_of_ge lower,or_self,
    decide_false,Bool.false_or] at guard
  exact pointPass_sound (by omega) hk (by omega) (by dsimp [denominator]; omega) guard

/-- A second-derivative price for a binomial count in a bounded displacement window. -/
theorem curvature_of_location {n k : ℕ} {T t Q K : ℝ} (ht : 0<t)
    (hQ : 0 ≤ Q) (ratio : (n:ℝ) ≤ Q*t) (hT : 0 ≤ T) (hThi : T ≤ 1/2)
    (nhi : (n:ℝ) ≤ K) (hk : k ≤ n)
    {l h L : ℝ} (hL : 0 ≤ L) (hl : 36/100 ≤ l) (hh : h ≤ 47/100) (lh : l ≤ h)
    (vmin : 20/100 ≤ l*(1-h)) (location : binaryCellAffineCap k (n-1:ℕ) l h ≤ L) :
    binaryCellCurvatureCap n k (k+1) 1 T l h t (44/100) ≤
      Q*(5*L*K+(2/5)*(14*Q)+(1/4)*(4*Q)^2)+22 := by
  let V := l*(1-h)
  let A := (k:ℝ)*(1-l)+((n:ℝ)-k)*h
  have hK := (Nat.cast_nonneg n (α:=ℝ)).trans nhi
  have kn : (k:ℝ) ≤ n := by exact_mod_cast hk
  have Vlo : 20/100 ≤ V := vmin
  have Vpos : 0 < V := by linarith only [Vlo]
  have V2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20/100) Vlo 2
  have tV := mul_le_mul_of_nonneg_left Vlo ht.le
  have tV2 := mul_le_mul_of_nonneg_left V2 ht.le
  have qV := mul_le_mul_of_nonneg_left tV hQ
  have qV2 := mul_le_mul_of_nonneg_left tV2 hQ
  have Ahi : A ≤ (64/100)*n := by
    have a := mul_le_mul_of_nonneg_left (show 1-l ≤ 64/100 by linarith only [hl]) (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
    have b := mul_le_mul_of_nonneg_left (show h ≤ 64/100 by linarith only [hh]) (sub_nonneg.mpr kn)
    dsimp [A];linarith only [a,b]
  have A0 : 0 ≤ A := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hh,lh]))
    (mul_nonneg (sub_nonneg.mpr kn) (by linarith only [hl,lh]))
  have sl : binaryCellAtomSlopeCap n k l h t (44/100) ≤ 4*Q := by
    change A/(2*t*(V*(44/100))) ≤ 4*Q
    apply (div_le_iff₀ (by positivity)).2
    linarith only [Ahi,ratio,qV]
  have sn : 0 ≤ binaryCellAtomSlopeCap n k l h t (44/100) := by
    change 0 ≤ A/(2*t*(V*(44/100))); positivity
  have c2 : binaryCellAtomCurvatureCap n k l h t (44/100) ≤ 14*Q := by
    have a : |(n:ℝ)-2*k| ≤ n := abs_le.mpr
      ⟨by linarith only [kn],by linarith only [Nat.cast_nonneg k (α:=ℝ)]⟩
    have b : binaryCellAffineCap 1 2 l h ≤ 28/100 := by
      unfold binaryCellAffineCap; apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith only [hl,lh,hh]
    have first : |(n:ℝ)-2*k|/(2*t*(V*(44/100))) ≤ 6*Q :=
      (div_le_iff₀ (by positivity)).2 (by linarith only [a,ratio,qV])
    have second : 3*A*binaryCellAffineCap 1 2 l h/(4*t*(V^2*(44/100))) ≤ 8*Q := by
      apply (div_le_iff₀ (by positivity)).2
      linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 3*A by positivity),qV2,Ahi,ratio]
    change _ + _ ≤ 14*Q
    linarith only [first,second]
  have F : (n:ℝ)*binaryCellMassCap n (k+1) l h*binaryCellAffineCap k (n-1:ℕ) l h/V ≤ 5*L*K := by
    apply (div_le_iff₀ Vpos).2
    have a := cell_mass_le_one (n:=n) (k:=k) lh (by linarith only [hl]) (by linarith only [hh])
    have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n (α:=ℝ))
    have c := mul_le_mul b location ((abs_nonneg _).trans (le_max_left _ _)) (by positivity)
    nlinarith only [c,mul_le_mul_of_nonneg_left Vlo (mul_nonneg hL hK),mul_le_mul_of_nonneg_left nhi hL]
  have rho : (3/(44/100:ℝ))/(4*V^2) ≤ 43 := by
    apply (div_le_iff₀ (by positivity)).2; linarith only [V2]
  unfold binaryCellCurvatureCap; simp only [Nat.add_sub_cancel,abs_one,abs_of_nonneg hT,one_mul]
  have sumCap := add_le_add F (add_le_add
    (mul_le_mul_of_nonneg_left c2 (by norm_num : (0:ℝ) ≤ 2/5))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sn sl 2) (by norm_num : (0:ℝ) ≤ 1/4)))
  have tr : (n:ℝ)/t ≤ Q := (div_le_iff₀ ht).2 ratio
  have mult := (mul_le_mul_of_nonneg_left sumCap (show 0 ≤ (n:ℝ)/t by positivity)).trans
    (mul_le_mul_of_nonneg_right tr (by positivity))
  linarith only [mult,mul_le_mul_of_nonneg_left rho hT,tr,hThi]

private theorem interpolation {n k : ℕ} (hn : 47 ≤ n) (ht : n ≤ 328) (hk : k ≤ n)
    {l h p : ℝ} (hl : 38/100 ≤ l) (hh : h ≤ 47/100) (hp : p ∈ Icc l h)
    {w : ℝ} (width : h-l=w) (steps : w=1/20000 ∨ (w=1/10000 ∧ n ≤ 195))
    (phase : (n:ℝ)*p-k ∈ Icc (-(63/100)) (63/100))
    (left : binaryRightScore l n k ≤ 409685/1000000)
    (right : binaryRightScore h n k ≤ 409685/1000000) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n ∧
      (225 ≤ n → binaryRightScore p n k < esseenConstant-(1/125:ℝ)/n) := by
  let T : ℝ := 409685/1000000
  have lh := hp.1.trans hp.2
  have H : (n:ℝ) ≤ 328 := by exact_mod_cast ht
  let t := Real.sqrt (n:ℝ)
  have tpos : 0 < t := Real.sqrt_pos.2 (Nat.cast_pos.mpr (by omega))
  have teq : t^2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have V := mul_le_mul hl (show (53/100:ℝ) ≤ 1-h by linarith only [hh])
    (by norm_num) (by linarith only [hl])
  have chord := binaryParameterExcess_le_cell_chord (n:=n) (m:=k+1) (by omega) hk
    (by omega) 1 T (by linarith only [hl]) (by linarith only [hh]) hp (t:=t) (r:=44/100)
    tpos teq.le (by norm_num) (by linarith only [V])
  have loc : binaryCellAffineCap k (n-1:ℕ) l h ≤ 12/10 := by
    have prev : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have a := mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg n (α:=ℝ))
    have b := mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg n (α:=ℝ))
    have span : (n:ℝ)*(h-l) ≤ 328/10000 := by
      rcases steps with fine | ⟨coarse,_⟩
      · rw [width,fine]; linarith only [H]
      · rw [width,coarse]; linarith only [H]
    unfold binaryCellAffineCap; rw [prev]
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith only [a,b,span,hl,hh,lh,phase.1,phase.2]
  have curv {Q K : ℝ} (qn : 0 ≤ Q) (khi : (n:ℝ) ≤ K) (tq : t ≤ Q) :=
    curvature_of_location (L:=12/10) (t:=t) (T:=T) tpos qn
      (show (n:ℝ) ≤ Q*t by nlinarith only [teq,mul_le_mul_of_nonneg_right tq tpos.le])
      (by norm_num [T]) (by norm_num [T]) khi hk (by norm_num) (by linarith only [hl]) hh lh (by linarith only [V]) loc
  have eqn (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      binaryParameterExcess n k (k+1) 1 T x = (binaryRightScore x n k-T)*rhoB x := by
    unfold binaryParameterExcess binaryRightScore binaryRightError
    field_simp [(rhoB_pos_of_mem_Ioo hx).ne']
  have hxl : l ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hl],by linarith only [lh,hh]⟩
  have hxh : h ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hl,lh],by linarith only [hh]⟩
  have hxp : p ∈ Ioo (0:ℝ) 1 := ⟨hxl.1.trans_le hp.1,hp.2.trans_lt hxh.2⟩
  rw [eqn l hxl,eqn h hxh,eqn p hxp,width] at chord
  have endpoints := max_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr left) (rhoB_pos_of_mem_Ioo hxl).le)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr right) (rhoB_pos_of_mem_Ioo hxh).le)
  have price {U : ℝ} (hU : 0 ≤ U)
      (cap : binaryCellCurvatureCap n k (k+1) 1 T l h t (44/100) ≤ U) :
      binaryRightScore p n k ≤ T+U*w^2/8 := by
    rcases steps with rfl | ⟨rfl,_⟩ <;>
      by_contra! fail <;>
      norm_num [T] at fail cap chord <;>
      have pos : 0 ≤ binaryRightScore p n k-T := by dsimp [T]; linarith only [fail,hU]
    all_goals
      have hb := mul_le_mul_of_nonneg_left (one_le_rhoB_of_mem_Ioo hxp) pos
      norm_num [T] at hb endpoints
      linarith only [fail,hb,chord,max_le endpoints.1 endpoints.2,cap]
  rcases steps with fine | ⟨coarse,small⟩
  · rw [fine] at price
    constructor
    · by_cases small : n ≤ 99
      · have hn' : (n:ℝ) ≤ 99 := by exact_mod_cast small
        have tq : t ≤ 10 := by dsimp [t]; exact (Real.sqrt_le_left (by norm_num)).2 (by linarith only [hn'])
        have cap := curv (Q:=10) (by norm_num) hn' tq
        have bound := price (U:=11000) (by norm_num) (by linarith only [cap])
        have debit := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/500) (by norm_num : (0:ℝ)<47)
          (by exact_mod_cast hn : (47:ℝ) ≤ n)
        dsimp [T] at bound
        linarith only [bound,debit,earlier_esseen_floor]
      · have tq : t ≤ 19 := by dsimp [t]; exact (Real.sqrt_le_left (by norm_num)).2 (by linarith only [H])
        have cap := curv (Q:=19) (by norm_num) H tq
        have bound := price (U:=68000) (by norm_num) (by linarith only [cap])
        have debit := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/500) (by norm_num : (0:ℝ)<100)
          (by exact_mod_cast (show 100 ≤ n by omega) : (100:ℝ) ≤ n)
        dsimp [T] at bound
        linarith only [bound,debit,earlier_esseen_floor]
    · intro mid
      have nlo : (225:ℝ) ≤ n := by exact_mod_cast mid
      have npos : (0:ℝ) < n := by linarith only [nlo]
      have cap := curv tpos.le (le_refl (n:ℝ)) (le_refl t)
      have bound := price (by positivity) cap
      -- Use a tangent bound for the square root and the chords of x² and 1/x
      -- on [225,328]. This retains the factor four in the reserve.
      have tangent : t ≤ ((n:ℝ)+225)/30 := by nlinarith only [sq_nonneg (t-15),teq]
      have product := mul_le_mul_of_nonneg_left tangent npos.le
      have chord₂ := mul_nonneg (sub_nonneg.mpr nlo) (sub_nonneg.mpr H)
      have recip : (1/125:ℝ)/n ≤ (553-(n:ℝ))/(125*225*328) := by
        apply (div_le_iff₀ npos).2
        nlinarith only [chord₂]
      have t3 := congrArg (fun x : ℝ => t*x) teq
      dsimp [T] at bound
      nlinarith only [bound,teq,t3,product,chord₂,recip,H,nlo,earlier_esseen_floor]

  · rw [coarse] at price
    refine ⟨?_,by omega⟩
    have lo : (47:ℝ) ≤ n := by exact_mod_cast hn
    have hi : (n:ℝ) ≤ 195 := by exact_mod_cast small
    have npos : (0:ℝ) < n := by linarith only [lo]
    have cap := curv tpos.le (le_refl (n:ℝ)) (le_refl t)
    have bound := price (by positivity) cap
    -- The chords of x^(3/2) and 1/x control the larger mesh width.
    have tl : (137/20:ℝ) ≤ t := by
      dsimp [t]; apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).2
      linarith only [lo]
    have th : t ≤ 14 := by dsimp [t]; exact (Real.sqrt_le_left (by norm_num)).2 (by linarith only [hi])
    have cubic := mul_nonneg (mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr th))
      (show 0 ≤ t+((137/20:ℝ)*14)/(137/20+14) by positivity)
    have quad := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
    have recip : (1/500:ℝ)/n ≤ (242-(n:ℝ))/(500*47*195) := by
      apply (div_le_iff₀ npos).2
      nlinarith only [quad]
    have t3 := congrArg (fun x : ℝ => t*x) teq
    dsimp [T] at bound
    nlinarith only [bound,teq,t3,cubic,recip,lo,hi,earlier_esseen_floor]

/-- Soundness of the finite test at one sample size. The sign of the
count displacement is unrestricted in the stated closed interval. -/
private theorem reserves_of_strip {n k : ℕ} (hn : 47 ≤ n) (ht : n ≤ 328) (hk : k ≤ n)
    (pass : strip n = true) {p : ℝ} (hp : p ∈ Icc (38/100:ℝ) (47/100))
    (phase : (n:ℝ)*p-k ∈ Icc (-(63/100)) (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n ∧
      (225 ≤ n → binaryRightScore p n k < esseenConstant-(1/125:ℝ)/n) := by
  have cover : 2*p ∈ Icc ((7600:ℝ)/10000) (((7600+1800:ℕ):ℝ)/10000) := by
    constructor <;> push_cast <;> linarith only [hp.1,hp.2]
  obtain ⟨j,jlo,jhi,lo,hi⟩ := exterior_grid_cover (a:=7600) (by decide : 0 < 1800) cover
  norm_num at jlo jhi
  have alo : (j:ℝ) ≤ denominator*p := by change (j:ℝ) ≤ 20000*p; linarith only [lo]
  have ahi : (denominator:ℝ)*p ≤ j+1 := by change 20000*p ≤ (j:ℝ)+1; linarith only [hi]
  have cell : p ∈ Icc ((j:ℝ)/denominator) (((j+1:ℕ):ℝ)/denominator) := by
    norm_num [denominator]; constructor <;> linarith only [lo,hi]
  have hit (i : ℕ) (low : 7600 ≤ i) (high : i ≤ 9400) : endpoint n i = true := by
    have ac := List.all_eq_true.mp pass (i-7600) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le low] at ac
  have allow : (n:ℝ)*1 ≤ 400 := by
    have N : (n:ℝ) ≤ 328 := by exact_mod_cast ht
    linarith only [N]
  have left := endpoint_sound hn hk jlo (by omega) (hit j jlo (by omega))
    (abs_le.mpr ⟨by linarith only [ahi],by linarith only [alo]⟩) allow phase
  have right := endpoint_sound (a:=j+1) hn hk (by omega) (by omega) (hit (j+1) (by omega) (by omega))
    (abs_le.mpr ⟨by push_cast; linarith only [hi],by push_cast; linarith only [lo]⟩) allow phase
  have low : (7600:ℝ) ≤ j := by exact_mod_cast jlo
  have top : ((j+1:ℕ):ℝ) ≤ 9400 := by exact_mod_cast (show j+1 ≤ 9400 by omega)
  exact interpolation hn ht hk (by norm_num [denominator]; linarith only [low])
    (by change ((j+1:ℕ):ℝ)/20000 ≤ 47/100; linarith only [top]) cell
    (by push_cast; norm_num [denominator]; ring) (Or.inl rfl) phase left right

/-- At the smaller sample sizes the even endpoints alone pay the reserve. -/
theorem reserve_of_coarse_strip {n k : ℕ} (hn : 47 ≤ n) (ht : n ≤ 195) (hk : k ≤ n)
    (pass : coarseStrip n = true) {p : ℝ} (hp : p ∈ Icc (38/100:ℝ) (47/100))
    (phase : (n:ℝ)*p-k ∈ Icc (-(63/100)) (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  have domain : p ∈ Icc ((3800:ℝ)/10000) (((3800+900:ℕ):ℝ)/10000) := by
    constructor <;> norm_num <;> linarith only [hp.1,hp.2]
  obtain ⟨j,jlo,jhi,lo,hi⟩ := exterior_grid_cover (a:=3800) (by decide : 0<900) domain
  norm_num at jlo jhi
  have hit (u : ℕ) (l : 3800 ≤ u) (h : u ≤ 4700) : endpoint n (2*u) = true := by
    have ok := List.all_eq_true.mp pass (u-3800) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le l] at ok
  have allow : (n:ℝ)*2 ≤ 400 := by
    have N : (n:ℝ) ≤ 195 := by exact_mod_cast ht
    linarith only [N]
  have left := endpoint_sound (a:=2*j) hn hk (by omega) (by omega) (hit j jlo (by omega))
    (p:=p) (e:=2) (by norm_num [denominator]; exact abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩) allow phase
  have right := endpoint_sound (a:=2*(j+1)) hn hk (by omega) (by omega) (hit (j+1) (by omega) (by omega))
    (p:=p) (e:=2) (by norm_num [denominator]; exact abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩) allow phase
  have low : (3800:ℝ) ≤ j := by exact_mod_cast jlo
  have top : (j:ℝ) < 4700 := by exact_mod_cast jhi
  have eq (i : ℕ) : ((2*i:ℕ):ℝ)/denominator = (i:ℝ)/10000 := by push_cast; ring
  rw [eq] at left right
  exact (interpolation hn (by omega) hk (by linarith only [low])
    (by push_cast; linarith only [top,(show (j:ℝ)+1 ≤ 4700 by exact_mod_cast (show j+1≤4700 by omega))])
    ⟨by linarith only [lo],by push_cast; linarith only [hi]⟩
    (by push_cast; ring) (Or.inr ⟨rfl,ht⟩) phase left right).1

/-- A passing signed strip pays the original manuscript reserve. -/
theorem reserve_of_strip {n k : ℕ} (hn : 47 ≤ n) (ht : n ≤ 328) (hk : k ≤ n)
    (pass : strip n = true) {p : ℝ} (hp : p ∈ Icc (38/100:ℝ) (47/100))
    (phase : (n:ℝ)*p-k ∈ Icc (-(63/100)) (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n :=
  (reserves_of_strip hn ht hk pass hp phase).1

/-- At 225–328 the identical endpoint checks pay four times that reserve. -/
theorem fourfold_reserve_of_strip {n k : ℕ} (hn : 225 ≤ n) (ht : n ≤ 328) (hk : k ≤ n)
    (pass : strip n = true) {p : ℝ} (hp : p ∈ Icc (38/100:ℝ) (47/100))
    (phase : (n:ℝ)*p-k ∈ Icc (-(63/100)) (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/125:ℝ)/n :=
  (reserves_of_strip (by omega) ht hk pass hp phase).2 hn

-- Outside the checked range this actual near-mean count exceeds the endpoint price.
example : endpoint 700 8351 = false := by decide +kernel

end BerryEsseen.BinaryGrid.SignedMesh
