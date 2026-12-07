module

public import BerryEsseen.Analysis.StationaryExteriorScore
public import BerryEsseen.Certificates.FiniteFloorPoints
import all BerryEsseen.Analysis.StationaryExteriorScore
import all BerryEsseen.Certificates.EarlierBinary.DirectedGap

/-! # A finite binomial floor comparison below 421

At each endpoint of a probability mesh we enclose the binomial and normal
CDFs. The excess over the endpoint price has controlled curvature between
successive mesh points. The probability parameter and count need only satisfy
the original floor displacement bound. -/

@[expose] public section
noncomputable section
namespace BerryEsseen.BinaryGrid
open Set FiniteFloor

private theorem pointPass_sound {n k a : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (ha : 0 < a) (had : a < gridDen) (accept : pointPass n k a = true) :
    binaryRightScore ((a:ℝ)/gridDen) n k ≤ 40971/100000 := by
  let d := gridDen
  let p := (a:ℝ)/d
  let hi := sqrtHi n a a d
  let f := relativeCdfUpper n a d k
  let g := gaussianTicks ((k:ℤ)*d-(n:ℤ)*a) (sqrtLo n a a d) hi
  let den := denomLo a a d
  have hdR : (0:ℝ) < d := by norm_num [d,gridDen]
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
  have hb : 200000*d*hi*(f-g) ≤ 40971*unit^2*den := of_decide_eq_true accept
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
  have cost : 200000*(d:ℝ)*hi*((f-g:ℕ):ℝ) ≤ 40971*(unit:ℝ)^2*den := by exact_mod_cast hb
  change (d:ℝ)*(unit:ℝ)*S ≤ hi at hs
  have hs' := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (f-g) (α:=ℝ))
  have hr := (le_div_iff₀ u).mp upper
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ (d:ℝ)*(unit:ℝ)*S by positivity)
  have joined : (d:ℝ)*(unit:ℝ)^2*(S*binaryRightError p n k) ≤ hi*((f-g:ℕ):ℝ) := by
    nlinarith only [hs',hr']
  have price : S*binaryRightError p n k ≤ (40971/100000)*W := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 200000*(d:ℝ)^2*(unit:ℝ)^2)
    calc
      _ = 200000*(d:ℝ)*((d:ℝ)*(unit:ℝ)^2*(S*binaryRightError p n k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left joined (by positivity)
      _ = 200000*(d:ℝ)*hi*((f-g:ℕ):ℝ) := by ring
      _ ≤ _ := cost
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 40971*(unit:ℝ)^2 by positivity)
      _ = _ := by dsimp only [W]; ring
  rw [binaryRightScore,rhoB_eq_sq_add_sq_div_sqrt,div_div_eq_mul_div,← Real.sqrt_mul (Nat.cast_nonneg n)]
  change S / W * binaryRightError p n k ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ hW]
  exact price

private theorem endpoint_of_strip {n k a : ℕ} (hn : 289 ≤ n) (ht : n ≤ 420)
    (hk : k ≤ n) (hal : 19000 ≤ a) (hah : a ≤ 22250)
    (test : gridPoint n a = true) {p : ℝ}
    (near : |(a:ℝ)-gridDen*p| ≤ 1)
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) :
    binaryRightScore ((a:ℝ)/gridDen) n k ≤ 40971/100000 := by
  obtain ⟨left,right⟩ := abs_le.mp near
  have small : (n:ℝ) ≤ 420 := by exact_mod_cast ht
  have phaseLo := mul_le_mul_of_nonneg_left phase.1 (by norm_num : (0:ℝ) ≤ 50000)
  have phaseHi := mul_le_mul_of_nonneg_left phase.2 (by norm_num : (0:ℝ) ≤ 50000)
  norm_num [gridDen] at left right
  have l := mul_le_mul_of_nonneg_left left (Nat.cast_nonneg n (α:=ℝ))
  have r := mul_le_mul_of_nonneg_left right (Nat.cast_nonneg n (α:=ℝ))
  have kl : k*(100*gridDen) ≤ 100*n*a+gridDen := by
    change k*(100*50000) ≤ 100*n*a+50000
    exact_mod_cast (show (k:ℝ)*(100*50000) ≤ 100*n*a+50000 by
      linarith only [l,phaseLo,small])
  have ku : 100*n*a ≤ (100*k+64)*gridDen := by
    change 100*n*a ≤ (100*k+64)*50000
    exact_mod_cast (show 100*(n:ℝ)*a ≤ (100*k+64)*50000 by
      linarith only [r,phaseHi,small])
  have eq : (100*n*a+gridDen)/(100*gridDen) = k :=
    Nat.div_eq_of_lt_le kl (by dsimp [gridDen] at ku ⊢; omega)
  simp only [gridPoint,eq,not_lt_of_ge ku,decide_false,Bool.false_or] at test
  exact pointPass_sound (by omega) hk (by omega) (by dsimp [gridDen]; omega) test

/-- The mesh width makes the chord error at most 0.000015. -/
private theorem interpolation {n k : ℕ} (hn : 289 ≤ n) (ht : n ≤ 420) (hk : k ≤ n)
    {l h p : ℝ} (hl : 38/100 ≤ l) (hh : h ≤ 445/1000) (hp : p ∈ Icc l h)
    (width : h-l=1/50000) (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100))
    (left : binaryRightScore l n k ≤ 40971/100000)
    (right : binaryRightScore h n k ≤ 40971/100000) :
    binaryRightScore p n k ≤ 409725/1000000 := by
  let T : ℝ := 40971/100000
  have lh := hp.1.trans hp.2
  have H : (n:ℝ) ≤ 420 := by exact_mod_cast ht
  have N : (289:ℝ) ≤ n := by exact_mod_cast hn
  have V := mul_le_mul hl (show (555/1000:ℝ) ≤ 1-h by linarith only [hh])
    (by norm_num) (by linarith only [hl])
  have chord := binaryParameterExcess_le_cell_chord (n:=n) (m:=k+1) (by omega) hk
    (by omega) 1 T (by linarith only [hl]) (by linarith only [hh]) hp (t:=17) (r:=45/100)
    (by norm_num) (by linarith only [N]) (by norm_num) (by linarith only [V])
  have loc : binaryCellAffineCap k (n-1:ℕ) l h ≤ 1 := by
    have prev : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have a := mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg n (α:=ℝ))
    have b := mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg n (α:=ℝ))
    have span : (n:ℝ)*(h-l) ≤ 420/50000 := by rw [width]; linarith only [H]
    unfold binaryCellAffineCap; rw [prev]
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith only [a,b,span,hl,hh,lh,phase.1,phase.2]
  have curv := variable_root_curvature (t:=17) (T:=T) (by norm_num) (by linarith only [H]) (by norm_num [T]) (by norm_num [T]) (by omega : n≤749)
    hk hl hh lh loc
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
  by_contra! fail
  have pos : 0 ≤ binaryRightScore p n k-T := by dsimp [T]; linarith only [fail]
  have hb := mul_le_mul_of_nonneg_left (one_le_rhoB_of_mem_Ioo hxp) pos
  dsimp [T] at chord curv hb
  linarith only [fail,hb,chord,endpoints,curv]

/-- Directed endpoint tests on a closed probability mesh imply the full
manuscript reserve throughout the displacement interval of the floor count. -/
theorem finite_floor_reserve_of_grid_from_289 {n k a len : ℕ} (hn : 289 ≤ n) (ht : n ≤ 420)
    (low : 19000 ≤ a) (top : a+len ≤ 22250) (lenpos : 0 < len)
    (pass : ((List.range (len+1)).all fun j => gridPoint n (a+j)) = true)
    {p : ℝ} (hp : p ∈ Icc ((a:ℝ)/gridDen) (((a+len:ℕ):ℝ)/gridDen))
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  have grid : 5*p ∈ Icc ((a:ℝ)/10000) (((a+len:ℕ):ℝ)/10000) := by
    rcases hp with ⟨lo,hi⟩
    dsimp [gridDen] at lo hi
    constructor <;> linarith only [lo,hi]
  obtain ⟨j,jlo,jhi,lo,hi⟩ := exterior_grid_cover lenpos grid
  have alo : (j:ℝ) ≤ gridDen*p := by change (j:ℝ) ≤ 50000*p; linarith only [lo]
  have ahi : (gridDen:ℝ)*p ≤ j+1 := by change 50000*p ≤ (j:ℝ)+1; linarith only [hi]
  have cell : p ∈ Icc ((j:ℝ)/gridDen) (((j+1:ℕ):ℝ)/gridDen) := by
    norm_num [gridDen]; constructor <;> linarith only [lo,hi]
  have hj : ((j+1:ℕ):ℝ) ≤ 22250 := by exact_mod_cast (show j+1 ≤ 22250 by omega)
  have hk : k ≤ n := by
    have p1 : p ≤ 1 := by
      have p_hi := cell.2
      change p ≤ ((j+1:ℕ):ℝ)/50000 at p_hi
      linarith only [p_hi,hj]
    exact_mod_cast (show (k:ℝ) ≤ n by
      linarith only [phase.1,mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg n (α:=ℝ))])
  have hit (u : ℕ) (hlu : a ≤ u) (hu : u ≤ a+len) : gridPoint n u = true := by
    have ac := List.all_eq_true.mp pass (u-a) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le hlu] at ac
  have left := endpoint_of_strip hn ht hk (by omega : 19000 ≤ j) (by omega) (hit j jlo (by omega))
    (abs_le.mpr ⟨by linarith only [ahi],by linarith only [alo]⟩) phase
  have right := endpoint_of_strip (a:=j+1) hn ht hk (by omega) (by omega) (hit (j+1) (by omega) (by omega))
    (abs_le.mpr ⟨by push_cast; linarith only [hi],by push_cast; linarith only [lo]⟩) phase
  have hl : (19000:ℝ) ≤ j := by exact_mod_cast low.trans jlo
  have bound := interpolation hn ht hk (by norm_num [gridDen]; linarith only [hl])
    (by change ((j+1:ℕ):ℝ)/50000 ≤ 445/1000; linarith only [hj]) cell
    (by push_cast; norm_num [gridDen]; ring) phase left right
  have debit := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/500) (by norm_num : (0:ℝ)<289)
    (by exact_mod_cast hn : (289:ℝ) ≤ n)
  linarith only [bound,debit,earlier_esseen_floor]

/-- The previously used lower endpoint of the same interpolation estimate. -/
theorem finite_floor_reserve_of_grid {n k a len : ℕ} (hn : 361 ≤ n) (ht : n ≤ 420)
    (low : 19000 ≤ a) (top : a+len ≤ 22250) (lenpos : 0 < len)
    (pass : ((List.range (len+1)).all fun j => gridPoint n (a+j)) = true)
    {p : ℝ} (hp : p ∈ Icc ((a:ℝ)/gridDen) (((a+len:ℕ):ℝ)/gridDen))
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n :=
  finite_floor_reserve_of_grid_from_289 (by omega) ht low top lenpos pass hp phase

/-- On every retained probability row the positive floor score pays the full
manuscript reserve, throughout the original displacement interval [0, 0.63]. -/
theorem finite_floor_reserve_400_through_420 {n k : ℕ} (hn : 400 ≤ n) (ht : n ≤ 420)
    {p : ℝ} (hp : p ∈ Icc (384/1000:ℝ) (442/1000))
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) :
    binaryRightScore p n k < esseenConstant-(1/500:ℝ)/n := by
  apply finite_floor_reserve_of_grid (a:=19200) (len:=2900) (by omega) ht
    (by decide) (by decide) (by decide) (by simpa only [floorStrip, Nat.reduceAdd] using strips_verified hn ht) _ phase
  norm_num [gridDen]; constructor <;> linarith only [hp.1,hp.2]

-- Extending this mesh price to 800 would require a new check.
-- At p = 20889/50000 the directed endpoint estimate rejects it.
set_option maxRecDepth 10000 in
example : gridPoint 800 20889 = false := by decide +kernel

end BerryEsseen.BinaryGrid
