module

public import BerryEsseen.Certificates.StationaryExteriorRows
public import BerryEsseen.Analysis.BinaryParameterCells
public import BerryEsseen.Probability.BinaryEndpointScore

/-! # Interpolating exact binomial endpoint scores

On a probability interval of width 1/10000, the squared width makes a
coarse curvature bound sufficient. We bound the curvature of the
unnormalized excess so that interpolation applies directly to a difference
of a binomial CDF, a Gaussian CDF, and the third-moment price. -/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen.BinaryGrid

private theorem cell_mass_le_one {n k : ℕ} {l h : ℝ} (lh : l ≤ h)
    (hl : 0 ≤ l) (hh : h ≤ 1) : binaryCellMassCap n (k+1) l h ≤ 1 := by
  unfold binaryCellMassCap
  by_cases zero : k+1=0 ∨ n<k+1
  · rw [ite_eq_left zero]; norm_num
  rw [ite_eq_right zero]
  simp only [Nat.add_sub_cancel]
  let q := min h (max l ((k:ℝ)/((n-1:ℕ):ℝ)))
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨le_min (hl.trans lh) (hl.trans (le_max_left _ _)),(min_le_left _ _).trans hh⟩
  have sk := Finset.single_le_sum (f:=fun j => bernoulliSumMass q (n-1) j)
    (fun i _ => bernoulliSumMass_nonneg_of_mem_Icc hq (n-1) i)
    (Finset.mem_range.mpr (show k < n-1+1 by omega))
  exact sk.trans_eq (sum_bernoulliSumMass q (n-1))

private theorem variable_root_curvature {n k : ℕ} {T t : ℝ} (ht : 0<t)
    (ratio : (n:ℝ) ≤ 749/20*t) (hT : 0 ≤ T) (hThi : T ≤ 1/2)
    (nhi : n ≤ 749) (hk : k ≤ n)
    {l h : ℝ} (hl : 38/100 ≤ l) (hh : h ≤ 445/1000) (lh : l ≤ h)
    (location : binaryCellAffineCap k (n-1:ℕ) l h ≤ 1) :
    binaryCellCurvatureCap n k (k+1) 1 T l h t (45/100) ≤ 300000 := by
  let V := l*(1-h)
  let A := (k:ℝ)*(1-l)+((n:ℝ)-k)*h
  have H : (n:ℝ) ≤ 749 := by exact_mod_cast nhi
  have kn : (k:ℝ) ≤ n := by exact_mod_cast hk
  have Vlo : 21/100 ≤ V := by
    have := mul_le_mul hl (show (555/1000:ℝ) ≤ 1-h by linarith only [hh]) (by norm_num) (by linarith only [hl])
    dsimp [V];linarith only [this]
  have Vpos : 0 < V := by linarith only [Vlo]
  have V2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21/100) Vlo 2
  have tV := mul_le_mul_of_nonneg_left Vlo ht.le
  have tV2 := mul_le_mul_of_nonneg_left V2 ht.le
  have Ahi : A ≤ (62/100)*n := by
    have a := mul_le_mul_of_nonneg_left (show 1-l ≤ 62/100 by linarith only [hl]) (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
    have b := mul_le_mul_of_nonneg_left (show h ≤ 62/100 by linarith only [hh]) (sub_nonneg.mpr kn)
    dsimp [A];linarith only [a,b]
  have A0 : 0 ≤ A := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hh,lh]))
    (mul_nonneg (sub_nonneg.mpr kn) (by linarith only [hl,lh]))
  have sl : binaryCellAtomSlopeCap n k l h t (45/100) ≤ 124 := by
    change A/(2*t*(V*(45/100))) ≤ 124
    apply (div_le_iff₀ (by positivity)).2
    linarith only [Ahi,ratio,tV]
  have sn : 0 ≤ binaryCellAtomSlopeCap n k l h t (45/100) := by
    change 0 ≤ A/(2*t*(V*(45/100))); positivity
  have c2 : binaryCellAtomCurvatureCap n k l h t (45/100) ≤ 1100 := by
    have a : |(n:ℝ)-2*k| ≤ n := abs_le.mpr
      ⟨by linarith only [kn],by linarith only [Nat.cast_nonneg k (α:=ℝ)]⟩
    have b : binaryCellAffineCap 1 2 l h ≤ 1 := by
      unfold binaryCellAffineCap; apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith only [hl,lh,hh]
    have first : |(n:ℝ)-2*k|/(2*t*(V*(45/100))) ≤ 200 :=
      (div_le_iff₀ (by positivity)).2 (by linarith only [a,ratio,tV])
    have second : 3*A*binaryCellAffineCap 1 2 l h/(4*t*(V^2*(45/100))) ≤ 900 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 3*A by positivity),tV2,Ahi,ratio]
    change _ + _ ≤ (1100:ℝ)
    linarith only [first,second]
  have F : (n:ℝ)*binaryCellMassCap n (k+1) l h*binaryCellAffineCap k (n-1:ℕ) l h/V ≤ 3600 := by
    apply (div_le_iff₀ Vpos).2
    have a := cell_mass_le_one (n:=n) (k:=k) lh (by linarith only [hl]) (by linarith only [hh])
    have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n (α:=ℝ))
    have c := mul_le_mul b location ((abs_nonneg _).trans (le_max_left _ _)) (by positivity)
    linarith only [c,Vlo,H]
  have rho : (3/(45/100:ℝ))/(4*V^2) ≤ 40 := by
    apply (div_le_iff₀ (by positivity)).2; linarith only [V2]
  unfold binaryCellCurvatureCap; simp only [Nat.add_sub_cancel,abs_one,abs_of_nonneg hT,one_mul]
  have sumCap := add_le_add F (add_le_add
    (mul_le_mul_of_nonneg_left c2 (by norm_num : (0:ℝ) ≤ 2/5))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sn sl 2) (by norm_num : (0:ℝ) ≤ 1/4)))
  have tr : (n:ℝ)/t ≤ 749/20 := (div_le_iff₀ ht).2 ratio
  have mult := mul_le_mul_of_nonneg_left sumCap (show 0 ≤ (n:ℝ)/t by positivity)
  linarith only [mult,mul_le_mul_of_nonneg_left rho hT,tr,hThi]

private theorem exterior_curvature {n k : ℕ} {T : ℝ} (hT : 0 ≤ T) (hThi : T ≤ 1/2)
    (nhi : n ≤ 749) (hk : k ≤ n)
    {l h : ℝ} (hl : 38/100 ≤ l) (hh : h ≤ 445/1000) (lh : l ≤ h)
    (location : binaryCellAffineCap k (n-1:ℕ) l h ≤ 1) :
    binaryCellCurvatureCap n k (k+1) 1 T l h 20 (45/100) ≤ 300000 := by
  apply variable_root_curvature (by norm_num) _ hT hThi nhi hk hl hh lh location
  have h : (n:ℝ) ≤ 749 := by exact_mod_cast nhi
  linarith only [h]

/-- The endpoint reserve of 0.0004 covers the interpolation cost even
at the largest sample size used here. This includes both ends of the
probability cell and all phases between zero and 0.63. -/
theorem exterior_score_of_endpoints {n k : ℕ} (nlo : 421 ≤ n) (nhi : n ≤ 749) (hk : k ≤ n)
    {l h p : ℝ} (hl : 38/100 ≤ l) (hh : h ≤ 445/1000) (hp : p ∈ Icc l h)
    (width : h-l=1/10000) (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100))
    (left : binaryRightScore l n k ≤ 4093/10000)
    (right : binaryRightScore h n k ≤ 4093/10000) :
    binaryRightScore p n k ≤ 4097/10000 := by
  have lh := hp.1.trans hp.2
  have H : (n:ℝ) ≤ 749 := by exact_mod_cast nhi
  have nonneg : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have low : (38/100:ℝ)*(555/1000) ≤ l*(1-h) := mul_le_mul hl
    (by linarith only [hh]) (by norm_num) (by linarith only [hl])
  have nr : (421:ℝ) ≤ n := by exact_mod_cast nlo
  have cap := binaryParameterExcess_le_cell_chord (n:=n) (m:=k+1) (by omega) hk (by omega)
    1 (4097/10000) (by linarith only [hl]) (by linarith only [hh]) hp (t:=20) (r:=45/100)
    (by norm_num) (by linarith only [nr])
    (by norm_num) (by linarith only [low])
  have location : binaryCellAffineCap k (n-1:ℕ) l h ≤ 1 := by
    have prev : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have a := mul_le_mul_of_nonneg_left hp.1 nonneg
    have b := mul_le_mul_of_nonneg_left hp.2 nonneg
    have span : (n:ℝ)*(h-l) ≤ 749/10000 := by rw [width]; linarith only [H]
    unfold binaryCellAffineCap;rw [prev]
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith only [a,b,span,hl,hh,lh,phase.1,phase.2]
  have price := exterior_curvature (T:=4097/10000) (by norm_num) (by norm_num) nhi hk hl hh lh location
  have score_eq (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      binaryParameterExcess n k (k+1) 1 (4097/10000) x =
        (binaryRightScore x n k-4097/10000)*rhoB x := by
    unfold binaryParameterExcess binaryRightScore binaryRightError
    field_simp [(rhoB_pos_of_mem_Ioo hx).ne']
  have edge (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hb : binaryRightScore x n k ≤ 4093/10000) :
      binaryParameterExcess n k (k+1) 1 (4097/10000) x ≤ -(4/10000) := by
    rw [score_eq x hx]
    have u := mul_le_mul_of_nonneg_right hb (rhoB_pos_of_mem_Ioo hx).le
    linarith only [one_le_rhoB_of_mem_Ioo hx,u]
  have endpoints := max_le (edge l ⟨by linarith only [hl],by linarith only [hh,lh]⟩ left)
    (edge h ⟨by linarith only [hl,lh],by linarith only [hh]⟩ right)
  have ip : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hl,hp.1],by linarith only [hh,hp.2]⟩
  rw [width,score_eq p ip] at cap
  by_contra! fail
  have pos := mul_pos (sub_pos.mpr fail) (rhoB_pos_of_mem_Ioo ip)
  linarith only [cap,endpoints,price,pos]

/-- The phase bound and the grid width select at most one binomial count. -/
theorem exterior_count {n k a : ℕ} (ht : n ≤ 749) {p : ℝ}
    (lo : (a:ℝ) ≤ 10000*p) (hi : 10000*p ≤ (a:ℝ)+1)
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) : n*(a+1)/10000 = k := by
  have nr : (n:ℝ) ≤ 749 := by exact_mod_cast ht
  have left := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg n (α:=ℝ))
  have right := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n (α:=ℝ))
  have lower : k*10000 ≤ n*(a+1) := by
    exact_mod_cast (by linarith only [phase.1,right] :
      (k:ℝ)*10000 ≤ (n:ℝ)*((a:ℝ)+1))
  have upper : n*(a+1) < (k+1)*10000 := by
    exact_mod_cast (by linarith only [phase.2,left,nr] :
      (n:ℝ)*((a:ℝ)+1) < ((k:ℝ)+1)*10000)
  exact Nat.div_eq_of_lt_le lower upper

theorem exteriorCell_sound {n k a : ℕ} (hn : 421 ≤ n) (ht : n ≤ 749)
    (alo : 3800 ≤ a) (ahi : a+1 ≤ 4450) {p : ℝ}
    (lo : (a:ℝ) ≤ 10000*p) (hi : 10000*p ≤ (a:ℝ)+1)
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) (accept : exteriorCell n a = true) :
    binaryRightScore p n k ≤ 4097/10000 := by
  have left := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg n (α:=ℝ))
  have count := exterior_count ht lo hi phase
  have valid : 100*n*a ≤ (100*k+63)*10000 := by
    exact_mod_cast (by linarith only [left,phase.2] :
      (100:ℝ)*n*a ≤ (100*(k:ℝ)+63)*10000)
  have hk : k ≤ n := by
    have p1 : p ≤ 1 := by linarith only [hi,show (a:ℝ)+1 ≤ 4450 by exact_mod_cast ahi]
    exact_mod_cast (show (k:ℝ) ≤ n by
      linarith only [phase.1,mul_le_mul_of_nonneg_left p1 (Nat.cast_nonneg n (α:=ℝ))])
  simp only [exteriorCell,count,gt_iff_lt,decide_eq_false (not_lt_of_ge valid),Bool.false_or,
    Bool.and_eq_true] at accept
  apply exterior_score_of_endpoints hn ht hk (l:=(a:ℝ)/10000) (h:=((a:ℝ)+1)/10000)
    (by linarith only [show (3800:ℝ) ≤ a by exact_mod_cast alo])
    (by linarith only [show (a:ℝ)+1 ≤ 4450 by exact_mod_cast ahi])
    ⟨by linarith only [lo],by linarith only [hi]⟩ (by ring) phase
    (exteriorPoint_sound (by omega) hk (by omega) (by omega) accept.1)
  simpa only [Nat.cast_add,Nat.cast_one] using exteriorPoint_sound (by omega) hk
    (show 0<a+1 by omega) (show a+1<10000 by omega) accept.2

/-- On a closed grid strip the rightmost endpoint belongs to the last cell. -/
theorem exterior_grid_cover {a len : ℕ} {p : ℝ} (hpos : 0 < len)
    (hp : p ∈ Icc ((a:ℝ)/10000) (((a+len:ℕ):ℝ)/10000)) :
    ∃ j : ℕ, a ≤ j ∧ j < a+len ∧ (j:ℝ) ≤ 10000*p ∧ 10000*p ≤ (j:ℝ)+1 := by
  let t := ⌊10000*p⌋₊
  let j := min t (a+len-1)
  have pp : 0≤10000*p := by linarith only [hp.1,Nat.cast_nonneg a (α:=ℝ)]
  have low : a≤t := (Nat.le_floor_iff pp).mpr (by linarith only [hp.1])
  have lo : a ≤ j := le_min low (by omega)
  have upper : j<a+len := (min_le_right _ _).trans_lt (by omega)
  have jl : (j:ℝ) ≤ 10000*p := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le pp)
  have ju : 10000*p ≤ (j:ℝ)+1 := by
    by_cases endpt : t ≤ a+len-1
    · rw [show j=t from min_eq_left endpt]
      exact (Nat.lt_floor_add_one _).le
    · rw [show j=a+len-1 from min_eq_right (by omega),Nat.cast_sub (by omega : 1≤a+len),Nat.cast_one]
      linarith only [hp.2]
  exact ⟨j,lo,upper,jl,ju⟩

/-- A verified finite strip bounds every real binomial parameter in it,
including both outer endpoints. -/
theorem exteriorStrip_sound {n k a len : ℕ} (hn : 421 ≤ n) (ht : n ≤ 749)
    (ha : 3800 ≤ a) (hhi : a+len ≤ 4450) (hpos : 0<len)
    (checked : exteriorStrip n a len = true) {p : ℝ}
    (hp : p ∈ Icc ((a:ℝ)/10000) (((a+len:ℕ):ℝ)/10000))
    (phase : (n:ℝ)*p-k ∈ Icc 0 (63/100)) : binaryRightScore p n k ≤ 4097/10000 := by
  obtain ⟨j,lo,upper,jl,ju⟩ := exterior_grid_cover hpos hp
  have h := List.all_eq_true.mp checked (j-a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at h
  exact exteriorCell_sound hn ht (by omega) (by omega) jl ju phase h

end BerryEsseen.BinaryGrid
