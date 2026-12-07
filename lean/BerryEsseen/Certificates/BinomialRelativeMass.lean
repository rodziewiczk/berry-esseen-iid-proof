module

public import BerryEsseen.Certificates.BinaryMassGrid

/-! # Directed rounding of a binomial prefix at a rational probability

Use the mass at the cut count as the unit. Round up while moving left and
down while moving right by the adjacent-mass ratio. The unknown normalization
cancels between the two sums. The integers manipulated by the checker near
the mode therefore stay small even for hundreds of summands. -/

@[expose] public section
open Set
namespace BerryEsseen.BinaryGrid

def relativeLeft (n a d : ℕ) : ℕ → ℕ → ℕ
  | 0, w => w
  | j+1, w =>
    let prev := w*(j+1)*(d-a)/((n-j)*a)+1
    w+relativeLeft n a d j prev

def relativeRight (n a d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, j, w =>
    let next := w*(n-j)*a/((j+1)*(d-a))
    if next=0 then 0 else next+relativeRight n a d t (j+1) next

private theorem mass_balance {n a d j : ℕ} (hj : j < n) :
    binaryMassNum n a d j * ((n-j)*a) =
      binaryMassNum n a d (j+1) * ((j+1)*(d-a)) := by
  have he : n-j = (n-(j+1))+1 := by omega
  have hpow : (d-a)^(n-j) = (d-a)^(n-(j+1))*(d-a) := by
    conv_lhs => rw [he,pow_succ]
  unfold binaryMassNum
  rw [← Nat.choose_eq_fast_choose,hpow,pow_succ a]
  calc
    _ = (n.choose j*(n-j))*a^j*a*(d-a)^(n-(j+1))*(d-a) := by ring
    _ = _ := by rw [← Nat.choose_succ_right_eq];ring

private theorem left_bound {n a d W Q : ℕ} (ha : 0 < a) {j w : ℕ}
    (hj : j ≤ n) (hw : Q*binaryMassNum n a d j ≤ w*W) :
    Q*binaryPrefixNum n a d (j+1) ≤ relativeLeft n a d j w*W := by
  induction j generalizing w with
  | zero => simpa [binaryPrefixNum,relativeLeft] using hw
  | succ j ih =>
    let A := (n-j)*a
    let B := (j+1)*(d-a)
    let v := w*B/A+1
    have ap : 0 < A := Nat.mul_pos (by omega) ha
    have rel := mass_balance (a:=a) (d:=d) (show j<n by omega)
    change binaryMassNum n a d j*A=binaryMassNum n a d (j+1)*B at rel
    have up : w*B ≤ A*v := (Nat.lt_mul_div_succ (w*B) ap).le
    have step : Q*binaryMassNum n a d j ≤ v*W := by
      apply Nat.le_of_mul_le_mul_right _ ap
      calc
        _ = Q*(binaryMassNum n a d (j+1)*B) := by rw [←rel];ring
        _ ≤ w*W*B := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right B hw
        _ ≤ v*W*A := by nlinarith only [Nat.mul_le_mul_right W up]
    have h := ih (by omega) step
    change Q*(binaryPrefixNum n a d (j+1)+binaryMassNum n a d (j+1)) ≤ (w+relativeLeft n a d j _)*W
    have eq : w*(j+1)*(d-a)/((n-j)*a)+1=v := by dsimp [A,B,v];rw [Nat.mul_assoc]
    rw [eq]; nlinarith only [hw,h]

private theorem right_bound {n a d W Q : ℕ} (ha : a < d) (t j w : ℕ)
    (hj : j+t ≤ n) (hw : w*W ≤ Q*binaryMassNum n a d j) :
    Q*binaryPrefixNum n a d (j+1) + relativeRight n a d t j w*W ≤
      Q*binaryPrefixNum n a d (j+t+1) := by
  induction t generalizing j w with
  | zero => simp [relativeRight]
  | succ t ih =>
    let A := (n-j)*a
    let B := (j+1)*(d-a)
    let v := w*A/B
    have bp : 0 < B := Nat.mul_pos (by omega) (by omega)
    have rel := mass_balance (a:=a) (d:=d) (show j<n by omega)
    change binaryMassNum n a d j*A=binaryMassNum n a d (j+1)*B at rel
    have low : v*B ≤ w*A := Nat.div_mul_le_self _ _
    have step : v*W ≤ Q*binaryMassNum n a d (j+1) := by
      apply Nat.le_of_mul_le_mul_right _ bp
      calc
        _ ≤ w*W*A := by nlinarith only [Nat.mul_le_mul_right W low]
        _ ≤ Q*binaryMassNum n a d j*A := Nat.mul_le_mul_right A hw
        _ = _ := by rw [Nat.mul_assoc,rel];ring
    have h := ih (j+1) v (by omega) step
    rw [show j+t.succ+1=(j+1)+t+1 by omega]
    simp only [relativeRight,Nat.mul_assoc w (n-j) a]
    change Q*binaryPrefixNum n a d (j+1)+(if v=0 then 0 else v+relativeRight n a d t (j+1) v)*W ≤ _
    change Q*(binaryPrefixNum n a d (j+1)+binaryMassNum n a d (j+1)) + _ ≤ _ at h
    split
    · simp; nlinarith only [h,Nat.zero_le (Q*binaryMassNum n a d (j+1)),
          Nat.zero_le (relativeRight n a d t (j+1) v*W)]
    · nlinarith only [h,step]


/-- Once the rounded left mass is one tick and increases toward the cut,
every earlier rounded mass is also one tick. -/
private theorem relativeLeft_unit {n a d : ℕ} {j : ℕ} (hj : j ≤ n)
    (ratio : j*(d-a) < (n-j+1)*a) : relativeLeft n a d j 1 = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have sub : n-(j+1)+1=n-j := by omega
    rw [sub] at ratio
    have down : j*(d-a) < (n-j+1)*a :=
      (Nat.mul_le_mul_right _ (by omega : j≤j+1)).trans_lt
        (ratio.trans_le (Nat.mul_le_mul_right _ (by omega : n-j≤n-j+1)))
    simp only [relativeLeft,one_mul,Nat.div_eq_of_lt ratio,zero_add,ih (by omega) down]
    omega

def fastRelativeLeft (n a d : ℕ) : ℕ → ℕ → ℕ
  | 0,w => w
  | j+1,w =>
    if w=1 ∧ (j+1)*(d-a)<(n-j)*a then j+2
    else w+fastRelativeLeft n a d j (w*(j+1)*(d-a)/((n-j)*a)+1)

private theorem fastRelativeLeft_eq {n a d : ℕ} (j w : ℕ) (hj : j ≤ n) :
    fastRelativeLeft n a d j w = relativeLeft n a d j w := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [fastRelativeLeft]
    split
    · rename_i h;rw [h.1,relativeLeft_unit hj (by simpa [show n-(j+1)+1=n-j by omega] using h.2)]
    · rw [relativeLeft,ih _ (by omega)]

/-- Upper CDF in units of 2⁻²⁰. Relative masses use 2⁻³⁰ internally. -/
def relativeCdfUpper (n a d k : ℕ) : ℕ :=
  let L := fastRelativeLeft n a d k 1073741824
  let R := relativeRight n a d (n-k) k 1073741824
  (1048576*L)/(L+R)+1

theorem relativeCdfUpper_sound {n a d k : ℕ} (ha : 0<a) (hd : a<d) (hk : k≤n) :
    (1048576:ℝ)*(∑ j ∈ Finset.range (k+1), bernoulliSumMass ((a:ℝ)/d) n j) ≤
      (relativeCdfUpper n a d k:ℝ) := by
  let Q : ℕ := 1073741824
  let L := relativeLeft n a d k Q
  let R := relativeRight n a d (n-k) k Q
  let W := binaryMassNum n a d k
  let P := binaryPrefixNum n a d (k+1)
  let T := binaryPrefixNum n a d (n+1)
  have left : Q*P ≤ L*W := left_bound ha hk le_rfl
  have right := right_bound (W:=W) (Q:=Q) hd (n-k) k Q (by omega) le_rfl
  rw [show k+(n-k)+1=n+1 by omega] at right
  change Q*P+R*W ≤ Q*T at right
  have cross : (L+R)*P ≤ L*T := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0<Q)
    nlinarith only [Nat.mul_le_mul_right R left,Nat.mul_le_mul_right L right]
  have Lpos : 0<L := by
    cases k with
    | zero => exact (by decide : 0<1073741824)
    | succ k => dsimp only [L,relativeLeft,Q]; omega
  have tick := (Nat.lt_mul_div_succ (1048576*L) (show 0<L+R by omega)).le
  have round : 1048576*P ≤ relativeCdfUpper n a d k*T := by
    change 1048576*P ≤ (1048576*fastRelativeLeft n a d k Q/(fastRelativeLeft n a d k Q+R)+1)*T
    rw [fastRelativeLeft_eq k Q hk]
    change _ ≤ (1048576*L/(L+R)+1)*T
    apply Nat.le_of_mul_le_mul_right _ (show 0<L+R by omega)
    nlinarith only [Nat.mul_le_mul_right T tick,Nat.mul_le_mul_right 1048576 cross]
  have dpos : 0<(d:ℝ)^n := pow_pos (by exact_mod_cast ha.trans hd) n
  have tot := binaryPrefixNum_exact (n:=n) (m:=n+1) (a:=a) (d:=d) le_rfl (ha.trans hd) hd.le
  rw [sum_bernoulliSumMass,div_eq_iff dpos.ne',one_mul] at tot
  rw [←binaryPrefixNum_exact (by omega : k+1≤n+1) (ha.trans hd) hd.le,←mul_div_assoc,div_le_iff₀ dpos,←tot]
  exact_mod_cast round

end BerryEsseen.BinaryGrid
