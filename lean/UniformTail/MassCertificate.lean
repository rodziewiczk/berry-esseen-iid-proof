module

public import UniformTail.MassLower

/-! All numerical inputs to the mass lower bound are rational. The
root is rounded upward in Python. Its square is checked exactly here. -/

@[expose] public section
open Set
namespace Sharp.UniformTail

structure MassCertificate where
  floor : ℕ
  probability : RationalRange
  delta : RationalRange
  root : ℚ
  mass : ℚ

namespace MassCertificate

def frequency (w : MassCertificate) := segment w.floor w.probability w.delta
def vmin (w : MassCertificate) := varianceMin w.frequency.lo w.frequency.hi
def radius (w : MassCertificate) := max (-w.delta.lo) w.delta.hi
def tangent (w : MassCertificate) : ℚ := 1 - (w.radius^2/2+1/12)/(w.floor*w.vmin)

def check (w : MassCertificate) : Bool :=
  decide (0 < w.floor ∧ 0 < w.frequency.lo ∧ w.frequency.hi < 1 ∧ 0 < w.vmin ∧
    0 < w.root ∧ varianceMax w.frequency.lo w.frequency.hi ≤ w.root^2 ∧
    0 ≤ w.tangent ∧ w.mass ≤ (39894/100000)/w.root*w.tangent)

/-- Every realizable point of a passing cell has an interior reference
count, and the certified lower mass holds at that count. -/
theorem sound {w : MassCertificate} (ok : w.check) {n k : ℕ} (hn : w.floor ≤ n)
    {p : ℝ} (prob : w.probability.Contains p) (delta : w.delta.Contains ((k:ℝ)-(n:ℝ)*p)) :
    0 < k ∧ k < n ∧ (w.mass:ℝ) ≤ Real.sqrt n * binomialMass n k p := by
  obtain ⟨floor,lo,hi,v,root,upper,small,last⟩ := of_decide_eq_true ok
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (floor.trans_le hn)
  have every := segment_all floor hn prob delta
  have interior {x : ℝ} (h : x ∈ uIcc p ((k:ℝ)/n)) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨(show (0:ℝ) < w.frequency.lo by exact_mod_cast lo).trans_le (every x h).1,
      (every x h).2.trans_lt (by exact_mod_cast hi)⟩
  have emp := interior right_mem_uIcc
  have hk : 0 < k := by exact_mod_cast ((div_pos_iff_of_pos_right npos).mp emp.1 : 0 < (k:ℝ))
  have hkn : k < n := by exact_mod_cast (div_lt_one npos).mp emp.2
  have radius : |(k:ℝ)-(n:ℝ)*p| ≤ (w.radius:ℝ) := by
    unfold radius
    push_cast
    exact abs_le.mpr ⟨by linarith only [delta.1, le_max_left (-(w.delta.lo:ℝ)) (w.delta.hi:ℝ)],
      delta.2.trans (le_max_right _ _)⟩
  have rootPos : (0:ℝ) < w.root := by exact_mod_cast root
  have vmax := varianceMax_sound (every _ right_mem_uIcc)
  have up : (varianceMax w.frequency.lo w.frequency.hi:ℝ) ≤ (w.root:ℝ)^2 := by exact_mod_cast upper
  have maximum := (Real.sqrt_le_iff).mpr ⟨rootPos.le,vmax.trans up⟩
  have lower : (w.mass:ℝ) ≤ (39894/100000)/(w.root:ℝ)*
      (1-((w.radius:ℝ)^2/2+1/12)/((w.floor:ℝ)*(w.vmin:ℝ))) := by
    unfold tangent at last
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr last
  refine ⟨hk,hkn,lower.trans (mass_lower floor hn hk hkn (interior left_mem_uIcc)
    (by exact_mod_cast v) radius (fun x hx => varianceMin_sound (every x hx)) maximum ?_)⟩
  unfold tangent at small
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr small

end MassCertificate
end Sharp.UniformTail
#print axioms Sharp.UniformTail.MassCertificate.sound
