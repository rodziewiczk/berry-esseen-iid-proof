module

public import Sharp.GaussianRayEnvelope
public import Sharp.EsseenConstant
public import BerryEsseen.Probability.SmoothingRecurrence

/-! Enclose the next score from its predecessor. The divisor 15 in the
displacement estimate is a universal smoothing constant. The preceding
sample size enters separately through the two square roots. -/

@[expose] public section
open BerryEsseen
namespace Sharp.SupportRay.Envelope

def scoreBound (e : Envelope) : ℚ :=
  let cap := 40974/100000
  cap + (cap/2 + e.scale/15 + 2*e.scale/(25*e.root))/e.previous

theorem score_bound {e : Envelope} (ok : e.valid) (pred : optimalConstant e.previous ≤ esseenConstant) :
    optimalConstant (e.previous+1) ≤ (e.scoreBound:ℝ) := by
  obtain ⟨hm,hr,root,scale⟩ := e.parameters ok
  let m := (e.previous:ℝ)
  let s := Real.sqrt ((m+1)/m)
  have pos : 0 < m := hm
  have high : s ≤ e.scale := by simpa [s,m,supportScale] using scale
  have low : 1 ≤ s := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by rw [le_div_iff₀ pos]; linarith)
  have shift : esseenConstant/(s+1) ≤ (40974/100000:ℝ)/2 :=
    div_le_div₀ (by norm_num) esseen_enclosure.2 (by norm_num) (by linarith)
  have last : 2*s/(25*Real.sqrt m) ≤ 2*(e.scale:ℝ)/(25*e.root) :=
    div_le_div₀ (by linarith only [low,high]) (by linarith only [high]) (by positivity) (by linarith only [root])
  have k : 2 ≤ e.previous+1 := by have := Nat.cast_pos.mp hm; omega
  have step := scaled_excess_le_of_pred_le_esseenConstant k (by simpa using pred)
  simp only [Nat.add_sub_cancel, Nat.cast_add_one] at step
  change (m+1)*(optimalConstant (e.previous+1)-esseenConstant) ≤
    ((m+1)/m)*(esseenConstant/(s+1)+s/15+2*s/(25*Real.sqrt m)) at step
  have price := add_le_add (add_le_add shift (div_le_div_of_nonneg_right high (by norm_num : (0:ℝ) ≤ 15))) last
  have scaled := step.trans (mul_le_mul_of_nonneg_left price (by positivity))
  have gain : optimalConstant (e.previous+1)-esseenConstant ≤
      ((40974/100000:ℝ)/2+e.scale/15+2*e.scale/(25*e.root))/m := by
    apply (mul_le_mul_iff_right₀ (show 0 < m+1 by positivity)).mp
    convert scaled using 1
    ring
  unfold scoreBound
  push_cast
  linarith only [gain,esseen_enclosure.2]

end Sharp.SupportRay.Envelope
