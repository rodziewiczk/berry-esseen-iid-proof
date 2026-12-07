module

public import BerryEsseen.Analysis.StationaryExteriorBelow625
import all BerryEsseen.Analysis.StationaryExteriorBelow625

/-! Outside the central probability window it suffices to check those
mesh cells whose counts meet the signed stationary displacement. -/

@[expose] public section
open Real Set
namespace BerryEsseen.BinaryGrid

def edgeCells (n a len : ℕ) : Bool :=
  (List.range len).all fun j =>
    let x := a+j
    let k := n*(x+1)/10000
    decide (n*(x+1)*1000 < (1000*k+238)*10000 ∨
      (1000*k+445)*10000 < n*x*1000) || exteriorCell n x

def middleEdges (n : ℕ) : Bool := edgeCells n 3900 80 && edgeCells n 4360 40

theorem middleEdges_sound {n k : ℕ} (hn : 625 ≤ n) (top : n ≤ 699) (tested : middleEdges n)
    {p : ℝ} (edge : p ∈ Icc (390/1000:ℝ) (398/1000) ∨ p ∈ Icc (436/1000:ℝ) (440/1000))
    (phase : (n:ℝ)*p-k ∈ Icc (238/1000:ℝ) (445/1000)) : binaryRightScore p n k ≤ 4097/10000 := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp tested
  rcases edge with edge | edge
  · apply narrowStrip_sound (n:=n) (k:=k) (a:=3900) (len:=80) (by omega) (by omega) (by decide) (by decide) (by decide) left _ phase
    norm_num
    constructor <;> linarith only [edge.1,edge.2]
  · apply narrowStrip_sound (n:=n) (k:=k) (a:=4360) (len:=40) (by omega) (by omega) (by decide) (by decide) (by decide) right _ phase
    norm_num
    constructor <;> linarith only [edge.1,edge.2]

end BerryEsseen.BinaryGrid
