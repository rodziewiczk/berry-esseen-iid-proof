module

public import Seventeen.CountPlacement.Strip342

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip342

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (57/140), (49/120), 0, (92601151/10000000000), (20266111561/10000000000), (-14125000000000000000000/30399167338383079483467), 3⟩],
   [⟨6, (57/140), (49/120), (1/2), (5260715101/10000000000), (20266111561/10000000000), (-6625000000000000000000/30399167338383079483467), 2⟩],
   (-545770645934587561653526992041787069/821741877300638653450000000000000000)⟩

theorem checked0 : input0.check 17 strip342Cell0 strip342Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (57/140), (49/120), (-1/2), (-5125238479/10000000000), (20266111561/10000000000), (-6625000000000000000000/30399167338383079483467), 2⟩],
   [⟨7, (57/140), (137/336), 0, 0, (20261519183/10000000000), (359375000000000000000/10637297572732779981879), 2⟩, ⟨7, (137/336), (49/120), 0, 0, (20266111561/10000000000), (25000000000000000000/868547638416431737227), 2⟩],
   (3071915000000/23243492600409)⟩

theorem checked1 : input1.check 17 strip342Cell1 strip342Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (57/140), (137/336), 0, 0, (20261519183/10000000000), (359375000000000000000/10637297572732779981879), 2⟩, ⟨7, (137/336), (49/120), 0, 0, (20266111561/10000000000), (25000000000000000000/868547638416431737227), 2⟩],
   [⟨7, (57/140), (49/120), (1/2), (988352531/2000000000), (20266111561/10000000000), (1675000000000000000000/6079833468915022160589), 3⟩],
   (8512987283207979299/11621746300204500000)⟩

theorem checked2 : input2.check 17 strip342Cell2 strip342Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip342Box0.domain 17)
  | 0 => some ⟨strip342Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip342Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip342Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip342Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip342
