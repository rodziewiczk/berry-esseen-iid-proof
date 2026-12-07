module

public import Eighteen.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip227

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (227/840), (19/70), 0, (550004417/10000000000), (18866880603/10000000000), (-15500000000000000000000/33017041049757919962633), 3⟩],
   [⟨4, (227/840), (19/70), (1/4), (3006623261/10000000000), (18866880603/10000000000), (-11125000000000000000000/33017041049757919962633), 2⟩],
   (-24675021043667786536319683537230137391/20429506246535386756000000000000000000)⟩

theorem checked0 : input0.check 18 strip227Cell0 strip227Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [0],
   [⟨4, (227/840), (19/70), (1/4), (3006623261/10000000000), (18866880603/10000000000), (-11125000000000000000000/33017041049757919962633), 2⟩],
   [⟨4, (227/840), (19/70), (1/2), (5575242877/10000000000), (18866880603/10000000000), (-750000000000000000000/3668560116639768884737), 2⟩],
   (-3754684274343750000/5107376561633846689)⟩

theorem checked1 : input1.check 18 strip227Cell1 strip227Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (227/840), (19/70), (-1/2), (-4622995777/10000000000), (18866880603/10000000000), (-750000000000000000000/3668560116639768884737), 2⟩],
   [⟨5, (227/840), (19/70), 0, (98279947/2000000000), (18866880603/10000000000), (20000000000000000000/330170410571903233563), 2⟩],
   (-333048241073465756072091/466960142777951697280000)⟩

theorem checked2 : input2.check 18 strip227Cell2 strip227Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip227Box0.domain 18)
  | 0 => some ⟨strip227Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip227Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip227Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip227Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip227
