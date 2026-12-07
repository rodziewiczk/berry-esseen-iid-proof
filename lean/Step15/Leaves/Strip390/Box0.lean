module

public import Step15.CountPlacement.Strip390

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip390

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (13/28), (391/840), (-1/2), (-5068149803/10000000000), (9659349873/5000000000), (-1350000000000000000000/5409235928037935359177), 2⟩],
   [⟨7, (13/28), (781/1680), 0, 0, (19317090329/10000000000), (4882812500000000000/352134459115853038359), 2⟩, ⟨7, (781/1680), (391/840), 0, 0, (9659349873/5000000000), (19531250000000000000/2112982784813971622979), 2⟩],
   (11170600000/194501914893)⟩

theorem checked0 : input0.check 15 strip390Cell0 strip390Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (13/28), (781/1680), 0, 0, (19317090329/10000000000), (4882812500000000000/352134459115853038359), 2⟩, ⟨7, (781/1680), (391/840), 0, 0, (9659349873/5000000000), (19531250000000000000/2112982784813971622979), 2⟩],
   [⟨7, (13/28), (391/840), (1/2), (4990687531/10000000000), (9659349873/5000000000), (566406250000000000000/2112982784813971622979), 3⟩],
   (42003725534054376043/81042464538750000000)⟩

theorem checked1 : input1.check 15 strip390Cell1 strip390Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip390Box0.domain 15)
  | 0 => some ⟨strip390Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip390Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip390Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip390
