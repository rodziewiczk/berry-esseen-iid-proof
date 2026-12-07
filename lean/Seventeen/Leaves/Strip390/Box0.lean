module

public import Seventeen.CountPlacement.Strip390

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip390

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (13/28), (391/840), (-1/2), (-1018478137/2000000000), (2056632639/1000000000), (-3470000000000000000000/17275714165173263399061), 2⟩],
   [⟨8, (13/28), (781/1680), 0, 0, (4112922607/2000000000), (2546875000000000000000/53982109216078039469991), 2⟩, ⟨8, (781/1680), (391/840), 0, 0, (2056632639/1000000000), (4562500000000000000000/107973213554005388129457), 2⟩],
   (11170600000/64833971631)⟩

theorem checked0 : input0.check 17 strip390Cell0 strip390Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (13/28), (781/1680), 0, 0, (4112922607/2000000000), (2546875000000000000000/53982109216078039469991), 2⟩, ⟨8, (781/1680), (391/840), 0, 0, (2056632639/1000000000), (4562500000000000000000/107973213554005388129457), 2⟩],
   [⟨8, (13/28), (391/840), (1/2), (198655919/400000000), (2056632639/1000000000), (30812500000000000000000/107973213554005388129457), 3⟩],
   (948376114312623164/1899432762626953125)⟩

theorem checked1 : input1.check 17 strip390Cell1 strip390Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip390Box0.domain 17)
  | 0 => some ⟨strip390Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip390Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip390Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip390
