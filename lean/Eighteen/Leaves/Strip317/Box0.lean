module

public import Eighteen.CountPlacement.Strip317

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip317

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (317/840), (127/336), 0, 0, (5142946273/2500000000), (-3125000000000000000000/8000138645972359497051), 2⟩, ⟨6, (127/336), (53/140), 0, 0, (20578123911/10000000000), (-237500000000000000000/600195280672900989069), 2⟩],
   [⟨6, (317/840), (53/140), (1/2), (639786409/1250000000), (20578123911/10000000000), (-275000000000000000000/1800585842018702967207), 2⟩],
   (-51993580060142015433764225060840211/110191765736556564677440000000000000)⟩

theorem checked0 : input0.check 18 strip317Cell0 strip317Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (317/840), (53/140), (-1/2), (-5074115577/10000000000), (20578123911/10000000000), (-275000000000000000000/1800585842018702967207), 2⟩],
   [⟨7, (317/840), (53/140), 0, (18595723/5000000000), (20578123911/10000000000), (162500000000000000000/1800585842390358429483), 2⟩],
   (20825190000000/57402935858713)⟩

theorem checked1 : input1.check 18 strip317Cell1 strip317Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (317/840), (53/140), 0, (18595723/5000000000), (20578123911/10000000000), (162500000000000000000/1800585842390358429483), 2⟩],
   [⟨7, (317/840), (53/140), (1/2), (5033239417/10000000000), (20578123911/10000000000), (200000000000000000000/600195280796786143161), 3⟩],
   (9736766730126894087/11480587171742600000)⟩

theorem checked2 : input2.check 18 strip317Cell2 strip317Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip317Box0.domain 18)
  | 0 => some ⟨strip317Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip317Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip317Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip317Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip317
