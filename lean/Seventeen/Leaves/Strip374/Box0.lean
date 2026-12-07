module

public import Seventeen.CountPlacement.Strip374

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip374

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨7, (187/420), (499/1120), 0, 0, (10246428533/5000000000), (-62500000000000000000/223094866957733040501), 2⟩, ⟨7, (499/1120), (107/240), 0, 0, (5123549507/2500000000), (-2171875000000000000000/7685324259974058232491), 2⟩, ⟨7, (107/240), (1499/3360), 0, 0, (4099106311/2000000000), (-30671875000000000000000/107601540660619796044023), 2⟩, ⟨7, (1499/3360), (25/56), 0, 0, (20496857649/10000000000), (-1250000000000000000000/4347818289022856612083), 2⟩],
   [⟨7, (187/420), (25/56), (1/2), (1254383023/2500000000), (20496857649/10000000000), (-6250000000000000000000/143478003537754268198739), 2⟩],
   (-444206464386666320781600926912435321303/4105106684077463650305000000000000000000)⟩

theorem checked0 : input0.check 17 strip374Cell0 strip374Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨8, (187/420), (25/56), (-1/2), (-4998566941/10000000000), (20496857649/10000000000), (-6250000000000000000000/143478003537754268198739), 2⟩],
   [⟨8, (187/420), (25/56), 0, (180776341/10000000000), (20496857649/10000000000), (7187500000000000000000/35869500891662701526333), 2⟩],
   (1243144601092276284339/2165444218782020000000)⟩

theorem checked1 : input1.check 17 strip374Cell1 strip374Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip374Box0.domain 17)
  | 0 => some ⟨strip374Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip374Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip374Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip374
