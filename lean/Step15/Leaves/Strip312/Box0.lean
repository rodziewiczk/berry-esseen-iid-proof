module

public import Step15.CountPlacement.Strip312

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip312

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (13/35), (313/840), (-1/2), (-4779041339/10000000000), (18725948293/10000000000), (-38125000000000000000000/65540819015796099545521), 3⟩],
   [⟨5, (13/35), (125/336), 0, 0, (9359929781/5000000000), (-8125000000000000000000/26207803386085908929559), 2⟩, ⟨5, (125/336), (313/840), 0, 0, (18725948293/10000000000), (-20625000000000000000000/65540819015796099545521), 2⟩],
   (-44731544970880664445861273069053018451/49283521782450783542000000000000000000)⟩

theorem checked0 : input0.check 15 strip312Cell0 strip312Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (13/35), (125/336), 0, 0, (9359929781/5000000000), (-8125000000000000000000/26207803386085908929559), 2⟩, ⟨5, (125/336), (313/840), 0, 0, (18725948293/10000000000), (-20625000000000000000000/65540819015796099545521), 2⟩],
   [⟨5, (13/35), (313/840), (1/2), (5049254411/10000000000), (18725948293/10000000000), (-3125000000000000000000/65540819015796099545521), 2⟩],
   (-3439572325746864608381157/5734809807412454812160000)⟩

theorem checked1 : input1.check 15 strip312Cell1 strip312Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip312Box0.domain 15)
  | 0 => some ⟨strip312Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip312Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip312Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip312
