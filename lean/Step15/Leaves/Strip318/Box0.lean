module

public import Step15.CountPlacement.Strip318

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip318

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨5, (53/140), (91/240), 0, 0, (9395463777/5000000000), (-625000000000000000000/1708266141004202657147), 2⟩, ⟨5, (91/240), (319/840), 0, 0, (2349581747/1250000000), (-48750000000000000000000/131576577816674645659963), 2⟩],
   [⟨5, (53/140), (319/840), (1/2), (639150173/1250000000), (2349581747/1250000000), (-13750000000000000000000/131576577816674645659963), 2⟩],
   (-1586956167268695458505788314351754419192756565859/2690655581607178823046875000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip318Cell0 strip318Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip318Box0.domain 15)
  | 0 => some ⟨strip318Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip318Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip318
