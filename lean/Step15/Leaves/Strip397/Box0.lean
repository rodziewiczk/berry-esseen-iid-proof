module

public import Step15.CountPlacement.Strip397

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip397

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (397/840), (199/420), (-1/2), (-2526333371/5000000000), (19338332101/10000000000), (-42500000000000000000000/135368324678787784979773), 2⟩],
   [⟨7, (397/840), (53/112), 0, 0, (9668554549/5000000000), (-68750000000000000000/1353597636853529785249), 2⟩, ⟨7, (53/112), (199/420), 0, 0, (19338332101/10000000000), (-7500000000000000000000/135368324678787784979773), 2⟩],
   (-339841970080107471618342540816034328697/2428378112221379845898900000000000000000)⟩

theorem checked0 : input0.check 15 strip397Cell0 strip397Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (397/840), (53/112), 0, 0, (9668554549/5000000000), (-68750000000000000000/1353597636853529785249), 2⟩, ⟨7, (53/112), (199/420), 0, 0, (19338332101/10000000000), (-7500000000000000000000/135368324678787784979773), 2⟩],
   [⟨7, (397/840), (199/420), (1/2), (624191527/1250000000), (19338332101/10000000000), (429687500000000000000/2115130073530212818037), 2⟩],
   (88467825183184329729/182924057487615625000)⟩

theorem checked1 : input1.check 15 strip397Cell1 strip397Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip397Box0.domain 15)
  | 0 => some ⟨strip397Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip397Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip397Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip397
