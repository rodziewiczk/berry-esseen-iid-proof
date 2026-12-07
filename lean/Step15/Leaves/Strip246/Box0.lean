module

public import Step15.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip246

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (41/140), (247/840), (-1/2), (-457911477/1000000000), (17645833083/10000000000), (-6375000000000000000000/12352083156216293212499), 3⟩],
   [⟨4, (41/140), (247/840), 0, (33051293/2000000000), (17645833083/10000000000), (-2875000000000000000000/12352083156216293212499), 2⟩],
   (-497661577015361455384547447140553/731908083614495018750000000000000)⟩

theorem checked0 : input0.check 15 strip246Cell0 strip246Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (41/140), (247/840), 0, (33051293/2000000000), (17645833083/10000000000), (-2875000000000000000000/12352083156216293212499), 2⟩],
   [⟨4, (41/140), (247/840), (1/16), (787198307/10000000000), (17645833083/10000000000), (-2437500000000000000000/12352083156216293212499), 2⟩],
   (-276623395203280519586157/412210632691683594560000)⟩

theorem checked1 : input1.check 15 strip246Cell1 strip246Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip246Box0.domain 15)
  | 0 => some ⟨strip246Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip246Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip246Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip246
