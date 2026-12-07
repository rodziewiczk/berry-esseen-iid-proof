module

public import Step15.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip246

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input22 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (41/140), (247/840), 0, (33051293/2000000000), (17645833083/10000000000), (-2875000000000000000000/12352083156216293212499), 2⟩],
   [⟨4, (41/140), (247/840), (1/4), (2676140977/10000000000), (17645833083/10000000000), (-1125000000000000000000/12352083156216293212499), 2⟩],
   (-420045632933528323599848251534785441/1526418455907753095750000000000000000)⟩

theorem checked22 : input22.check 15 strip246Cell22 strip246Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨4, (41/140), (247/840), (1/4), (2676140977/10000000000), (17645833083/10000000000), (-1125000000000000000000/12352083156216293212499), 2⟩],
   [⟨4, (41/140), (247/840), (1/2), (5219579959/10000000000), (17645833083/10000000000), (195312500000000000000/3860025987165803390313), 2⟩],
   (139632500000/615714365673)⟩

theorem checked23 : input23.check 15 strip246Cell23 strip246Box3.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (41/140), (247/840), (-1/2), (-4271192727/10000000000), (17645833083/10000000000), (195312500000000000000/3860025987165803390313), 2⟩],
   [⟨5, (41/140), (247/840), 0, (1193683821/10000000000), (17645833083/10000000000), (429687500000000000000/1286675329055267796771), 3⟩],
   (23752583898798417019/61571436567300000000)⟩

theorem checked24 : input24.check 15 strip246Cell24 strip246Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip246Box3.domain 15)
  | 22 => some ⟨strip246Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip246Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip246Cell24, input24.certify checked24⟩
  | _ => none

theorem covers3 : strip246Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip246
