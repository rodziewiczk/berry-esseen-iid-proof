module

public import Step15.CountPlacement.Strip305

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip305

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (61/168), (51/140), (-1/2), (-1182898859/2500000000), (1164870649/625000000), (78125000000000000000/4077047272065129851139), 2⟩],
   [⟨6, (61/168), (51/140), 0, (119796813/2000000000), (1164870649/625000000), (390625000000000000000/1359015757355043283713), 3⟩],
   (594743083316592310191/653912892421062500000)⟩

theorem checked8 : input8.check 15 strip305Cell8 strip305Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip305Box2.domain 15)
  | 8 => some ⟨strip305Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip305Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip305
