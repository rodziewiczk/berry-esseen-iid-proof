module

public import Eighteen.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip243

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨5, (81/280), (61/210), (1/4), (2680122627/10000000000), (4815207627/2500000000), (2343750000000000000/210665333689150412303), 2⟩],
   [⟨5, (81/280), (61/210), (1/2), (5198188183/10000000000), (4815207627/2500000000), (29687500000000000000/210665333689150412303), 2⟩],
   (45799460000000/73088510539167)⟩

theorem checked7 : input7.check 18 strip243Cell7 strip243Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (81/280), (61/210), (-1/2), (-4105758129/10000000000), (4815207627/2500000000), (29687500000000000000/210665333689150412303), 2⟩],
   [⟨6, (81/280), (61/210), 0, (1398358941/10000000000), (4815207627/2500000000), (84375000000000000000/210665333689150412303), 3⟩],
   (13549974031194266407/10151182019328750000)⟩

theorem checked8 : input8.check 18 strip243Cell8 strip243Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip243Box2.domain 18)
  | 7 => some ⟨strip243Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip243Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip243Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip243
