module

public import Step16.CountPlacement.Strip272

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip272

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input22 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (34/105), (13/40), 0, (2007611/625000000), (4683748499/2500000000), (-250000000/2341874249), 2⟩],
   [⟨5, (34/105), (13/40), (1/2), (2541082919/5000000000), (4683748499/2500000000), (3000000000000000000000/18734993996004683748499), 2⟩],
   (877066640625/1411973716463)⟩

theorem checked22 : input22.check 16 strip272Cell22 strip272Box2.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (34/105), (13/40), (-1/2), (-4211222869/10000000000), (4683748499/2500000000), (3000000000000000000000/18734993996004683748499), 2⟩],
   [⟨6, (34/105), (13/40), 0, (324002061/2500000000), (4683748499/2500000000), (8000000000000000000000/18734993996004683748499), 3⟩],
   (2010521271712976792847/1807326357072640000000)⟩

theorem checked23 : input23.check 16 strip272Cell23 strip272Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip272Box2.domain 16)
  | 22 => some ⟨strip272Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip272Cell23, input23.certify checked23⟩
  | _ => none

theorem covers2 : strip272Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip272
