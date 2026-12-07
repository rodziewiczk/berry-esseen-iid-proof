module

public import Eighteen.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip242

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (121/420), (81/280), (-1/2), (-591902937/1250000000), (9618719791/5000000000), (-5500000000000000000000/14962453005912761877241), 3⟩],
   [⟨5, (121/420), (81/280), 0, (85522633/5000000000), (9618719791/5000000000), (-14500000000000000000000/134662077053214856895169), 2⟩],
   (-4138987473535611889819732196825687177/11325250620826663702500000000000000000)⟩

theorem checked4 : input4.check 18 strip242Cell4 strip242Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (121/420), (81/280), 0, (85522633/5000000000), (9618719791/5000000000), (-14500000000000000000000/134662077053214856895169), 2⟩],
   [⟨5, (121/420), (81/280), (1/4), (2694278533/10000000000), (9618719791/5000000000), (6250000000000000000/280545993922802253877), 2⟩],
   (22620465000000/163845888396047)⟩

theorem checked5 : input5.check 18 strip242Cell5 strip242Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨5, (121/420), (81/280), (1/4), (2694278533/10000000000), (9618719791/5000000000), (6250000000000000000/280545993922802253877), 2⟩],
   [⟨5, (121/420), (81/280), (1/2), (2605113753/5000000000), (9618719791/5000000000), (128125000000000000000/841637981768406761631), 2⟩],
   (864641715250373991/2685998170427000000)⟩

theorem checked6 : input6.check 18 strip242Cell6 strip242Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip242Box1.domain 18)
  | 4 => some ⟨strip242Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip242Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip242Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip242Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip242
