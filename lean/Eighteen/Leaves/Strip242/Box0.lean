module

public import Eighteen.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip242

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [(5/4)],
   [⟨5, (121/420), (81/280), (-3/4), (-7038115853/10000000000), (9618719791/5000000000), (-67000000000000000000000/134662077053214856895169), 3⟩],
   [⟨5, (121/420), (81/280), (-1/2), (-591902937/1250000000), (9618719791/5000000000), (-5500000000000000000000/14962453005912761877241), 3⟩],
   (-151019910423562669092163859558419629/125196507873750629030000000000000000)⟩

theorem checked0 : input0.check 18 strip242Cell0 strip242Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨5, (121/420), (81/280), (-1/2), (-591902937/1250000000), (9618719791/5000000000), (-5500000000000000000000/14962453005912761877241), 3⟩],
   [⟨5, (121/420), (81/280), (-3/8), (-353938813/1000000000), (9618719791/5000000000), (-40750000000000000000000/134662077053214856895169), 2⟩],
   (-1374904945968750000/1345086448230378659)⟩

theorem checked1 : input1.check 18 strip242Cell1 strip242Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (121/420), (81/280), (-3/8), (-353938813/1000000000), (9618719791/5000000000), (-40750000000000000000000/134662077053214856895169), 2⟩],
   [⟨5, (121/420), (81/280), (-1/4), (-289976881/1250000000), (9618719791/5000000000), (-32000000000000000000000/134662077053214856895169), 2⟩],
   (-132302821270921875000/162755460235875817739)⟩

theorem checked2 : input2.check 18 strip242Cell2 strip242Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (121/420), (81/280), (-1/4), (-289976881/1250000000), (9618719791/5000000000), (-32000000000000000000000/134662077053214856895169), 2⟩],
   [⟨5, (121/420), (81/280), 0, (85522633/5000000000), (9618719791/5000000000), (-14500000000000000000000/134662077053214856895169), 2⟩],
   (-21275514311029628006781837/32551092047175163547800000)⟩

theorem checked3 : input3.check 18 strip242Cell3 strip242Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip242Box0.domain 18)
  | 0 => some ⟨strip242Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip242Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip242Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip242Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip242Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip242
