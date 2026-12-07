module

public import Step16.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip231

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [1],
   [⟨4, (11/40), (29/105), (-1/2), (-4484293653/10000000000), (17884487001/10000000000), (-193000000/375574227), 3⟩],
   [⟨4, (11/40), (29/105), (-3/8), (-1674551027/5000000000), (17884487001/10000000000), (-166750000/375574227), 3⟩],
   (-1897711476406252174373164220380246299/1359931656797867678800000000000000000)⟩

theorem checked0 : input0.check 16 strip231Cell0 strip231Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [(3/2)],
   [⟨4, (11/40), (29/105), (-3/8), (-1674551027/5000000000), (17884487001/10000000000), (-166750000/375574227), 3⟩],
   [⟨4, (11/40), (29/105), (-5/16), (-13839041/50000000), (17884487001/10000000000), (-153625000/375574227), 3⟩],
   (-1656803430093750000/1289590364204874523)⟩

theorem checked1 : input1.check 16 strip231Cell1 strip231Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (11/40), (29/105), (-5/16), (-13839041/50000000), (17884487001/10000000000), (-153625000/375574227), 3⟩],
   [⟨4, (11/40), (29/105), (-1/4), (-2178146213/10000000000), (17884487001/10000000000), (-140500000/375574227), 3⟩],
   (-44559545744593750000/37398120561941361167)⟩

theorem checked2 : input2.check 16 strip231Cell2 strip231Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (11/40), (29/105), (-1/4), (-2178146213/10000000000), (17884487001/10000000000), (-140500000/375574227), 3⟩],
   [⟨4, (11/40), (29/105), 0, (62746293/2500000000), (17884487001/10000000000), (-88000000/375574227), 2⟩],
   (-27831942716000000000/37398120561941361167)⟩

theorem checked3 : input3.check 16 strip231Cell3 strip231Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (11/40), (29/105), 0, (62746293/2500000000), (17884487001/10000000000), (-88000000/375574227), 2⟩],
   [⟨4, (11/40), (29/105), (1/16), (217829451/2500000000), (17884487001/10000000000), (-74875000/375574227), 2⟩],
   (-14827337412123062715303/21248932137466682481250)⟩

theorem checked4 : input4.check 16 strip231Cell4 strip231Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip231Box0.domain 16)
  | 0 => some ⟨strip231Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip231Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip231Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip231Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip231Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip231Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip231
