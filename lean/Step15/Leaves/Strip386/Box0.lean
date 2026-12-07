module

public import Step15.CountPlacement.Strip386

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip386

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨6, (193/420), (172431267650129/375000000000000), 0, (71609001/2500000000), (38604557/20000000), (-4486253530025800000000/9651139249436412975873), 3⟩],
   [⟨6, (193/420), (172431267650129/375000000000000), (1/2), (346312829/625000000), (38604557/20000000), (-662084510008600000000/3217046416478804325291), 2⟩],
   (-231325139695998454663525720646712075000000/377318750303397025712624906225640033997577)⟩

theorem checked0 : input0.check 15 strip386Cell0 strip386Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (193/420), (129/280), (-1/2), (-1266765323/2500000000), (2413131229/1250000000), (-898437500000000000000/4222979649787092633999), 2⟩],
   [⟨7, (193/420), (773/1680), 0, 0, (9651609509/5000000000), (214843750000000000000/4222579160193315747777), 2⟩, ⟨7, (773/1680), (129/280), 0, 0, (2413131229/1250000000), (195312500000000000000/4222979650635398109639), 2⟩],
   (754015500000/4366721098367)⟩

theorem checked1 : input1.check 15 strip386Cell1 strip386Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (193/420), (773/1680), 0, 0, (9651609509/5000000000), (214843750000000000000/4222579160193315747777), 2⟩, ⟨7, (773/1680), (129/280), 0, 0, (2413131229/1250000000), (195312500000000000000/4222979650635398109639), 2⟩],
   [⟨7, (193/420), (129/280), (1/2), (2500343841/5000000000), (2413131229/1250000000), (429687500000000000000/1407659883545132703213), 3⟩],
   (14695035802105886703/27292006864793750000)⟩

theorem checked2 : input2.check 15 strip386Cell2 strip386Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip386Box0.domain 15)
  | 0 => some ⟨strip386Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip386Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip386Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip386Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip386
