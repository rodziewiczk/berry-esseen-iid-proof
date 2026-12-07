module

public import Step16.CountPlacement.Strip369

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip369

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (123/280), (37/84), (-1/2), (-5116068317/10000000000), (19857770917/10000000000), (-28750000000/104253297309), 2⟩],
   [⟨7, (123/280), (211/480), 0, 0, (19853456179/10000000000), (-62500000/3722523033), 2⟩, ⟨7, (211/480), (739/1680), 0, 0, (19854901667/10000000000), (-250000000/13029779217), 2⟩, ⟨7, (739/1680), (493/1120), 0, 0, (2482042489/1250000000), (-750000000/34748594839), 2⟩, ⟨7, (493/1120), (37/84), 0, 0, (19857770917/10000000000), (-2500000000/104253297309), 2⟩],
   (-1536610659769176632797003598698353/34465880566755963653094482421875000)⟩

theorem checked0 : input0.check 16 strip369Cell0 strip369Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (123/280), (211/480), 0, 0, (19853456179/10000000000), (-62500000/3722523033), 2⟩, ⟨7, (211/480), (739/1680), 0, 0, (19854901667/10000000000), (-250000000/13029779217), 2⟩, ⟨7, (739/1680), (493/1120), 0, 0, (2482042489/1250000000), (-750000000/34748594839), 2⟩, ⟨7, (493/1120), (37/84), 0, 0, (19857770917/10000000000), (-2500000000/104253297309), 2⟩],
   [⟨7, (123/280), (37/84), (1/2), (246502477/500000000), (19857770917/10000000000), (9500000000000000000000/41701318932010425329733), 3⟩],
   (123515231021810971/202537002592500000)⟩

theorem checked1 : input1.check 16 strip369Cell1 strip369Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip369Box0.domain 16)
  | 0 => some ⟨strip369Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip369Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip369Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip369
