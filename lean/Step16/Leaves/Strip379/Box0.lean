module

public import Step16.CountPlacement.Strip379

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip379

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (379/840), (19/42), (-1/2), (-127017191/250000000), (19909090439/10000000000), (-38750000000/104522724789), 3⟩],
   [⟨7, (379/840), (1517/3360), 0, 0, (3981128243/2000000000), (-11750000000/104504616363), 2⟩, ⟨7, (1517/3360), (253/560), 0, 0, (9953399071/5000000000), (-800000000/6967379349), 2⟩, ⟨7, (253/560), (217/480), 0, 0, (19907947883/10000000000), (-175000000/1493096091), 2⟩, ⟨7, (217/480), (19/42), 0, 0, (19909090439/10000000000), (-12500000000/104522724789), 2⟩],
   (-20089946834361859153342101759217791/58690516266025903964111328125000000)⟩

theorem checked0 : input0.check 16 strip379Cell0 strip379Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (379/840), (1517/3360), 0, 0, (3981128243/2000000000), (-11750000000/104504616363), 2⟩, ⟨7, (1517/3360), (253/560), 0, 0, (9953399071/5000000000), (-800000000/6967379349), 2⟩, ⟨7, (253/560), (217/480), 0, 0, (19907947883/10000000000), (-175000000/1493096091), 2⟩, ⟨7, (217/480), (19/42), 0, 0, (19909090439/10000000000), (-12500000000/104522724789), 2⟩],
   [⟨7, (379/840), (19/42), (1/2), (2468566613/5000000000), (19909090439/10000000000), (5500000000000000000000/41809089924010452272481), 2⟩],
   (28245660000000/62101613102429)⟩

theorem checked1 : input1.check 16 strip379Cell1 strip379Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨8, (379/840), (19/42), (-1/2), (-932386553/2000000000), (19909090439/10000000000), (5500000000000000000000/41809089924010452272481), 2⟩],
   [⟨8, (379/840), (19/42), 0, (162886957/2500000000), (19909090439/10000000000), (16000000000000000000000/41809089924010452272481), 3⟩],
   (543941565283540179/970337704725453125)⟩

theorem checked2 : input2.check 16 strip379Cell2 strip379Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip379Box0.domain 16)
  | 0 => some ⟨strip379Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip379Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip379Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip379Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip379
