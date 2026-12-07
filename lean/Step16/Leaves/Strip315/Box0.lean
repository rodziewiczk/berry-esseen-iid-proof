module

public import Step16.CountPlacement.Strip315

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip315

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [(-1/8), (12271/8192)],
   [⟨5, (3/8), (79/210), 0, (268907887/10000000000), (3875429901/2000000000), (-3343750000/6358127181), 3⟩],
   [⟨5, (3/8), (79/210), (1/2), (1084838223/2000000000), (3875429901/2000000000), (-1703125000/6358127181), 2⟩],
   (-51291237602994461217853286769412551/65452024474339615625000000000000000)⟩

theorem checked0 : input0.check 16 strip315Cell0 strip315Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (3/8), (79/210), (-1/2), (-79205659/156250000), (3875429901/2000000000), (-1703125000/6358127181), 2⟩],
   [⟨6, (3/8), (631/1680), 0, 0, (4842762179/2500000000), (-250000000/50849002869), 2⟩, ⟨6, (631/1680), (79/210), 0, 0, (3875429901/2000000000), (-62500000/6358127181), 2⟩],
   0⟩

theorem checked1 : input1.check 16 strip315Cell1 strip315Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (3/8), (631/1680), 0, 0, (4842762179/2500000000), (-250000000/50849002869), 2⟩, ⟨6, (631/1680), (79/210), 0, 0, (3875429901/2000000000), (-62500000/6358127181), 2⟩],
   [⟨6, (3/8), (79/210), (1/2), (2491972801/5000000000), (3875429901/2000000000), (101000000000000000000000/406920139668101730034917), 3⟩],
   (29502876013927109/90773047162500000)⟩

theorem checked2 : input2.check 16 strip315Cell2 strip315Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip315Box0.domain 16)
  | 0 => some ⟨strip315Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip315Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip315Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip315Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip315
