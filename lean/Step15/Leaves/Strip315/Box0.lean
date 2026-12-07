module

public import Step15.CountPlacement.Strip315

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip315

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (3/8), (79/210), (-1/2), (-2367222923/5000000000), (4690461083/2500000000), (-5000000000000000000000/8208306895026353317489), 3⟩],
   [⟨5, (3/8), (631/1680), 0, 0, (18755937269/10000000000), (-312500000000000000000/924588456727084334591), 2⟩, ⟨5, (631/1680), (79/210), 0, 0, (4690461083/2500000000), (-2812500000000000000000/8208306895026353317489), 2⟩],
   (-447250401440846719075317108652557/450040860394754375000000000000000)⟩

theorem checked0 : input0.check 15 strip315Cell0 strip315Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (3/8), (631/1680), 0, 0, (18755937269/10000000000), (-312500000000000000000/924588456727084334591), 2⟩, ⟨5, (631/1680), (79/210), 0, 0, (4690461083/2500000000), (-2812500000000000000000/8208306895026353317489), 2⟩],
   [⟨5, (3/8), (79/210), (1/2), (158692261/312500000), (4690461083/2500000000), (-625000000000000000000/8208306895026353317489), 2⟩],
   (-2126482418866795538457/3600326883158035000000)⟩

theorem checked1 : input1.check 15 strip315Cell1 strip315Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip315Box0.domain 15)
  | 0 => some ⟨strip315Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip315Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip315Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip315
