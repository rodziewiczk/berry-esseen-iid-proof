module

public import Step15.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip236

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (59/210), (79/280), (-3/4), (-53617431/78125000), (17430071657/10000000000), (-6250000000000000000000/11091863779136099628991), 3⟩],
   [⟨4, (59/210), (79/280), (-1/2), (-184697933/400000000), (17430071657/10000000000), (-51250000000000000000000/122010501570497095918901), 3⟩],
   (-1114858249417367525559937156017668457/883441061783917757780000000000000000)⟩

theorem checked0 : input0.check 15 strip236Cell0 strip236Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (59/210), (79/280), (-1/2), (-184697933/400000000), (17430071657/10000000000), (-51250000000000000000000/122010501570497095918901), 3⟩],
   [⟨4, (59/210), (79/280), (-3/8), (-3439941757/10000000000), (17430071657/10000000000), (-42500000000000000000000/122010501570497095918901), 2⟩],
   (-4252243021523437500/4015641189926898899)⟩

theorem checked1 : input1.check 15 strip236Cell1 strip236Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (59/210), (79/280), (-3/8), (-3439941757/10000000000), (17430071657/10000000000), (-42500000000000000000000/122010501570497095918901), 2⟩],
   [⟨4, (59/210), (79/280), (-1/4), (-2232662827/10000000000), (17430071657/10000000000), (-33750000000000000000000/122010501570497095918901), 2⟩],
   (-37969532140312500000/44172053089195887889)⟩

theorem checked2 : input2.check 15 strip236Cell2 strip236Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (59/210), (79/280), (-1/4), (-2232662827/10000000000), (17430071657/10000000000), (-33750000000000000000000/122010501570497095918901), 2⟩],
   [⟨4, (59/210), (79/280), 0, (62036581/2500000000), (17430071657/10000000000), (-16250000000000000000000/122010501570497095918901), 2⟩],
   (-1744263959933042162758563/2570010361553215295360000)⟩

theorem checked3 : input3.check 15 strip236Cell3 strip236Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip236Box0.domain 15)
  | 0 => some ⟨strip236Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip236Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip236Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip236Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip236Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip236
