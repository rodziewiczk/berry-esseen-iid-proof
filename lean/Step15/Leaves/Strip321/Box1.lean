module

public import Step15.CountPlacement.Strip321

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip321

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(67/64),
   [0],
   [⟨5, (107/280), (23/60), (1/4), (634798637/2500000000), (75321533/40000000), (-312500000000000000000/1176898952964255956621), 2⟩],
   [⟨5, (107/280), (23/60), (1/2), (2577206643/5000000000), (75321533/40000000), (-156250000000000000000/1176898952964255956621), 2⟩],
   (-814104387469035897901187113790303751/2158728303772140198280000000000000000)⟩

theorem checked1 : input1.check 15 strip321Cell1 strip321Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (107/280), (23/60), (-1/2), (-312483587/625000000), (75321533/40000000), (-156250000000000000000/1176898952964255956621), 2⟩],
   [⟨6, (107/280), (23/60), 0, (5129903/312500000), (75321533/40000000), (78125000000000000000/588449476603310644881), 2⟩],
   (39245781040454811277/112433777674306250000)⟩

theorem checked2 : input2.check 15 strip321Cell2 strip321Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip321Box1.domain 15)
  | 1 => some ⟨strip321Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip321Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip321Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip321
