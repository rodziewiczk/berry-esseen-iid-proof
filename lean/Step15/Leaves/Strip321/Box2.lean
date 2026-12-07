module

public import Step15.CountPlacement.Strip321

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip321

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(67/64),
   [0],
   [⟨5, (107/280), (23/60), (1/4), (634798637/2500000000), (75321533/40000000), (-312500000000000000000/1176898952964255956621), 2⟩],
   [⟨5, (107/280), (23/60), (1/2), (2577206643/5000000000), (75321533/40000000), (-156250000000000000000/1176898952964255956621), 2⟩],
   (-105802329888712296331447637436604083/286720030863230073340000000000000000)⟩

theorem checked3 : input3.check 15 strip321Cell3 strip321Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨6, (107/280), (23/60), (-1/2), (-312483587/625000000), (75321533/40000000), (-156250000000000000000/1176898952964255956621), 2⟩],
   [⟨6, (107/280), (23/60), 0, (5129903/312500000), (75321533/40000000), (78125000000000000000/588449476603310644881), 2⟩],
   (3952742670709157017/11243377767430625000)⟩

theorem checked4 : input4.check 15 strip321Cell4 strip321Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip321Box2.domain 15)
  | 3 => some ⟨strip321Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip321Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip321Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip321
