module

public import Step15.CountPlacement.Strip261

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip261

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input32 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (87/280), (131/420), (-1/4), (-513553541/2500000000), (17942415449/10000000000), (156250000000000000000/3924903380050436043267), 2⟩],
   [⟨5, (87/280), (131/420), 0, (141735591/2500000000), (17942415449/10000000000), (78125000000000000000/436100375561159560363), 2⟩],
   (10612070000000/15541280778489)⟩

theorem checked32 : input32.check 15 strip261Cell32 strip261Box5.domain := by decide +kernel

def input33 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (87/280), (131/420), 0, (141735591/2500000000), (17942415449/10000000000), (78125000000000000000/436100375561159560363), 2⟩],
   [⟨5, (87/280), (131/420), (1/4), (1559956481/5000000000), (17942415449/10000000000), (1250000000000000000000/3924903380050436043267), 3⟩],
   (6143830000000/5180426926163)⟩

theorem checked33 : input33.check 15 strip261Cell33 strip261Box5.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(19/32),
   [1],
   [⟨6, (87/280), (131/420), (-3/4), (-5839663567/10000000000), (17942415449/10000000000), (1250000000000000000000/3924903380050436043267), 3⟩],
   [⟨6, (87/280), (131/420), (-1/2), (-645715969/2500000000), (17942415449/10000000000), (1796875000000000000000/3924903380050436043267), 3⟩],
   (29468834892831848731/19426600973111250000)⟩

theorem checked34 : input34.check 15 strip261Cell34 strip261Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip261Box5.domain 15)
  | 32 => some ⟨strip261Cell32, input32.certify checked32⟩
  | 33 => some ⟨strip261Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip261Cell34, input34.certify checked34⟩
  | _ => none

theorem covers5 : strip261Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip261
