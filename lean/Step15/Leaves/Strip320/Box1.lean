module

public import Step15.CountPlacement.Strip320

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip320

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(33/32),
   [0],
   [⟨5, (8/21), (107/280), (1/4), (2528009239/10000000000), (9409629919/5000000000), (-6750000000000000000000/26346963767585540034151), 2⟩],
   [⟨5, (8/21), (107/280), (1/2), (5139989811/10000000000), (9409629919/5000000000), (-3250000000000000000000/26346963767585540034151), 2⟩],
   (-7318091096376718766787917930027703879/21005056490693559232000000000000000000)⟩

theorem checked2 : input2.check 15 strip320Cell2 strip320Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (8/21), (107/280), (-1/2), (-2494254967/5000000000), (9409629919/5000000000), (-3250000000000000000000/26346963767585540034151), 2⟩],
   [⟨6, (8/21), (107/280), 0, (92681493/5000000000), (9409629919/5000000000), (48828125000000000000/343059424127793222339), 2⟩],
   (353114533636635947463/1010091484480000000000)⟩

theorem checked3 : input3.check 15 strip320Cell3 strip320Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip320Box1.domain 15)
  | 2 => some ⟨strip320Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip320Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip320Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip320
