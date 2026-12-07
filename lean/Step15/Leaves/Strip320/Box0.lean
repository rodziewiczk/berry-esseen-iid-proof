module

public import Step15.CountPlacement.Strip320

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip320

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨5, (8/21), (107/280), (-1/2), (-1162176427/2500000000), (9409629919/5000000000), (-17250000000000000000000/26346963767585540034151), 4⟩],
   [⟨5, (8/21), (107/280), 0, (3302337/10000000000), (9409629919/5000000000), (-10250000000000000000000/26346963767585540034151), 3⟩],
   (-2780035045910188867028998532539317779/2549690779555363470000000000000000000)⟩

theorem checked0 : input0.check 15 strip320Cell0 strip320Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [(-1/4), (5319/4096)],
   [⟨5, (8/21), (107/280), 0, (3302337/10000000000), (9409629919/5000000000), (-10250000000000000000000/26346963767585540034151), 3⟩],
   [⟨5, (8/21), (107/280), (1/2), (5139989811/10000000000), (9409629919/5000000000), (-3250000000000000000000/26346963767585540034151), 2⟩],
   (-185884935435889906469197/326360419783086524160000)⟩

theorem checked1 : input1.check 15 strip320Cell1 strip320Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip320Box0.domain 15)
  | 0 => some ⟨strip320Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip320Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip320Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip320
