module

public import Step15.CountPlacement.Strip330

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip330

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨5, (11/28), (331/840), 0, (2875071/200000000), (4731286423/2500000000), (-12750000000000000000000/26495203963496052137129), 3⟩],
   [⟨5, (11/28), (331/840), (1/2), (2657697377/5000000000), (4731286423/2500000000), (-5750000000000000000000/26495203963496052137129), 2⟩],
   (-426636299010084715124148782540415879/684591965933723825000000000000000000)⟩

theorem checked0 : input0.check 15 strip330Cell0 strip330Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (11/28), (331/840), (-1/2), (-507117941/1000000000), (4731286423/2500000000), (-5750000000000000000000/26495203963496052137129), 2⟩],
   [⟨6, (11/28), (331/840), 0, (2822117/5000000000), (4731286423/2500000000), (97656250000000000000/2069937810072271082349), 2⟩],
   (-7296974099705012131647/12048818600433539320000)⟩

theorem checked1 : input1.check 15 strip330Cell1 strip330Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip330Box0.domain 15)
  | 0 => some ⟨strip330Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip330Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip330Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip330
