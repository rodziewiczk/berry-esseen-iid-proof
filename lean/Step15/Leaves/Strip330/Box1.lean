module

public import Step15.CountPlacement.Strip330

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip330

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (11/28), (331/840), (-1/2), (-507117941/1000000000), (4731286423/2500000000), (-5750000000000000000000/26495203963496052137129), 2⟩],
   [⟨6, (11/28), (331/840), 0, (2822117/5000000000), (4731286423/2500000000), (97656250000000000000/2069937810072271082349), 2⟩],
   (27926500000/152213484511)⟩

theorem checked2 : input2.check 15 strip330Cell2 strip330Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (11/28), (331/840), 0, (2822117/5000000000), (4731286423/2500000000), (97656250000000000000/2069937810072271082349), 2⟩],
   [⟨6, (11/28), (331/840), (1/4), (317649483/1250000000), (4731286423/2500000000), (371093750000000000000/2069937810072271082349), 2⟩],
   (3312985187143370879/9513342781937500000)⟩

theorem checked3 : input3.check 15 strip330Cell3 strip330Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip330Box1.domain 15)
  | 2 => some ⟨strip330Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip330Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip330Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip330
