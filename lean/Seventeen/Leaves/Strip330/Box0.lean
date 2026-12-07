module

public import Seventeen.CountPlacement.Strip330

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip330

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (11/28), (661/1680), 0, 0, (20142018973/10000000000), (-278125000000000000000/813427689109235589081), 2⟩, ⟨6, (661/1680), (331/840), 0, 0, (10073678053/5000000000), (-29350000000000000000000/84618895627899018814197), 2⟩],
   [⟨6, (11/28), (331/840), (1/2), (5046954459/10000000000), (10073678053/5000000000), (-8350000000000000000000/84618895627899018814197), 2⟩],
   (-109421408961760826119368797025377067/386968215960450475527343750000000000)⟩

theorem checked0 : input0.check 17 strip330Cell0 strip330Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (11/28), (331/840), (-1/2), (-201458651/400000000), (10073678053/5000000000), (-8350000000000000000000/84618895627899018814197), 2⟩],
   [⟨7, (11/28), (331/840), 0, (15911839/1250000000), (10073678053/5000000000), (15812500000000000000000/105773619556545731923167), 2⟩],
   (83779500000/152213484511)⟩

theorem checked1 : input1.check 17 strip330Cell1 strip330Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (11/28), (331/840), 0, (15911839/1250000000), (10073678053/5000000000), (15812500000000000000000/105773619556545731923167), 2⟩],
   [⟨7, (11/28), (331/840), (1/2), (5096403259/10000000000), (10073678053/5000000000), (42062500000000000000000/105773619556545731923167), 3⟩],
   (182356520489296700477/228320226766500000000)⟩

theorem checked2 : input2.check 17 strip330Cell2 strip330Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip330Box0.domain 17)
  | 0 => some ⟨strip330Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip330Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip330Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip330Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip330
