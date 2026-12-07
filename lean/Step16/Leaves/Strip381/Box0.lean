module

public import Step16.CountPlacement.Strip381

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip381

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (127/280), (191/420), (-1/2), (-633382567/1250000000), (19917972377/10000000000), (-20375000000/52284677487), 3⟩],
   [⟨7, (127/280), (305/672), 0, 0, (311167117/156250000), (-13750000000/104552151291), 2⟩, ⟨7, (305/672), (109/240), 0, 0, (19915794961/10000000000), (-100000000/746842311), 2⟩, ⟨7, (109/240), (509/1120), 0, 0, (2489610907/1250000000), (-4750000000/34854552691), 2⟩, ⟨7, (509/1120), (191/420), 0, 0, (19917972377/10000000000), (-7250000000/52284677487), 2⟩],
   (-652915865803817087648521835619995397/1624177094716150706562500000000000000)⟩

theorem checked0 : input0.check 16 strip381Cell0 strip381Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (127/280), (305/672), 0, 0, (311167117/156250000), (-13750000000/104552151291), 2⟩, ⟨7, (305/672), (109/240), 0, 0, (19915794961/10000000000), (-100000000/746842311), 2⟩, ⟨7, (109/240), (509/1120), 0, 0, (2489610907/1250000000), (-4750000000/34854552691), 2⟩, ⟨7, (509/1120), (191/420), 0, 0, (19917972377/10000000000), (-7250000000/52284677487), 2⟩],
   [⟨7, (127/280), (191/420), (1/2), (4946060167/10000000000), (19917972377/10000000000), (9400000000000000000000/83655483996020913870999), 2⟩],
   (2234120000000/5690308009887)⟩

theorem checked1 : input1.check 16 strip381Cell1 strip381Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (127/280), (191/420), (-1/2), (-4703431633/10000000000), (19917972377/10000000000), (9400000000000000000000/83655483996020913870999), 2⟩],
   [⟨8, (127/280), (191/420), 0, (594293153/10000000000), (19917972377/10000000000), (30400000000000000000000/83655483996020913870999), 3⟩],
   (364041537309514547/660759809891250000)⟩

theorem checked2 : input2.check 16 strip381Cell2 strip381Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip381Box0.domain 16)
  | 0 => some ⟨strip381Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip381Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip381Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip381Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip381
