module

public import Eighteen.CountPlacement.Strip313

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip313

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (313/840), (209/560), 0, 0, (5129971301/2500000000), (-670000000000000000000/1915189285453387784463), 2⟩, ⟨6, (209/560), (157/420), 0, 0, (20526488611/10000000000), (-17000000000000000000000/47895140086434843563193), 2⟩],
   [⟨6, (313/840), (157/420), (1/2), (1011745447/2000000000), (20526488611/10000000000), (-16000000000000000000000/143685420259304530689579), 2⟩],
   (-55691126942869778614269128229868579359/166320699252224745640703125000000000000)⟩

theorem checked0 : input0.check 18 strip313Cell0 strip313Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (313/840), (157/420), (-1/2), (-5031510977/10000000000), (20526488611/10000000000), (-16000000000000000000000/143685420259304530689579), 2⟩],
   [⟨7, (313/840), (157/420), 0, (120773617/10000000000), (20526488611/10000000000), (59375000000000000000/449016938403240257743), 2⟩],
   (206097570000000/398770614318079)⟩

theorem checked1 : input1.check 18 strip313Cell1 strip313Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (313/840), (157/420), 0, (120773617/10000000000), (20526488611/10000000000), (59375000000000000000/449016938403240257743), 2⟩],
   [⟨7, (313/840), (157/420), (1/2), (2551773331/5000000000), (20526488611/10000000000), (168750000000000000000/449016938403240257743), 3⟩],
   (217107780008183382087/249231633948799375000)⟩

theorem checked2 : input2.check 18 strip313Cell2 strip313Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip313Box0.domain 18)
  | 0 => some ⟨strip313Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip313Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip313Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip313Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip313
