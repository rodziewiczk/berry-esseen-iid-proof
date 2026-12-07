module

public import Seventeen.CountPlacement.Strip336

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip336

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (2/5), (673/1680), 0, 0, (808160161/400000000), (-21265625000000000000000/53035510560854725808751), 2⟩, ⟨6, (673/1680), (337/840), 0, 0, (10104483567/5000000000), (-6890000000000000000000/16975532391922089103503), 2⟩],
   [⟨6, (2/5), (337/840), (1/2), (5140297297/10000000000), (10104483567/5000000000), (-2690000000000000000000/16975532391922089103503), 2⟩],
   (-53026082962630138147972830731692613/111900169274939595000000000000000000)⟩

theorem checked0 : input0.check 17 strip336Cell0 strip336Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (2/5), (337/840), (-1/2), (-254667629/500000000), (10104483567/5000000000), (-2690000000000000000000/16975532391922089103503), 2⟩],
   [⟨7, (2/5), (337/840), 0, (3394417/2500000000), (10104483567/5000000000), (4718750000000000000000/53048538735592546876191), 2⟩],
   (997375000/2939387691)⟩

theorem checked1 : input1.check 17 strip336Cell1 strip336Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (2/5), (337/840), 0, (3394417/2500000000), (10104483567/5000000000), (4718750000000000000000/53048538735592546876191), 2⟩],
   [⟨7, (2/5), (337/840), (1/2), (1251303369/2500000000), (10104483567/5000000000), (17843750000000000000000/53048538735592546876191), 3⟩],
   (599714193532815009/783836717600000000)⟩

theorem checked2 : input2.check 17 strip336Cell2 strip336Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip336Box0.domain 17)
  | 0 => some ⟨strip336Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip336Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip336Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip336Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip336
