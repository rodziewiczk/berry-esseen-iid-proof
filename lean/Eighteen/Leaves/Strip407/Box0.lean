module

public import Eighteen.CountPlacement.Strip407

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip407

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨8, (407/840), (17/35), 0, (991997/1250000000), (10602271609/5000000000), (-52000000000000000000000/148431802521921170155911), 3⟩],
   [⟨8, (407/840), (17/35), (1/2), (324824093/625000000), (10602271609/5000000000), (-17000000000000000000000/148431802521921170155911), 2⟩],
   (-393803575977445063785978395580571127/1123688397641771454625000000000000000)⟩

theorem checked0 : input0.check 18 strip407Cell0 strip407Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨9, (407/840), (17/35), (-1/2), (-5023726819/10000000000), (10602271609/5000000000), (-17000000000000000000000/148431802521921170155911), 2⟩],
   [⟨9, (407/840), (17/35), 0, (80220933/10000000000), (10602271609/5000000000), (1562500000000000000/12884705082608909781), 2⟩],
   (20699070462102286737/50041636566450625000)⟩

theorem checked1 : input1.check 18 strip407Cell1 strip407Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨9, (242810247108943/500000000000000), (17/35), 0, (13588567/500000000), (10602271609/5000000000), (1562500000000000000/12884705082608909781), 2⟩],
   [⟨9, (242810247108943/500000000000000), (17/35), (1/2), (326641637/625000000), (10602271609/5000000000), (41406250000000000000/115962345743480188029), 3⟩],
   (4302527873830785225000000000000000000/10403746201624471956078531963037532479)⟩

theorem checked2 : input2.check 18 strip407Cell2 strip407Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip407Box0.domain 18)
  | 0 => some ⟨strip407Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip407Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip407Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip407Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip407
