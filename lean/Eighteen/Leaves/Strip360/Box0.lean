module

public import Eighteen.CountPlacement.Strip360

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip360

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (3/7), (103/240), 0, 0, (1049962797/500000000), (-7250000000000000000000/20999255937105265595829), 2⟩, ⟨7, (103/240), (361/840), 0, 0, (525071363/250000000), (-12875000000000000000000/36754995401665791463143), 2⟩],
   [⟨7, (3/7), (361/840), (1/2), (1011417607/2000000000), (525071363/250000000), (-1375000000000000000000/12251665133888597154381), 2⟩],
   (-1194460264495766397128522014948337/3539548953548674218750000000000000)⟩

theorem checked0 : input0.check 18 strip360Cell0 strip360Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (3/7), (361/840), (-1/2), (-5096157057/10000000000), (525071363/250000000), (-1375000000000000000000/12251665133888597154381), 2⟩],
   [⟨8, (3/7), (361/840), 0, (46287/16000000), (525071363/250000000), (46250000000000000000/367549954090990759011), 2⟩],
   (6981625000/14846149779)⟩

theorem checked1 : input1.check 18 strip360Cell1 strip360Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (3/7), (361/840), 0, (46287/16000000), (525071363/250000000), (46250000000000000000/367549954090990759011), 2⟩],
   [⟨8, (3/7), (361/840), (1/2), (99937219/200000000), (525071363/250000000), (133750000000000000000/367549954090990759011), 3⟩],
   (18690220111099616737/29692299558000000000)⟩

theorem checked2 : input2.check 18 strip360Cell2 strip360Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip360Box0.domain 18)
  | 0 => some ⟨strip360Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip360Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip360Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip360Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip360
