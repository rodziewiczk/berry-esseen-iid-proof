module

public import Seventeen.CountPlacement.Strip372

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip372

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨7, (31/70), (1489/3360), 0, 0, (1024093077/500000000), (-1018750000000000000000/3910173566324001858483), 2⟩, ⟨7, (1489/3360), (149/336), 0, 0, (10241631017/5000000000), (-2828125000000000000000/10753712567417128107183), 2⟩, ⟨7, (149/336), (71/160), 0, 0, (20484655081/10000000000), (-5437500000000000000000/20484655078011469945391), 2⟩, ⟨7, (71/160), (373/840), 0, 0, (10243020341/5000000000), (-115250000000000000000000/430206854293477874406717), 2⟩],
   [⟨7, (31/70), (373/840), (1/2), (998513407/2000000000), (10243020341/5000000000), (-10250000000000000000000/430206854293477874406717), 2⟩],
   (-5605059358678321042843392819786339/125190589492460455483000000000000000)⟩

theorem checked0 : input0.check 17 strip372Cell0 strip372Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨8, (31/70), (373/840), (-1/2), (-995044571/2000000000), (10243020341/5000000000), (-10250000000000000000000/430206854293477874406717), 2⟩],
   [⟨8, (31/70), (373/840), 0, (6883479/312500000), (10243020341/5000000000), (23687500000000000000000/107551713595041858258249), 3⟩],
   (299515787469364431/513281426780000000)⟩

theorem checked1 : input1.check 17 strip372Cell1 strip372Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip372Box0.domain 17)
  | 0 => some ⟨strip372Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip372Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip372Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip372
