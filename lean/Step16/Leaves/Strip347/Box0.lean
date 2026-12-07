module

public import Step16.CountPlacement.Strip347

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip347

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨6, (347/840), (463/1120), 0, 0, (19697683227/10000000000), (-5375000000/17235472821), 2⟩, ⟨6, (463/1120), (139/336), 0, 0, (9849886621/5000000000), (-3250000000/10342380951), 2⟩, ⟨6, (139/336), (1391/3360), 0, 0, (9850927921/5000000000), (-818750000/2585868579), 2⟩, ⟨6, (1391/3360), (29/70), 0, 0, (19703931029/10000000000), (-11000000000/34481879299), 2⟩],
   [⟨6, (347/840), (29/70), (1/2), (5029015741/10000000000), (19703931029/10000000000), (-2250000000/34481879299), 2⟩],
   (-54915838703015312135616668781224120519/320995657099996242880781250000000000000)⟩

theorem checked0 : input0.check 16 strip347Cell0 strip347Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (347/840), (29/70), (-1/2), (-312407541/625000000), (19703931029/10000000000), (-2250000000/34481879299), 2⟩],
   [⟨7, (347/840), (29/70), 0, (3891531/200000000), (19703931029/10000000000), (13000000000000000000000/68963758612017240939653), 2⟩],
   (1431233125000/2193583044937)⟩

theorem checked1 : input1.check 16 strip347Cell1 strip347Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (347/840), (29/70), 0, (3891531/200000000), (19703931029/10000000000), (13000000000000000000000/68963758612017240939653), 2⟩],
   [⟨7, (347/840), (29/70), (1/2), (5137477643/10000000000), (19703931029/10000000000), (30500000000000000000000/68963758612017240939653), 3⟩],
   (7958815903706266179/10967915224685000000)⟩

theorem checked2 : input2.check 16 strip347Cell2 strip347Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip347Box0.domain 16)
  | 0 => some ⟨strip347Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip347Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip347Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip347Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip347
