module

public import Step16.CountPlacement.Strip263

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip263

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨5, (263/840), (502036524793943/1600000000000000), (-7/8), (-2079033473/2500000000), (3712202067/2000000000), (-89536524793943/185610103320000), 3⟩],
   [⟨5, (263/840), (502036524793943/1600000000000000), (-3/4), (-7165533381/10000000000), (3712202067/2000000000), (-25678841597981/61870034440000), 3⟩],
   (-30857765807978173514427576250223176352000000/23925636630898977871216139903194517385080787)⟩

theorem checked0 : input0.check 16 strip263Cell0 strip263Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (263/840), (11/35), (-3/4), (-3622974367/5000000000), (232115383/125000000), (-13625000000/32496153613), 3⟩],
   [⟨5, (263/840), (11/35), (-1/2), (-4856004043/10000000000), (232115383/125000000), (-9250000000/32496153613), 2⟩],
   (-138113289772797293270051090448319622291/159831137498233691084725000000000000000)⟩

theorem checked1 : input1.check 16 strip263Cell1 strip263Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (263/840), (11/35), (-1/2), (-4856004043/10000000000), (232115383/125000000), (-9250000000/32496153613), 2⟩],
   [⟨5, (263/840), (11/35), 0, (40224969/2500000000), (232115383/125000000), (-500000000/32496153613), 2⟩],
   (-1013377607136198828246261/1598311374982336910847250)⟩

theorem checked2 : input2.check 16 strip263Cell2 strip263Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip263Box0.domain 16)
  | 0 => some ⟨strip263Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip263Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip263Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip263Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip263
