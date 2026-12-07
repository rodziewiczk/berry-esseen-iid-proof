module

public import Step16.CountPlacement.Strip242

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip242

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (121/420), (81/280), (-1/2), (-2176964501/5000000000), (9068615987/5000000000), (-19750000000/31740155951), 3⟩],
   [⟨4, (121/420), (81/280), 0, (253926843/10000000000), (9068615987/5000000000), (-11000000000/31740155951), 3⟩],
   (-698027834329509199655568761827028839/636597765309407269448437500000000000)⟩

theorem checked0 : input0.check 16 strip242Cell0 strip242Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (121/420), (81/280), 0, (253926843/10000000000), (9068615987/5000000000), (-11000000000/31740155951), 3⟩],
   [⟨4, (121/420), (81/280), (1/8), (1486296093/10000000000), (9068615987/5000000000), (-8812500000/31740155951), 2⟩],
   (-3041704732000000000/3367128676016699607)⟩

theorem checked1 : input1.check 16 strip242Cell1 strip242Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (121/420), (81/280), (1/8), (1486296093/10000000000), (9068615987/5000000000), (-8812500000/31740155951), 2⟩],
   [⟨4, (121/420), (81/280), (3/16), (527937197/2500000000), (9068615987/5000000000), (-7718750000/31740155951), 2⟩],
   (-327926181118796875000/407422569798020652447)⟩

theorem checked2 : input2.check 16 strip242Cell2 strip242Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (121/420), (81/280), (-13/16), (-7825713197/10000000000), (9068615987/5000000000), (-7718750000/31740155951), 2⟩],
   [⟨5, (121/420), (81/280), (-3/4), (-897039933/1250000000), (9068615987/5000000000), (-125000000/598870867), 2⟩],
   (-21690441458453125000/31340197676770819419)⟩

theorem checked3 : input3.check 16 strip242Cell3 strip242Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (121/420), (81/280), (-3/4), (-897039933/1250000000), (9068615987/5000000000), (-125000000/598870867), 2⟩],
   [⟨5, (121/420), (81/280), (-1/2), (-141856829/312500000), (9068615987/5000000000), (-2250000000/31740155951), 2⟩],
   (-1687843146886914711882363/2469227695745579711800000)⟩

theorem checked4 : input4.check 16 strip242Cell4 strip242Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip242Box0.domain 16)
  | 0 => some ⟨strip242Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip242Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip242Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip242Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip242Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip242Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip242
