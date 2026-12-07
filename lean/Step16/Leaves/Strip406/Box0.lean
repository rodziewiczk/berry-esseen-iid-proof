module

public import Step16.CountPlacement.Strip406

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip406

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨7, (29/60), (407/840), 0, (53319559/10000000000), (9995208603/5000000000), (-39500000000/104949690321), 3⟩],
   [⟨7, (29/60), (407/840), (1/2), (5268111993/10000000000), (9995208603/5000000000), (-13250000000/104949690321), 2⟩],
   (-2336263344939779289055315465970662017/6346050740194717097800000000000000000)⟩

theorem checked0 : input0.check 16 strip406Cell0 strip406Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨8, (29/60), (407/840), (-1/2), (-499428439/1000000000), (9995208603/5000000000), (-13250000000/104949690321), 2⟩],
   [⟨8, (29/60), (407/840), 0, (14843553/1250000000), (9995208603/5000000000), (26000000000000000000000/209899380684052474845171), 2⟩],
   (38299200000/89850041671)⟩

theorem checked1 : input1.check 16 strip406Cell1 strip406Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨8, (29/60), (407/840), 0, (14843553/1250000000), (9995208603/5000000000), (26000000000000000000000/209899380684052474845171), 2⟩],
   [⟨8, (29/60), (407/840), (1/2), (5070664443/10000000000), (9995208603/5000000000), (78500000000000000000000/209899380684052474845171), 3⟩],
   (3720338812750707/8639427083750000)⟩

theorem checked2 : input2.check 16 strip406Cell2 strip406Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip406Box0.domain 16)
  | 0 => some ⟨strip406Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip406Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip406Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip406Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip406
