module

public import Step15.CountPlacement.Strip247

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip247

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (247/840), (31/105), (-1/2), (-4571411967/10000000000), (1766660249/1000000000), (-1250000000000000000000/2378196488765828650451), 3⟩],
   [⟨4, (247/840), (31/105), 0, (161540511/10000000000), (1766660249/1000000000), (-7500000000000000000000/30916554353955772455863), 2⟩],
   (-1982733425167073011335981708854979860973/2796509016932608097692000000000000000000)⟩

theorem checked0 : input0.check 15 strip247Cell0 strip247Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (247/840), (31/105), 0, (161540511/10000000000), (1766660249/1000000000), (-7500000000000000000000/30916554353955772455863), 2⟩],
   [⟨4, (247/840), (31/105), (1/16), (391418901/5000000000), (1766660249/1000000000), (-156250000000000000000/754062301315994450143), 2⟩],
   (-3738702600927206393615883/5593018033865216195384000)⟩

theorem checked1 : input1.check 15 strip247Cell1 strip247Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (36844054003279/125000000000000), (31/105), (1/16), (893898729/10000000000), (1766660249/1000000000), (-156250000000000000000/754062301315994450143), 2⟩],
   [⟨4, (36844054003279/125000000000000), (31/105), (1/8), (1520650773/10000000000), (1766660249/1000000000), (-5312500000000000000000/30916554353955772455863), 2⟩],
   (-7599117389093674885104985376428121136584057577/11275113133427218136863747759801676707174376000)⟩

theorem checked2 : input2.check 15 strip247Cell2 strip247Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip247Box0.domain 15)
  | 0 => some ⟨strip247Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip247Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip247Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip247Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip247
