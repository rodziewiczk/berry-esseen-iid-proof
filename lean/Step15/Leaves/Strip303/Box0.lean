module

public import Step15.CountPlacement.Strip303

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip303

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (101/280), (38/105), (-1/2), (-1220504799/2500000000), (4652919499/2500000000), (-32500000000000000000000/65140872973808425657353), 3⟩],
   [⟨5, (101/280), (607/1680), 0, 0, (9302518849/5000000000), (-29375000000000000000000/130235263877102329805573), 2⟩, ⟨5, (607/1680), (38/105), 0, 0, (4652919499/2500000000), (-5000000000000000000000/21713624324602808552451), 2⟩],
   (-188638692671401786870273756927722818799/290425812688713387471500000000000000000)⟩

theorem checked0 : input0.check 15 strip303Cell0 strip303Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [(-1/4), (10937/8192)],
   [⟨5, (101/280), (607/1680), 0, 0, (9302518849/5000000000), (-29375000000000000000000/130235263877102329805573), 2⟩, ⟨5, (607/1680), (38/105), 0, 0, (4652919499/2500000000), (-5000000000000000000000/21713624324602808552451), 2⟩],
   [⟨5, (101/280), (38/105), (1/2), (4999598477/10000000000), (4652919499/2500000000), (31250000000000000000/814260912342258583377), 2⟩],
   (-57059596862898542805396861/92936260060388283990880000)⟩

theorem checked1 : input1.check 15 strip303Cell1 strip303Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip303Box0.domain 15)
  | 0 => some ⟨strip303Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip303Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip303Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip303
