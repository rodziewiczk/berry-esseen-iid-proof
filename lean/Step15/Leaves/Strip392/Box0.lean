module

public import Step15.CountPlacement.Strip392

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip392

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (7/15), (131/280), (-1/2), (-5065806741/10000000000), (19324861063/10000000000), (-3625000000000000000000/13527402741428816070383), 2⟩],
   [⟨7, (7/15), (157/336), 0, 0, (9661681087/5000000000), (-625000000000000000000/135263535204183568282891), 2⟩, ⟨7, (157/336), (131/280), 0, 0, (19324861063/10000000000), (-125000000000000000000/13527402741428816070383), 2⟩],
   0⟩

theorem checked0 : input0.check 15 strip392Cell0 strip392Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (7/15), (157/336), 0, 0, (9661681087/5000000000), (-625000000000000000000/135263535204183568282891), 2⟩, ⟨7, (157/336), (131/280), 0, 0, (19324861063/10000000000), (-125000000000000000000/13527402741428816070383), 2⟩],
   [⟨7, (7/15), (131/280), (1/2), (2494516059/5000000000), (19324861063/10000000000), (117187500000000000000/469701484171645735177), 3⟩],
   (811575159910981101/1596440484800000000)⟩

theorem checked1 : input1.check 15 strip392Cell1 strip392Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip392Box0.domain 15)
  | 0 => some ⟨strip392Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip392Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip392Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip392
