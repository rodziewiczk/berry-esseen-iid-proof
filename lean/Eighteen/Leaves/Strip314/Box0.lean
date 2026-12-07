module

public import Eighteen.CountPlacement.Strip314

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip314

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (157/420), (629/1680), 0, 0, (4106611767/2000000000), (-287500000000000000000/798507843543084888003), 2⟩, ⟨6, (629/1680), (3/8), 0, 0, (20539595907/10000000000), (-1250000000000000000000/3423265983870172384443), 2⟩],
   [⟨6, (157/420), (3/8), (1/2), (1014480413/2000000000), (20539595907/10000000000), (-1250000000000000000000/10269797951610517153329), 2⟩],
   (-3127498255840804281577274930486133/8471209233089902489750000000000000)⟩

theorem checked0 : input0.check 18 strip314Cell0 strip314Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (157/420), (3/8), (-1/2), (-5043369319/10000000000), (20539595907/10000000000), (-1250000000000000000000/10269797951610517153329), 2⟩],
   [⟨7, (157/420), (3/8), 0, (49288409/5000000000), (20539595907/10000000000), (31250000000000000000/256744948843356452787), 2⟩],
   (95508630000000/199771628954033)⟩

theorem checked1 : input1.check 18 strip314Cell1 strip314Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (157/420), (3/8), 0, (49288409/5000000000), (20539595907/10000000000), (31250000000000000000/256744948843356452787), 2⟩],
   [⟨7, (157/420), (3/8), (1/2), (2542324173/5000000000), (20539595907/10000000000), (31250000000000000000/85581649614452150929), 3⟩],
   (1728022789822826944377/1997716289540330000000)⟩

theorem checked2 : input2.check 18 strip314Cell2 strip314Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip314Box0.domain 18)
  | 0 => some ⟨strip314Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip314Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip314Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip314Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip314
