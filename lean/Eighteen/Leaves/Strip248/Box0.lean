module

public import Eighteen.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip248

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [1],
   [⟨5, (31/105), (83/280), (-3/4), (-1740900497/2500000000), (4843846691/2500000000), (-9500000000000000000000/16953463417340029251231), 3⟩],
   [⟨5, (31/105), (83/280), (-1/2), (-4722310007/10000000000), (4843846691/2500000000), (-812500000000000000000/1883718157482225472359), 3⟩],
   (-23668726109405049898524339445339117320627/16792063096530769987040000000000000000000)⟩

theorem checked0 : input0.check 18 strip248Cell0 strip248Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [1],
   [⟨5, (31/105), (83/280), (-1/2), (-4722310007/10000000000), (4843846691/2500000000), (-812500000000000000000/1883718157482225472359), 3⟩],
   [⟨5, (31/105), (83/280), (-3/8), (-1775815501/5000000000), (4843846691/2500000000), (-6218750000000000000000/16953463417340029251231), 3⟩],
   (-126125129792074218750/104950394353317312419)⟩

theorem checked1 : input1.check 18 strip248Cell1 strip248Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (31/105), (83/280), (-3/8), (-1775815501/5000000000), (4843846691/2500000000), (-6218750000000000000000/16953463417340029251231), 3⟩],
   [⟨5, (31/105), (83/280), (-1/4), (-2352927447/10000000000), (4843846691/2500000000), (-5125000000000000000000/16953463417340029251231), 2⟩],
   (-106191234230853515625/104950394353317312419)⟩

theorem checked2 : input2.check 18 strip248Cell2 strip248Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (31/105), (83/280), (-1/4), (-2352927447/10000000000), (4843846691/2500000000), (-5125000000000000000000/16953463417340029251231), 2⟩],
   [⟨5, (31/105), (83/280), 0, (55180789/5000000000), (4843846691/2500000000), (-2937500000000000000000/16953463417340029251231), 2⟩],
   (-13304567907893033378724663/20990078870663462483800000)⟩

theorem checked3 : input3.check 18 strip248Cell3 strip248Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip248Box0.domain 18)
  | 0 => some ⟨strip248Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip248Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip248Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip248Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip248Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip248
