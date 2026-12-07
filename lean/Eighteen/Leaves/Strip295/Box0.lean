module

public import Eighteen.CountPlacement.Strip295

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip295

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨6, (59/168), (37/105), (-1/2), (-4972397191/10000000000), (2533449693/1250000000), (-59000000000000000000000/141873182781041901131649), 3⟩],
   [⟨6, (59/168), (197/560), 0, 0, (2532472069/1250000000), (-968750000000000000000/5909101493820055613901), 2⟩, ⟨6, (197/560), (37/105), 0, 0, (2533449693/1250000000), (-8000000000000000000000/47291060927013967043883), 2⟩],
   (-251161217933479038052498875797/475543347527399804687500000000)⟩

theorem checked0 : input0.check 18 strip295Cell0 strip295Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨6, (59/168), (197/560), 0, 0, (2532472069/1250000000), (-968750000000000000000/5909101493820055613901), 2⟩, ⟨6, (197/560), (37/105), 0, 0, (2533449693/1250000000), (-8000000000000000000000/47291060927013967043883), 2⟩],
   [⟨6, (59/168), (37/105), (1/4), (2413943367/10000000000), (2533449693/1250000000), (-6500000000000000000000/141873182781041901131649), 2⟩],
   (-2706684680000000/21913037454062583)⟩

theorem checked1 : input1.check 18 strip295Cell1 strip295Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨6, (59/168), (37/105), (1/4), (2413943367/10000000000), (2533449693/1250000000), (-6500000000000000000000/141873182781041901131649), 2⟩],
   [⟨6, (59/168), (37/105), (1/2), (309456963/625000000), (2533449693/1250000000), (6250000000000000000/80609762960666946461), 2⟩],
   (628346250000/1918617935363)⟩

theorem checked2 : input2.check 18 strip295Cell2 strip295Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨7, (59/168), (37/105), (-1/2), (-4664052819/10000000000), (2533449693/1250000000), (6250000000000000000/80609762960666946461), 2⟩],
   [⟨7, (59/168), (37/105), 0, (684322233/10000000000), (2533449693/1250000000), (287500000000000000000/886707392567336411071), 3⟩],
   (37926794052702441369/38372358707260000000)⟩

theorem checked3 : input3.check 18 strip295Cell3 strip295Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip295Box0.domain 18)
  | 0 => some ⟨strip295Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip295Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip295Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip295Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip295Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip295
