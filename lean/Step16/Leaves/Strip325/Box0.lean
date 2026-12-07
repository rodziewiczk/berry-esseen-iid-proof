module

public import Step16.CountPlacement.Strip325

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip325

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (65/168), (163/420), (-1/2), (-5069928379/10000000000), (779706323/400000000), (-18625000000/51168227439), 3⟩],
   [⟨6, (65/168), (1301/3360), 0, 0, (19484422379/10000000000), (-5125000000/51146608737), 2⟩, ⟨6, (1301/3360), (31/80), 0, 0, (1948717527/1000000000), (-500000000/4871793817), 2⟩, ⟨6, (31/80), (1303/3360), 0, 0, (19489920501/10000000000), (-86000000/818576661), 2⟩, ⟨6, (1303/3360), (163/420), 0, 0, (779706323/400000000), (-5500000000/51168227439), 2⟩],
   (-753828913501014389862809804348511/2533878017178370697656250000000000)⟩

theorem checked0 : input0.check 16 strip325Cell0 strip325Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (65/168), (1301/3360), 0, 0, (19484422379/10000000000), (-5125000000/51146608737), 2⟩, ⟨6, (1301/3360), (31/80), 0, 0, (1948717527/1000000000), (-500000000/4871793817), 2⟩, ⟨6, (31/80), (1303/3360), 0, 0, (19489920501/10000000000), (-86000000/818576661), 2⟩, ⟨6, (1303/3360), (163/420), 0, 0, (779706323/400000000), (-5500000000/51168227439), 2⟩],
   [⟨6, (65/168), (163/420), (1/2), (4921696601/10000000000), (779706323/400000000), (61000000000000000000000/409345819596102336454899), 2⟩],
   (53618880000/100330558373)⟩

theorem checked1 : input1.check 16 strip325Cell1 strip325Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (65/168), (163/420), (-1/2), (-4540702693/10000000000), (779706323/400000000), (61000000000000000000000/409345819596102336454899), 2⟩],
   [⟨7, (65/168), (163/420), 0, (34440933/400000000), (779706323/400000000), (166000000000000000000000/409345819596102336454899), 3⟩],
   (35843797310883001209/40759289339031250000)⟩

theorem checked2 : input2.check 16 strip325Cell2 strip325Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip325Box0.domain 16)
  | 0 => some ⟨strip325Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip325Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip325Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip325Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip325
