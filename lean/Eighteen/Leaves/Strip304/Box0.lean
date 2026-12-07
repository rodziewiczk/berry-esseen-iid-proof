module

public import Eighteen.CountPlacement.Strip304

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip304

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨6, (38/105), (61/168), (-1/2), (-4889432613/10000000000), (1275157397/625000000), (-2500000000000000000000/4924745808767837025561), 3⟩],
   [⟨6, (38/105), (29/80), 0, 0, (10197655981/5000000000), (-175000000000000000000/679843731937205854149), 2⟩, ⟨6, (29/80), (61/168), 0, 0, (1275157397/625000000), (-12500000000000000000000/47605876151422424580423), 2⟩],
   (-22985655845583409537006385633219158359/27431296800224410960000000000000000000)⟩

theorem checked0 : input0.check 18 strip304Cell0 strip304Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [(-1/4), (5411/4096)],
   [⟨6, (38/105), (29/80), 0, 0, (10197655981/5000000000), (-175000000000000000000/679843731937205854149), 2⟩, ⟨6, (29/80), (61/168), 0, 0, (1275157397/625000000), (-12500000000000000000000/47605876151422424580423), 2⟩],
   [⟨6, (38/105), (61/168), (1/2), (4972028623/10000000000), (1275157397/625000000), (-2500000000000000000000/142817628454267273741269), 2⟩],
   (-8171984617187500/342891210002805137)⟩

theorem checked1 : input1.check 18 strip304Cell1 strip304Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (38/105), (61/168), (-1/2), (-4886224947/10000000000), (1275157397/625000000), (-2500000000000000000000/142817628454267273741269), 2⟩],
   [⟨7, (38/105), (61/168), 0, (180915407/5000000000), (1275157397/625000000), (203125000000000000000/892610178024996381181), 3⟩],
   (296719062500/339856671009)⟩

theorem checked2 : input2.check 18 strip304Cell2 strip304Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (38/105), (61/168), 0, (180915407/5000000000), (1275157397/625000000), (203125000000000000000/892610178024996381181), 3⟩],
   [⟨7, (38/105), (61/168), (1/2), (1063061603/2000000000), (1275157397/625000000), (421875000000000000000/892610178024996381181), 3⟩],
   (16796206757550918537/18125689120480000000)⟩

theorem checked3 : input3.check 18 strip304Cell3 strip304Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip304Box0.domain 18)
  | 0 => some ⟨strip304Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip304Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip304Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip304Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip304Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip304
