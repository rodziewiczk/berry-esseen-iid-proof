module

public import Step15.CountPlacement.Strip375

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip375

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (25/56), (751/1680), 0, 0, (9627957791/5000000000), (-6171875000000000000000/16848926133104581688347), 2⟩, ⟨6, (751/1680), (47/105), 0, 0, (19258358023/10000000000), (-50000000000000000000000/134808506136804400266891), 2⟩],
   [⟨6, (25/56), (47/105), (1/2), (5163876163/10000000000), (19258358023/10000000000), (-5000000000000000000000/44936168712268133422297), 2⟩],
   (-232657595108572473835813933938835538229/761988619909990212500000000000000000000)⟩

theorem checked0 : input0.check 15 strip375Cell0 strip375Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨7, (25/56), (47/105), (-1/2), (-2509864161/5000000000), (19258358023/10000000000), (-5000000000000000000000/44936168712268133422297), 2⟩],
   [⟨7, (25/56), (47/105), 0, (129603557/10000000000), (19258358023/10000000000), (31250000000000000000/210638290881172017339), 2⟩],
   (41713836575187141869/120396690321093750000)⟩

theorem checked1 : input1.check 15 strip375Cell1 strip375Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip375Box0.domain 15)
  | 0 => some ⟨strip375Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip375Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip375Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip375
