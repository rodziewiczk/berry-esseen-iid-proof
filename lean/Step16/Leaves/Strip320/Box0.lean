module

public import Step16.CountPlacement.Strip320

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip320

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨5, (8/21), (107/280), (1/4), (144814387/500000000), (1214777999/625000000), (-3025000000/6802756793), 3⟩],
   [⟨5, (8/21), (107/280), (1/2), (5556773/10000000), (1214777999/625000000), (-2150000000/6802756793), 2⟩],
   (-142876048784341532849714296803363489577/157072785182612237952000000000000000000)⟩

theorem checked0 : input0.check 16 strip320Cell0 strip320Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (8/21), (107/280), (-1/2), (-634670157/1250000000), (1214777999/625000000), (-2150000000/6802756793), 2⟩],
   [⟨6, (8/21), (61/160), 0, 0, (19427750771/10000000000), (-62500000/1214234423), 2⟩, ⟨6, (61/160), (641/1680), 0, 0, (607208049/312500000), (-5500000000/102010952211), 2⟩, ⟨6, (641/1680), (1283/3360), 0, 0, (9716778319/5000000000), (-5750000000/102026172339), 2⟩, ⟨6, (1283/3360), (107/280), 0, 0, (1214777999/625000000), (-400000000/6802756793), 2⟩],
   (-183937354212500000/1227131134239158109)⟩

theorem checked1 : input1.check 16 strip320Cell1 strip320Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (8/21), (61/160), 0, 0, (19427750771/10000000000), (-62500000/1214234423), 2⟩, ⟨6, (61/160), (641/1680), 0, 0, (607208049/312500000), (-5500000000/102010952211), 2⟩, ⟨6, (641/1680), (1283/3360), 0, 0, (9716778319/5000000000), (-5750000000/102026172339), 2⟩, ⟨6, (1283/3360), (107/280), 0, 0, (1214777999/625000000), (-400000000/6802756793), 2⟩],
   [⟨6, (8/21), (107/280), (1/4), (303955789/1250000000), (1214777999/625000000), (2375000000000000000000/34013783972008503445993), 2⟩],
   (523621875/1942483624)⟩

theorem checked2 : input2.check 16 strip320Cell2 strip320Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (8/21), (107/280), (1/4), (303955789/1250000000), (1214777999/625000000), (2375000000000000000000/34013783972008503445993), 2⟩],
   [⟨6, (8/21), (107/280), (1/2), (4943783823/10000000000), (1214777999/625000000), (6750000000000000000000/34013783972008503445993), 3⟩],
   (8901571875/12626143556)⟩

theorem checked3 : input3.check 16 strip320Cell3 strip320Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (8/21), (107/280), (-1/2), (-2188222951/5000000000), (1214777999/625000000), (6750000000000000000000/34013783972008503445993), 3⟩],
   [⟨7, (8/21), (107/280), 0, (1075355867/10000000000), (1214777999/625000000), (15500000000000000000000/34013783972008503445993), 3⟩],
   (205253755394188286583/202018296896000000000)⟩

theorem checked4 : input4.check 16 strip320Cell4 strip320Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip320Box0.domain 16)
  | 0 => some ⟨strip320Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip320Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip320Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip320Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip320Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip320Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip320
