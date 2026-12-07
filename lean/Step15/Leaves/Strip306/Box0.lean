module

public import Step15.CountPlacement.Strip306

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip306

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (51/140), (307/840), (-1/2), (-303303039/625000000), (74603487/40000000), (-34375000000000000000000/65278051115955667864861), 3⟩],
   [⟨5, (51/140), (613/1680), 0, 0, (9322208221/5000000000), (-265000000000000000000/1044087320685061214709), 2⟩, ⟨5, (613/1680), (307/840), 0, 0, (74603487/40000000), (-16875000000000000000000/65278051115955667864861), 2⟩],
   (-2752301991010604536515305821589702619/3745621548317903129125000000000000000)⟩

theorem checked0 : input0.check 15 strip306Cell0 strip306Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [(-1/4), (2717/2048)],
   [⟨5, (51/140), (613/1680), 0, 0, (9322208221/5000000000), (-265000000000000000000/1044087320685061214709), 2⟩, ⟨5, (613/1680), (307/840), 0, 0, (74603487/40000000), (-16875000000000000000000/65278051115955667864861), 2⟩],
   [⟨5, (51/140), (307/840), (1/2), (5009947673/10000000000), (74603487/40000000), (39062500000000000000/4079878195595497768557), 2⟩],
   (-9502816475179667998529577/15581785641002477017160000)⟩

theorem checked1 : input1.check 15 strip306Cell1 strip306Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip306Box0.domain 15)
  | 0 => some ⟨strip306Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip306Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip306Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip306
