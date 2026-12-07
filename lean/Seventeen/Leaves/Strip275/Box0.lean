module

public import Seventeen.CountPlacement.Strip275

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip275

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (55/168), (23/70), (-1/2), (-584606331/1250000000), (1210373161/625000000), (-4000000000000000000000/7134831263192207559677), 3⟩],
   [⟨5, (55/168), (23/70), 0, (29845589/10000000000), (1210373161/625000000), (-41000000000000000000000/135561794000651943633863), 2⟩],
   (-2713015964283745656188320301018898299507/2814000470381033263550000000000000000000)⟩

theorem checked0 : input0.check 17 strip275Cell0 strip275Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (55/168), (23/70), 0, (29845589/10000000000), (1210373161/625000000), (-41000000000000000000000/135561794000651943633863), 2⟩],
   [⟨5, (55/168), (23/70), (1/4), (1268524193/5000000000), (1210373161/625000000), (-23500000000000000000000/135561794000651943633863), 2⟩],
   (-2457870109651236726148311/3997159759063967703906250)⟩

theorem checked1 : input1.check 17 strip275Cell1 strip275Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip275Box0.domain 17)
  | 0 => some ⟨strip275Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip275Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip275Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip275
