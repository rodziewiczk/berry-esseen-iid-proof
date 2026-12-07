module

public import Step15.CountPlacement.Strip328

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip328

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨5, (41/105), (47/120), 0, (55221949/5000000000), (18904915587/10000000000), (-1750000000000000000000/3780983117146144326101), 3⟩],
   [⟨5, (41/105), (47/120), (1/2), (5274732289/10000000000), (18904915587/10000000000), (-750000000000000000000/3780983117146144326101), 2⟩],
   (-827435970094681514206454176310802589007349283852713/1409038985336691920000000000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip328Cell0 strip328Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [(7/4)],
   [⟨6, (1174198184012023/3000000000000000), (47/120), (-1/2), (-4920711963/10000000000), (18904915587/10000000000), (-750000000000000000000/3780983117146144326101), 2⟩],
   [⟨6, (1174198184012023/3000000000000000), (47/120), 0, (34469361/2000000000), (18904915587/10000000000), (4882812500000000000/73847326521908539863), 2⟩],
   (-27994776516619226958525046016288279810552267731659/46048364402541356736585019978955543609383995950000)⟩

theorem checked1 : input1.check 15 strip328Cell1 strip328Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip328Box0.domain 15)
  | 0 => some ⟨strip328Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip328Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip328Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip328
