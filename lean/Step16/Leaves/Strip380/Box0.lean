module

public import Step16.CountPlacement.Strip380

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip380

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (19/42), (127/280), (-1/2), (-5074144677/10000000000), (9956794419/5000000000), (-13250000000/34848780463), 3⟩],
   [⟨7, (19/42), (507/1120), 0, 0, (19910225811/10000000000), (-1062500000/8710723791), 2⟩, ⟨7, (507/1120), (761/1680), 0, 0, (19911354001/10000000000), (-26000000/209069217), 2⟩, ⟨7, (761/1680), (1523/3360), 0, 0, (1991247501/1000000000), (-414062500/3266890431), 2⟩, ⟨7, (1523/3360), (127/280), 0, 0, (9956794419/5000000000), (-4500000000/34848780463), 2⟩],
   (-159161882719630300781812681482054910897/427698064496174211630000000000000000000)⟩

theorem checked0 : input0.check 16 strip380Cell0 strip380Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨7, (19/42), (507/1120), 0, 0, (19910225811/10000000000), (-1062500000/8710723791), 2⟩, ⟨7, (507/1120), (761/1680), 0, 0, (19911354001/10000000000), (-26000000/209069217), 2⟩, ⟨7, (761/1680), (1523/3360), 0, 0, (1991247501/1000000000), (-414062500/3266890431), 2⟩, ⟨7, (1523/3360), (127/280), 0, 0, (9956794419/5000000000), (-4500000000/34848780463), 2⟩],
   [⟨7, (19/42), (127/280), (1/2), (2470643209/5000000000), (9956794419/5000000000), (1700000000000000000000/13939512188003484878047), 2⟩],
   (921574500000/2175068130133)⟩

theorem checked1 : input1.check 16 strip380Cell1 strip380Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (19/42), (127/280), (-1/2), (-4683060229/10000000000), (9956794419/5000000000), (1700000000000000000000/13939512188003484878047), 2⟩],
   [⟨8, (19/42), (127/280), 0, (622525827/10000000000), (9956794419/5000000000), (5200000000000000000000/13939512188003484878047), 3⟩],
   (241789866199678166139/435013626026600000000)⟩

theorem checked2 : input2.check 16 strip380Cell2 strip380Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip380Box0.domain 16)
  | 0 => some ⟨strip380Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip380Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip380Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip380Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip380
