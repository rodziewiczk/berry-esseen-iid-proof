module

public import Step15.CountPlacement.Strip329

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip329

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨5, (47/120), (11/28), 0, (126768849/10000000000), (18915089539/10000000000), (-31250000000000000000000/66202813380556379930991), 3⟩],
   [⟨5, (47/120), (11/28), (1/2), (2647355409/5000000000), (18915089539/10000000000), (-13750000000000000000000/66202813380556379930991), 2⟩],
   (-17892059303679616563582802552344639/30104022064530809725000000000000000)⟩

theorem checked0 : input0.check 15 strip329Cell0 strip329Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (47/120), (11/28), (-1/2), (-5065780131/10000000000), (18915089539/10000000000), (-13750000000000000000000/66202813380556379930991), 2⟩],
   [⟨6, (47/120), (11/28), 0, (20473101/10000000000), (18915089539/10000000000), (78125000000000000000/1379225279044352398659), 2⟩],
   (-146148873179320613094363/240832176516246477800000)⟩

theorem checked1 : input1.check 15 strip329Cell1 strip329Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip329Box0.domain 15)
  | 0 => some ⟨strip329Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip329Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip329Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip329
