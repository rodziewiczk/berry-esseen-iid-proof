module

public import Step15.CountPlacement.Strip329

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip329

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(69/64),
   [0],
   [⟨5, (47/120), (587884069319243/1500000000000000), (1/4), (2802494253/10000000000), (18907113741/10000000000), (-98256358311317187500/295423652187994972213), 2⟩],
   [⟨5, (47/120), (587884069319243/1500000000000000), (1/2), (1090145537/2000000000), (18907113741/10000000000), (-59193858311317187500/295423652187994972213), 2⟩],
   (-752463582948578463266952224136165937500/1267646122070068092747426230919124306177)⟩

theorem checked2 : input2.check 15 strip329Cell2 strip329Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (47/120), (11/28), (-1/2), (-5065780131/10000000000), (18915089539/10000000000), (-13750000000000000000000/66202813380556379930991), 2⟩],
   [⟨6, (47/120), (11/28), 0, (20473101/10000000000), (18915089539/10000000000), (78125000000000000000/1379225279044352398659), 2⟩],
   (718110000000/3349498801133)⟩

theorem checked3 : input3.check 15 strip329Cell3 strip329Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [(-3/8), (4675/4096)],
   [⟨6, (47/120), (11/28), 0, (20473101/10000000000), (18915089539/10000000000), (78125000000000000000/1379225279044352398659), 2⟩],
   [⟨6, (47/120), (11/28), (1/4), (127788739/500000000), (18915089539/10000000000), (781250000000000000000/4137675837133057195977), 3⟩],
   (2926266712099524549/8373747002832500000)⟩

theorem checked4 : input4.check 15 strip329Cell4 strip329Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip329Box1.domain 15)
  | 2 => some ⟨strip329Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip329Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip329Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip329Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip329
