module

public import Step15.CountPlacement.Strip283

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip283

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨5, (283/840), (71/210), (-3/4), (-456382157/625000000), (18321579411/10000000000), (-28750000000000000000000/64125527933956819486219), 3⟩],
   [⟨5, (283/840), (71/210), (-1/2), (-4938816487/10000000000), (18321579411/10000000000), (-20000000000000000000000/64125527933956819486219), 3⟩],
   (-94189164652790691048013534176343279419/106022912738142945532000000000000000000)⟩

theorem checked0 : input0.check 15 strip283Cell0 strip283Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (283/840), (71/210), (-1/2), (-4938816487/10000000000), (18321579411/10000000000), (-20000000000000000000000/64125527933956819486219), 3⟩],
   [⟨5, (283/840), (71/210), 0, (52578593/10000000000), (18321579411/10000000000), (-2500000000000000000000/64125527933956819486219), 2⟩],
   (-16058195105580646308851967/26293682359059450491936000)⟩

theorem checked1 : input1.check 15 strip283Cell1 strip283Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip283Box0.domain 15)
  | 0 => some ⟨strip283Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip283Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip283Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip283
