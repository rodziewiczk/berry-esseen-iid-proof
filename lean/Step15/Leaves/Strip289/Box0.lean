module

public import Step15.CountPlacement.Strip289

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip289

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(75/64),
   [0],
   [⟨4, (289/840), (29/84), (1/4), (3174762803/10000000000), (18413938451/10000000000), (-65000000000000000000000/128897569132023510698887), 3⟩],
   [⟨4, (289/840), (29/84), (1/2), (2917369731/5000000000), (18413938451/10000000000), (-47500000000000000000000/128897569132023510698887), 3⟩],
   (-27827741396334222724311787573597653801/26317179274790948891600000000000000000)⟩

theorem checked0 : input0.check 15 strip289Cell0 strip289Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (289/840), (29/84), (-1/2), (-2473946313/5000000000), (18413938451/10000000000), (-47500000000000000000000/128897569132023510698887), 3⟩],
   [⟨5, (289/840), (193/560), 0, 0, (18406418371/10000000000), (-11875000000000000000000/128844928580341401938363), 2⟩, ⟨5, (193/560), (29/84), 0, 0, (18413938451/10000000000), (-12500000000000000000000/128897569132023510698887), 2⟩],
   (-41347506759188529995361/69255734933660391820000)⟩

theorem checked1 : input1.check 15 strip289Cell1 strip289Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip289Box0.domain 15)
  | 0 => some ⟨strip289Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip289Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip289Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip289
