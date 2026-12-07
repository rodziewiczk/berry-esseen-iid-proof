module

public import Step15.CountPlacement.Strip309

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip309

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (103/280), (31/84), (-1/2), (-4818512713/10000000000), (18688959599/10000000000), (-36250000000000000000000/65411358583054777411741), 3⟩],
   [⟨5, (103/280), (619/1680), 0, 0, (9341344067/5000000000), (-36875000000000000000000/130778816919245215209517), 2⟩, ⟨5, (619/1680), (31/84), 0, 0, (18688959599/10000000000), (-18750000000000000000000/65411358583054777411741), 2⟩],
   (-47611298705505076258209738635212210717/58054065120845409551000000000000000000)⟩

theorem checked0 : input0.check 15 strip309Cell0 strip309Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (103/280), (619/1680), 0, 0, (9341344067/5000000000), (-36875000000000000000000/130778816919245215209517), 2⟩, ⟨5, (619/1680), (31/84), 0, 0, (18688959599/10000000000), (-18750000000000000000000/65411358583054777411741), 2⟩],
   [⟨5, (103/280), (31/84), (1/2), (2513256187/5000000000), (18688959599/10000000000), (-1250000000000000000000/65411358583054777411741), 2⟩],
   (-175662885904883306852209/290270325604227047755000)⟩

theorem checked1 : input1.check 15 strip309Cell1 strip309Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip309Box0.domain 15)
  | 0 => some ⟨strip309Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip309Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip309Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip309
