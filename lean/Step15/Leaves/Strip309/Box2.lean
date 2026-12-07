module

public import Step15.CountPlacement.Strip309

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip309

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (103/280), (31/84), (-1/2), (-2408662067/5000000000), (18688959599/10000000000), (-1250000000000000000000/65411358583054777411741), 2⟩],
   [⟨6, (103/280), (31/84), 0, (235107109/5000000000), (18688959599/10000000000), (1015625000000000000000/4088209912289194266477), 3⟩],
   (6283462500000/7326161010503)⟩

theorem checked5 : input5.check 15 strip309Cell5 strip309Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (103/280), (31/84), 0, (235107109/5000000000), (18688959599/10000000000), (1015625000000000000000/4088209912289194266477), 3⟩],
   [⟨6, (103/280), (31/84), (1/2), (5408799983/10000000000), (18688959599/10000000000), (234375000000000000000/454245545809910474053), 4⟩],
   (3035001523195071269/3434137973673281250)⟩

theorem checked6 : input6.check 15 strip309Cell6 strip309Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip309Box2.domain 15)
  | 5 => some ⟨strip309Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip309Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip309Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip309
