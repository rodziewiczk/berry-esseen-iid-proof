module

public import Seventeen.CountPlacement.Strip333

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip333

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (111/280), (667/1680), 0, 0, (20173572741/10000000000), (-157375000000000000000000/423645027478298313240861), 2⟩, ⟨6, (667/1680), (167/420), 0, 0, (20178722433/10000000000), (-14500000000000000000000/38523015548217193756959), 2⟩],
   [⟨6, (111/280), (167/420), (1/2), (1590711/3125000), (20178722433/10000000000), (-54500000000000000000000/423753171030389131326549), 2⟩],
   (-8908461148639556857344433435778971977/23541038992744819174850000000000000000)⟩

theorem checked0 : input0.check 17 strip333Cell0 strip333Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (111/280), (167/420), (-1/2), (-5068144503/10000000000), (20178722433/10000000000), (-54500000000000000000000/423753171030389131326549), 2⟩],
   [⟨7, (111/280), (167/420), 0, (33474327/5000000000), (20178722433/10000000000), (12625000000000000000000/105938292779269281176181), 2⟩],
   (5096586250000/11470081578969)⟩

theorem checked1 : input1.check 17 strip333Cell1 strip333Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (111/280), (167/420), 0, (33474327/5000000000), (20178722433/10000000000), (12625000000000000000000/105938292779269281176181), 2⟩],
   [⟨7, (111/280), (167/420), (1/2), (2523622579/5000000000), (20178722433/10000000000), (38875000000000000000000/105938292779269281176181), 3⟩],
   (7471564371168182411/9558401315807500000)⟩

theorem checked2 : input2.check 17 strip333Cell2 strip333Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip333Box0.domain 17)
  | 0 => some ⟨strip333Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip333Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip333Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip333Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip333
