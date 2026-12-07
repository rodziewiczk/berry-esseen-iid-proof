module

public import Step15.CountPlacement.Strip370

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip370

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨7, (37/84), (53/120), (-1/2), (-1243864043/2500000000), (4808169047/2500000000), (-625000000000000000000/9616338092821068432533), 2⟩],
   [⟨7, (37/84), (53/120), 0, (53492017/2500000000), (4808169047/2500000000), (39062500000000000000/200340376974167563197), 3⟩],
   (1843149000000/2877721968577)⟩

theorem checked2 : input2.check 15 strip370Cell2 strip370Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (37/84), (53/120), 0, (53492017/2500000000), (4808169047/2500000000), (39062500000000000000/200340376974167563197), 3⟩],
   [⟨7, (37/84), (53/120), (1/2), (5139538867/10000000000), (4808169047/2500000000), (273437500000000000000/601021130922502689591), 3⟩],
   (831090477936122859/1124110143975390625)⟩

theorem checked3 : input3.check 15 strip370Cell3 strip370Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip370Box1.domain 15)
  | 2 => some ⟨strip370Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip370Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip370Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip370
