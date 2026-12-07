module

public import Seventeen.CountPlacement.Strip338

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip338

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (169/420), (113/280), 0, (24563883/10000000000), (4045701927/2000000000), (-60250000000000000000000/141599567419630681851413), 3⟩],
   [⟨6, (169/420), (113/280), (1/2), (5177398227/10000000000), (4045701927/2000000000), (-25250000000000000000000/141599567419630681851413), 2⟩],
   (-1436388952993992634266267924152724119/2672684490109083620625000000000000000)⟩

theorem checked0 : input0.check 17 strip338Cell0 strip338Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (169/420), (113/280), (-1/2), (-5106676339/10000000000), (4045701927/2000000000), (-25250000000000000000000/141599567419630681851413), 2⟩],
   [⟨7, (169/420), (677/1680), 0, 0, (4044734091/2000000000), (3137500000000000000000/42469707961285263745779), 2⟩, ⟨7, (677/1680), (113/280), 0, 0, (4045701927/2000000000), (406250000000000000000/5899981977021948507097), 2⟩],
   (28066132500000/104006708632853)⟩

theorem checked1 : input1.check 17 strip338Cell1 strip338Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (169/420), (677/1680), 0, 0, (4044734091/2000000000), (3137500000000000000000/42469707961285263745779), 2⟩, ⟨7, (677/1680), (113/280), 0, 0, (4045701927/2000000000), (406250000000000000000/5899981977021948507097), 2⟩],
   [⟨7, (169/420), (113/280), (1/2), (996210629/2000000000), (4045701927/2000000000), (5593750000000000000000/17699945931065845521291), 3⟩],
   (784000406579528172573/1040067086328530000000)⟩

theorem checked2 : input2.check 17 strip338Cell2 strip338Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip338Box0.domain 17)
  | 0 => some ⟨strip338Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip338Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip338Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip338Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip338
