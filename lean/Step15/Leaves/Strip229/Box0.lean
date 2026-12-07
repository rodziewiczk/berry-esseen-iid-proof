module

public import Step15.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip229

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨4, (229/840), (23/84), (-3/4), (-1730234539/2500000000), (17270112991/10000000000), (-15000000000000000000/30222697733675899669), 3⟩],
   [⟨4, (229/840), (23/84), (-1/2), (-2299809377/5000000000), (17270112991/10000000000), (-10625000000000000000/30222697733675899669), 3⟩],
   (-3807934509312044185323840462333/3578194099214212841796875000000)⟩

theorem checked0 : input0.check 15 strip229Cell0 strip229Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (229/840), (23/84), (-1/2), (-2299809377/5000000000), (17270112991/10000000000), (-10625000000000000000/30222697733675899669), 3⟩],
   [⟨4, (229/840), (23/84), (-3/8), (-847700871/2500000000), (17270112991/10000000000), (-8437500000000000000/30222697733675899669), 2⟩],
   (-64427929526953125/73281415151907079)⟩

theorem checked1 : input1.check 15 strip229Cell1 strip229Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (229/840), (23/84), (-3/8), (-847700871/2500000000), (17270112991/10000000000), (-8437500000000000000/30222697733675899669), 2⟩],
   [⟨4, (229/840), (23/84), (-1/4), (-2157324473/10000000000), (17270112991/10000000000), (-6250000000000000000/30222697733675899669), 2⟩],
   (-53168277412730012690238039/76212671757983362160000000)⟩

theorem checked2 : input2.check 15 strip229Cell2 strip229Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip229Box0.domain 15)
  | 0 => some ⟨strip229Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip229Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip229Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip229Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip229
