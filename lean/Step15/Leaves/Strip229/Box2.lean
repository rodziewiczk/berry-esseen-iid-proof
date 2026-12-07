module

public import Step15.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip229

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (229/840), (23/84), (-1/2), (-2299809377/5000000000), (17270112991/10000000000), (-10625000000000000000/30222697733675899669), 3⟩],
   [⟨4, (229/840), (23/84), 0, (71768901/2000000000), (17270112991/10000000000), (-1875000000000000000/30222697733675899669), 2⟩],
   (-38344335572858132625009158880577625679/212047951408028505234400000000000000000)⟩

theorem checked6 : input6.check 15 strip229Cell6 strip229Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (229/840), (23/84), 0, (71768901/2000000000), (17270112991/10000000000), (-1875000000000000000/30222697733675899669), 2⟩],
   [⟨4, (229/840), (23/84), (1/4), (289639127/1000000000), (17270112991/10000000000), (312500000000000000000/3777837217557677998983), 2⟩],
   (4712596875000/12980592472367)⟩

theorem checked7 : input7.check 15 strip229Cell7 strip229Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨4, (229/840), (23/84), (1/4), (289639127/1000000000), (17270112991/10000000000), (312500000000000000000/3777837217557677998983), 2⟩],
   [⟨4, (229/840), (23/84), (1/2), (5403786181/10000000000), (17270112991/10000000000), (859375000000000000000/3777837217557677998983), 3⟩],
   (40584719336139115767/103844739778936000000)⟩

theorem checked8 : input8.check 15 strip229Cell8 strip229Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip229Box2.domain 15)
  | 6 => some ⟨strip229Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip229Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip229Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip229Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip229
