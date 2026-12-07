module

public import Step16.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip253

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (253/840), (1208604704942667/4000000000000000), (-1/2), (-4716210801/10000000000), (18367616849/10000000000), (-83604704942667/459190421200000), 2⟩],
   [⟨5, (253/840), (1208604704942667/4000000000000000), 0, (430948303/10000000000), (18367616849/10000000000), (1655811802293320000000/18367616852004591904213), 2⟩],
   (254689680000000/681331781476181)⟩

theorem checked11 : input11.check 16 strip253Cell11 strip253Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (253/840), (127/420), 0, (194723033/5000000000), (9185787109/5000000000), (6800000000000000000000/77160611724019290152931), 2⟩],
   [⟨5, (253/840), (127/420), (1/4), (2937593809/10000000000), (9185787109/5000000000), (17300000000000000000000/77160611724019290152931), 3⟩],
   (606563580000000/681331781476181)⟩

theorem checked12 : input12.check 16 strip253Cell12 strip253Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(51/64),
   [0],
   [⟨5, (253/840), (127/420), (1/4), (2937593809/10000000000), (9185787109/5000000000), (17300000000000000000000/77160611724019290152931), 3⟩],
   [⟨5, (253/840), (127/420), (1/2), (2704643773/5000000000), (9185787109/5000000000), (27800000000000000000000/77160611724019290152931), 3⟩],
   (72276918922392099237/53229045427826640625)⟩

theorem checked13 : input13.check 16 strip253Cell13 strip253Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip253Box2.domain 16)
  | 11 => some ⟨strip253Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip253Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip253Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip253Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip253
