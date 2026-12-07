module

public import Step16.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip246

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (41/140), (247/840), (-11/16), (-3289180361/5000000000), (18224538043/10000000000), (-2059375000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), (-5/8), (-185422533/312500000), (18224538043/10000000000), (-1731250000/9567882471), 2⟩],
   (-2876040974892976818500701245235838193/4978425591406102536250000000000000000)⟩

theorem checked12 : input12.check 16 strip246Cell12 strip246Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (41/140), (247/840), (-5/8), (-185422533/312500000), (18224538043/10000000000), (-1731250000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), (-1/2), (-4632543537/10000000000), (18224538043/10000000000), (-1075000000/9567882471), 2⟩],
   (-12423263170093750000/35844664258123938261)⟩

theorem checked13 : input13.check 16 strip246Cell13 strip246Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (41/140), (247/840), (-1/2), (-4632543537/10000000000), (18224538043/10000000000), (-1075000000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), (-3/8), (-3321505523/10000000000), (18224538043/10000000000), (-418750000/9567882471), 2⟩],
   (-4103083770875000000/35844664258123938261)⟩

theorem checked14 : input14.check 16 strip246Cell14 strip246Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨5, (41/140), (247/840), (-3/8), (-3321505523/10000000000), (18224538043/10000000000), (-418750000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), (-5/16), (-106564933/400000000), (18224538043/10000000000), (-90625000/9567882471), 2⟩],
   (6981625000/1847143097019)⟩

theorem checked15 : input15.check 16 strip246Cell15 strip246Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (41/140), (247/840), (-5/16), (-106564933/400000000), (18224538043/10000000000), (-90625000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), (-1/4), (-1003263787/5000000000), (18224538043/10000000000), (9500000000000000000000/382715298924095678824731), 2⟩],
   (27926500000/205238121891)⟩

theorem checked16 : input16.check 16 strip246Cell16 strip246Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (41/140), (247/840), (-1/4), (-1003263787/5000000000), (18224538043/10000000000), (9500000000000000000000/382715298924095678824731), 2⟩],
   [⟨5, (41/140), (247/840), 0, (60950819/1000000000), (18224538043/10000000000), (2000000000000000000000/12345654804003086413701), 2⟩],
   (3700017243491818501/10261906094550000000)⟩

theorem checked17 : input17.check 16 strip246Cell17 strip246Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip246Box2.domain 16)
  | 12 => some ⟨strip246Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip246Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip246Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip246Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip246Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip246Cell17, input17.certify checked17⟩
  | _ => none

theorem covers2 : strip246Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip246
