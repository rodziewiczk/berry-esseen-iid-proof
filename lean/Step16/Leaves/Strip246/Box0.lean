module

public import Step16.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip246

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (41/140), (247/840), (-1/2), (-1071164509/2500000000), (18224538043/10000000000), (-6325000000/9567882471), 4⟩],
   [⟨4, (41/140), (247/840), 0, (140399569/5000000000), (18224538043/10000000000), (-3700000000/9567882471), 3⟩],
   (-30905825264883652879320576606870058737/25250790775271418793906250000000000000)⟩

theorem checked0 : input0.check 16 strip246Cell0 strip246Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (41/140), (247/840), 0, (140399569/5000000000), (18224538043/10000000000), (-3700000000/9567882471), 3⟩],
   [⟨4, (41/140), (247/840), (1/8), (754598953/5000000000), (18224538043/10000000000), (-3043750000/9567882471), 2⟩],
   (-493867866086000000000/484815182885211240843)⟩

theorem checked1 : input1.check 16 strip246Cell1 strip246Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (41/140), (247/840), (1/8), (754598953/5000000000), (18224538043/10000000000), (-3043750000/9567882471), 2⟩],
   [⟨4, (41/140), (247/840), (3/16), (2133885979/10000000000), (18224538043/10000000000), (-2715625000/9567882471), 2⟩],
   (-150104195567976562500/161605060961737080281)⟩

theorem checked2 : input2.check 16 strip246Cell2 strip246Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (41/140), (247/840), (-13/16), (-7853102521/10000000000), (18224538043/10000000000), (-2715625000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), (-3/4), (-1443691703/2000000000), (18224538043/10000000000), (-2387500000/9567882471), 2⟩],
   (-36192186236117187500/44074107535019203713)⟩

theorem checked3 : input3.check 16 strip246Cell3 strip246Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (41/140), (247/840), (-3/4), (-1443691703/2000000000), (18224538043/10000000000), (-2387500000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), (-1/2), (-4632543537/10000000000), (18224538043/10000000000), (-1075000000/9567882471), 2⟩],
   (-4325974981760889758535647/6464202438469483211240000)⟩

theorem checked4 : input4.check 16 strip246Cell4 strip246Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip246Box0.domain 16)
  | 0 => some ⟨strip246Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip246Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip246Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip246Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip246Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip246Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip246
