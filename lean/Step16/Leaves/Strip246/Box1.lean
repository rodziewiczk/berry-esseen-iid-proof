module

public import Step16.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip246

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (41/140), (247/840), (-1/2), (-1071164509/2500000000), (18224538043/10000000000), (-6325000000/9567882471), 4⟩],
   [⟨4, (41/140), (247/840), 0, (140399569/5000000000), (18224538043/10000000000), (-3700000000/9567882471), 3⟩],
   (-4931595510466810476993098022894192057/4083807631146600985100000000000000000)⟩

theorem checked5 : input5.check 16 strip246Cell5 strip246Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (41/140), (247/840), 0, (140399569/5000000000), (18224538043/10000000000), (-3700000000/9567882471), 3⟩],
   [⟨4, (41/140), (247/840), (1/8), (754598953/5000000000), (18224538043/10000000000), (-3043750000/9567882471), 2⟩],
   (-123466966521500000000/122514228934398029553)⟩

theorem checked6 : input6.check 16 strip246Cell6 strip246Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (41/140), (493/1680), (1/8), (6287507/39062500), (18213756607/10000000000), (-29937500000/95622222171), 2⟩],
   [⟨4, (41/140), (493/1680), (3/16), (223560243/1000000000), (18213756607/10000000000), (-26656250000/95622222171), 2⟩],
   (-150365528695101562500/163077981853331676923)⟩

theorem checked7 : input7.check 16 strip246Cell7 strip246Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (493/1680), (247/840), (1/8), (806673693/5000000000), (18224538043/10000000000), (-3043750000/9567882471), 2⟩],
   [⟨4, (493/1680), (247/840), (3/16), (559818929/2500000000), (18224538043/10000000000), (-2715625000/9567882471), 2⟩],
   (-49625519681042156250000/52989079190206442950591)⟩

theorem checked8 : input8.check 16 strip246Cell8 strip246Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (41/140), (493/1680), (-13/16), (-968845731/1250000000), (18213756607/10000000000), (-26656250000/95622222171), 2⟩],
   [⟨5, (41/140), (493/1680), (-3/4), (-7114895117/10000000000), (18213756607/10000000000), (-23375000000/95622222171), 2⟩],
   (-398725169823039062500/489233945559995030769)⟩

theorem checked9 : input9.check 16 strip246Cell9 strip246Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (493/1680), (247/840), (-13/16), (-96919157/125000000), (18224538043/10000000000), (-2715625000/9567882471), 2⟩],
   [⟨5, (493/1680), (247/840), (-3/4), (-7119452583/10000000000), (18224538043/10000000000), (-2387500000/9567882471), 2⟩],
   (-2587680477090843750000/3117004658247437820623)⟩

theorem checked10 : input10.check 16 strip246Cell10 strip246Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (41/140), (247/840), (-3/4), (-1443691703/2000000000), (18224538043/10000000000), (-2387500000/9567882471), 2⟩],
   [⟨5, (41/140), (247/840), (-1/2), (-4632543537/10000000000), (18224538043/10000000000), (-1075000000/9567882471), 2⟩],
   (-4325974981760889758535647/6534092209834561576160000)⟩

theorem checked11 : input11.check 16 strip246Cell11 strip246Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip246Box1.domain 16)
  | 5 => some ⟨strip246Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip246Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip246Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip246Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip246Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip246Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip246Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip246Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip246
