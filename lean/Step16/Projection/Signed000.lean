module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row0 : ProjectionRecord :=
  ⟨.defect,
    [⟨(197067/400000), (1244573/1000000), (3484109/2000000)⟩],
    .empty⟩

theorem checked0 : row0.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4927273/10000000), (12441687/10000000), (1088637/625000)⟩],
    .empty⟩

theorem checked1 : row1.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1225867/2500000), (310071/250000), (8692269/5000000)⟩],
    .empty⟩

theorem checked2 : row2.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4904009/10000000), (2479713/2000000), (4345493/2500000)⟩],
    .empty⟩

theorem checked3 : row3.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4 : ProjectionRecord :=
  ⟨.defect,
    [⟨(122613/250000), (3098543/2500000), (17379293/10000000)⟩],
    .empty⟩

theorem checked4 : row4.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row5 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4903023/10000000), (619483/500000), (4342077/2500000)⟩,
     ⟨(368087/1000000), (7813391/10000000), (1065391/1000000)⟩],
    .empty⟩

theorem checked5 : row5.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row6 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2448637/5000000), (12385033/10000000), (69359/40000)⟩,
     ⟨(3678483/10000000), (1562343/2000000), (1330341/1250000)⟩],
    .empty⟩

theorem checked6 : row6.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row7 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4891489/10000000), (1238029/1000000), (17311053/10000000)⟩,
     ⟨(3676079/10000000), (488123/625000), (10631463/10000000)⟩],
    .empty⟩

theorem checked7 : row7.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row8 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4885669/10000000), (12368343/10000000), (17282217/10000000)⟩,
     ⟨(3673657/10000000), (312173/400000), (10620117/10000000)⟩],
    .empty⟩

theorem checked8 : row8.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row9 : ProjectionRecord :=
  ⟨.defect,
    [⟨(975963/2000000), (2468549/2000000), (17253247/10000000)⟩,
     ⟨(3671219/10000000), (7791299/10000000), (10608691/10000000)⟩],
    .empty⟩

theorem checked9 : row9.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row10 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4873927/10000000), (6158579/5000000), (8612071/5000000)⟩,
     ⟨(733753/2000000), (1555653/2000000), (10597187/10000000)⟩],
    .empty⟩

theorem checked10 : row10.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row11 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2434003/5000000), (96028/78125), (8597453/5000000)⟩,
     ⟨(733197/2000000), (7765223/10000000), (2116761/2000000)⟩],
    .empty⟩

theorem checked11 : row11.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row12 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4862053/10000000), (12266021/10000000), (17165539/10000000)⟩,
     ⟨(3661533/10000000), (7751523/10000000), (5281569/5000000)⟩],
    .empty⟩

theorem checked12 : row12.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row13 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4856067/10000000), (12240471/10000000), (4284011/2500000)⟩,
     ⟨(3656647/10000000), (3868649/5000000), (5270937/5000000)⟩],
    .empty⟩

theorem checked13 : row13.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed000 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row0, checked0⟩
  | ⟨1, _⟩ => ⟨row1, checked1⟩
  | ⟨2, _⟩ => ⟨row2, checked2⟩
  | ⟨3, _⟩ => ⟨row3, checked3⟩
  | ⟨4, _⟩ => ⟨row4, checked4⟩
  | ⟨5, _⟩ => ⟨row5, checked5⟩
  | ⟨6, _⟩ => ⟨row6, checked6⟩
  | ⟨7, _⟩ => ⟨row7, checked7⟩
  | ⟨8, _⟩ => ⟨row8, checked8⟩
  | ⟨9, _⟩ => ⟨row9, checked9⟩
  | ⟨10, _⟩ => ⟨row10, checked10⟩
  | ⟨11, _⟩ => ⟨row11, checked11⟩
  | ⟨12, _⟩ => ⟨row12, checked12⟩
  | ⟨13, _⟩ => ⟨row13, checked13⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
