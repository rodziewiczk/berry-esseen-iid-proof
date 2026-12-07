module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row0 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5351973/10000000), (100547/80000), (17533799/10000000)⟩,
     ⟨(3991999/10000000), (7915361/10000000), (10789311/10000000)⟩],
    .empty⟩

theorem checked0 : row0.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1338153/2500000), (12564273/10000000), (4382843/2500000)⟩,
     ⟨(3993447/10000000), (7915043/10000000), (10798849/10000000)⟩],
    .empty⟩

theorem checked1 : row1.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1064941/2000000), (12522413/10000000), (699797/400000)⟩,
     ⟨(3992299/10000000), (1977669/2500000), (10797709/10000000)⟩],
    .empty⟩

theorem checked2 : row2.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5325283/10000000), (12518081/10000000), (273317/156250)⟩,
     ⟨(15971/40000), (197747/250000), (5401531/5000000)⟩],
    .empty⟩

theorem checked3 : row3.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4 : ProjectionRecord :=
  ⟨.defect,
    [⟨(532583/1000000), (1251363/1000000), (17489537/10000000)⟩,
     ⟨(1996593/5000000), (7909009/10000000), (2702079/2500000)⟩],
    .empty⟩

theorem checked4 : row4.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row5 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1331057/2500000), (6254531/5000000), (8739251/5000000)⟩,
     ⟨(998147/2500000), (395389/500000), (2702011/2500000)⟩],
    .empty⟩

theorem checked5 : row5.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row6 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5318079/10000000), (6252189/5000000), (17449933/10000000)⟩,
     ⟨(1994893/5000000), (7905867/10000000), (5398021/5000000)⟩],
    .empty⟩

theorem checked6 : row6.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row7 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5311893/10000000), (6249789/5000000), (696849/400000)⟩,
     ⟨(797393/2000000), (1975971/2500000), (10783959/10000000)⟩],
    .empty⟩

theorem checked7 : row7.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row8 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1326417/2500000), (12487581/10000000), (869619/500000)⟩,
     ⟨(31873/80000), (789797/1000000), (2692949/2500000)⟩],
    .empty⟩

theorem checked8 : row8.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row9 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5299407/10000000), (2492389/2000000), (86817/50000)⟩,
     ⟨(995317/2500000), (788461/1000000), (10759553/10000000)⟩],
    .empty⟩

theorem checked9 : row9.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row10 : ProjectionRecord :=
  ⟨.defect,
    [⟨(529311/1000000), (12436321/10000000), (17334287/10000000)⟩,
     ⟨(3978393/10000000), (7871243/10000000), (10747233/10000000)⟩],
    .empty⟩

theorem checked10 : row10.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row11 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5286777/10000000), (12410709/10000000), (8652521/5000000)⟩,
     ⟨(993697/2500000), (785763/1000000), (5365947/5000000)⟩],
    .empty⟩

theorem checked11 : row11.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row12 : ProjectionRecord :=
  ⟨.defect,
    [⟨(528041/1000000), (12385109/10000000), (17275667/10000000)⟩,
     ⟨(3968591/10000000), (1960789/2500000), (10705787/10000000)⟩],
    .empty⟩

theorem checked12 : row12.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row13 : ProjectionRecord :=
  ⟨.defect,
    [⟨(659251/1250000), (77247/62500), (4311541/2500000)⟩,
     ⟨(3962403/10000000), (7828687/10000000), (10679627/10000000)⟩],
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

end Sharp.Step15.Projection
