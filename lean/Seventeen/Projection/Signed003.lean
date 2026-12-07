module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row42 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3998219/10000000), (12407469/10000000), (15817183/10000000)⟩],
    .empty⟩

theorem checked42 : row42.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row43 : ProjectionRecord :=
  ⟨.defect,
    [⟨(399973/1000000), (12399249/10000000), (15817811/10000000)⟩],
    .empty⟩

theorem checked43 : row43.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row44 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4001153/10000000), (12390647/10000000), (1581801/1000000)⟩],
    .empty⟩

theorem checked44 : row44.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row45 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4002489/10000000), (12364687/10000000), (790889/500000)⟩],
    .empty⟩

theorem checked45 : row45.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row46 : ProjectionRecord :=
  ⟨.defect,
    [⟨(800747/2000000), (307859/250000), (15817123/10000000)⟩],
    .empty⟩

theorem checked46 : row46.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row47 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4004891/10000000), (12264063/10000000), (395401/250000)⟩],
    .empty⟩

theorem checked47 : row47.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row48 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2002979/5000000), (6106899/5000000), (15814533/10000000)⟩],
    .empty⟩

theorem checked48 : row48.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row49 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2003467/5000000), (3040891/2500000), (7906301/5000000)⟩],
    .empty⟩

theorem checked49 : row49.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row50 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4007819/10000000), (3028341/2500000), (63241/40000)⟩],
    .empty⟩

theorem checked50 : row50.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row51 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4008613/10000000), (6031599/5000000), (7903739/5000000)⟩],
    .empty⟩

theorem checked51 : row51.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row52 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2004657/5000000), (6006533/5000000), (15804287/10000000)⟩],
    .empty⟩

theorem checked52 : row52.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row53 : ProjectionRecord :=
  ⟨.defect,
    [⟨(800649/2000000), (11962971/10000000), (15769621/10000000)⟩],
    .empty⟩

theorem checked53 : row53.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row54 : ProjectionRecord :=
  ⟨.defect,
    [⟨(998239/2500000), (744557/625000), (15715339/10000000)⟩,
     ⟨(2941319/10000000), (3624183/5000000), (9574141/10000000)⟩],
    .empty⟩

theorem checked54 : row54.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row55 : ProjectionRecord :=
  ⟨.defect,
    [⟨(990369/2500000), (11830743/10000000), (3907601/2500000)⟩,
     ⟨(36667/125000), (7215623/10000000), (4766579/5000000)⟩],
    .empty⟩

theorem checked55 : row55.check Seed.band00.val.rho (Seed.band00.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed003 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row42, checked42⟩
  | ⟨1, _⟩ => ⟨row43, checked43⟩
  | ⟨2, _⟩ => ⟨row44, checked44⟩
  | ⟨3, _⟩ => ⟨row45, checked45⟩
  | ⟨4, _⟩ => ⟨row46, checked46⟩
  | ⟨5, _⟩ => ⟨row47, checked47⟩
  | ⟨6, _⟩ => ⟨row48, checked48⟩
  | ⟨7, _⟩ => ⟨row49, checked49⟩
  | ⟨8, _⟩ => ⟨row50, checked50⟩
  | ⟨9, _⟩ => ⟨row51, checked51⟩
  | ⟨10, _⟩ => ⟨row52, checked52⟩
  | ⟨11, _⟩ => ⟨row53, checked53⟩
  | ⟨12, _⟩ => ⟨row54, checked54⟩
  | ⟨13, _⟩ => ⟨row55, checked55⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
