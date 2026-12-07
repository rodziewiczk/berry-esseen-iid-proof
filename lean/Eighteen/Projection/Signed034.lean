module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5508419/10000000), (13305229/10000000), (20286841/10000000)⟩],
    .empty⟩

theorem checked476 : row476.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row477 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1377371/2500000), (13290403/10000000), (10134847/5000000)⟩],
    .empty⟩

theorem checked477 : row477.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2755141/5000000), (3318691/2500000), (20251603/10000000)⟩],
    .empty⟩

theorem checked478 : row478.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1102163/2000000), (1650807/1250000), (10116287/5000000)⟩],
    .empty⟩

theorem checked479 : row479.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(137777/250000), (6567581/5000000), (2526577/1250000)⟩],
    .empty⟩

theorem checked480 : row480.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2755539/5000000), (13063953/10000000), (20191733/10000000)⟩],
    .empty⟩

theorem checked481 : row481.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1098081/2000000), (6481873/5000000), (10071957/5000000)⟩],
    .empty⟩

theorem checked482 : row482.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5489869/10000000), (6447911/5000000), (5030309/2500000)⟩],
    .empty⟩

theorem checked483 : row483.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1097813/2000000), (12827967/10000000), (5024413/2500000)⟩],
    .empty⟩

theorem checked484 : row484.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5487993/10000000), (1595023/1250000), (1254573/625000)⟩],
    .empty⟩

theorem checked485 : row485.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2743327/5000000), (3173119/2500000), (1252987/625000)⟩],
    .empty⟩

theorem checked486 : row486.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(34253/62500), (12624843/10000000), (2500493/1250000)⟩],
    .empty⟩

theorem checked487 : row487.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(109147/200000), (12557289/10000000), (1243429/625000)⟩],
    .empty⟩

theorem checked488 : row488.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2708941/5000000), (3116793/2500000), (19764471/10000000)⟩],
    .empty⟩

theorem checked489 : row489.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed034 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row476, checked476⟩
  | ⟨1, _⟩ => ⟨row477, checked477⟩
  | ⟨2, _⟩ => ⟨row478, checked478⟩
  | ⟨3, _⟩ => ⟨row479, checked479⟩
  | ⟨4, _⟩ => ⟨row480, checked480⟩
  | ⟨5, _⟩ => ⟨row481, checked481⟩
  | ⟨6, _⟩ => ⟨row482, checked482⟩
  | ⟨7, _⟩ => ⟨row483, checked483⟩
  | ⟨8, _⟩ => ⟨row484, checked484⟩
  | ⟨9, _⟩ => ⟨row485, checked485⟩
  | ⟨10, _⟩ => ⟨row486, checked486⟩
  | ⟨11, _⟩ => ⟨row487, checked487⟩
  | ⟨12, _⟩ => ⟨row488, checked488⟩
  | ⟨13, _⟩ => ⟨row489, checked489⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
