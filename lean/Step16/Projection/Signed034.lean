module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6350881/10000000), (13491337/10000000), (5113759/2500000)⟩],
    .empty⟩

theorem checked476 : row476.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row477 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6352099/10000000), (3369061/2500000), (5109397/2500000)⟩],
    .empty⟩

theorem checked477 : row477.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3176509/5000000), (673017/500000), (20419201/10000000)⟩],
    .empty⟩

theorem checked478 : row478.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1588409/2500000), (3347953/2500000), (509997/250000)⟩],
    .empty⟩

theorem checked479 : row479.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(198561/312500), (133203/100000), (1273727/625000)⟩],
    .empty⟩

theorem checked480 : row480.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(397123/625000), (13248871/10000000), (20358463/10000000)⟩],
    .empty⟩

theorem checked481 : row481.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1581731/2500000), (6571559/5000000), (20306397/10000000)⟩],
    .empty⟩

theorem checked482 : row482.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1265267/2000000), (6535941/5000000), (4056689/2000000)⟩],
    .empty⟩

theorem checked483 : row483.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1581361/2500000), (13000737/10000000), (20259591/10000000)⟩],
    .empty⟩

theorem checked484 : row484.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6324251/10000000), (101031/78125), (505871/250000)⟩],
    .empty⟩

theorem checked485 : row485.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1580689/2500000), (6432023/5000000), (20209201/10000000)⟩],
    .empty⟩

theorem checked486 : row486.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(31579/50000), (12796199/10000000), (403303/200000)⟩],
    .empty⟩

theorem checked487 : row487.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3144847/5000000), (3182107/2500000), (250701/125000)⟩],
    .empty⟩

theorem checked488 : row488.check Seed.band01.val.rho (Seed.band01.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6242767/10000000), (6317703/5000000), (4980801/2500000)⟩],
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

end Sharp.Step16.Projection
