module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1145819/2500000), (2914343/2000000), (1985973/1250000)⟩],
    .empty⟩

theorem checked1050 : row1050.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(920353/2000000), (2885543/2000000), (1991311/1250000)⟩],
    .empty⟩

theorem checked1051 : row1051.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(230927/500000), (14204009/10000000), (3991217/2500000)⟩],
    .empty⟩

theorem checked1052 : row1052.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1158379/2500000), (13980073/10000000), (1998877/1250000)⟩],
    .empty⟩

theorem checked1053 : row1053.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(578031/1250000), (2745341/2000000), (15981543/10000000)⟩],
    .empty⟩

theorem checked1054 : row1054.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2317703/5000000), (6751243/5000000), (15991669/10000000)⟩],
    .empty⟩

theorem checked1055 : row1055.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4644561/10000000), (13278259/10000000), (799693/500000)⟩],
    .empty⟩

theorem checked1056 : row1056.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1057 : ProjectionRecord :=
  ⟨.defect,
    [⟨(232583/500000), (130541/100000), (7994113/5000000)⟩],
    .empty⟩

theorem checked1057 : row1057.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1058 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4656659/10000000), (2566017/2000000), (15974881/10000000)⟩],
    .empty⟩

theorem checked1058 : row1058.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1059 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4659517/10000000), (12606291/10000000), (797697/500000)⟩],
    .empty⟩

theorem checked1059 : row1059.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1060 : ProjectionRecord :=
  ⟨.defect,
    [⟨(231453/500000), (2468293/2000000), (1986021/1250000)⟩],
    .empty⟩

theorem checked1060 : row1060.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1061 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4627551/10000000), (6062701/5000000), (15852523/10000000)⟩,
     ⟨(300681/1000000), (1720531/2500000), (46107/50000)⟩],
    .empty⟩

theorem checked1061 : row1061.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1062 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4623827/10000000), (372247/312500), (15809629/10000000)⟩],
    .empty⟩

theorem checked1062 : row1062.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1063 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2280511/5000000), (1458831/1250000), (15608497/10000000)⟩],
    .empty⟩

theorem checked1063 : row1063.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed075 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1050, checked1050⟩
  | ⟨1, _⟩ => ⟨row1051, checked1051⟩
  | ⟨2, _⟩ => ⟨row1052, checked1052⟩
  | ⟨3, _⟩ => ⟨row1053, checked1053⟩
  | ⟨4, _⟩ => ⟨row1054, checked1054⟩
  | ⟨5, _⟩ => ⟨row1055, checked1055⟩
  | ⟨6, _⟩ => ⟨row1056, checked1056⟩
  | ⟨7, _⟩ => ⟨row1057, checked1057⟩
  | ⟨8, _⟩ => ⟨row1058, checked1058⟩
  | ⟨9, _⟩ => ⟨row1059, checked1059⟩
  | ⟨10, _⟩ => ⟨row1060, checked1060⟩
  | ⟨11, _⟩ => ⟨row1061, checked1061⟩
  | ⟨12, _⟩ => ⟨row1062, checked1062⟩
  | ⟨13, _⟩ => ⟨row1063, checked1063⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
