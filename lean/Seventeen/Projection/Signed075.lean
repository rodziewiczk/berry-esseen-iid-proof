module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4224881/10000000), (7223179/5000000), (7881929/5000000)⟩],
    .empty⟩

theorem checked1050 : row1050.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row1051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4240971/10000000), (1788209/1250000), (3160377/2000000)⟩],
    .empty⟩

theorem checked1051 : row1051.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row1052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4255347/10000000), (14081897/10000000), (3957827/2500000)⟩],
    .empty⟩

theorem checked1052 : row1052.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row1053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1062063/2500000), (13830243/10000000), (15826109/10000000)⟩],
    .empty⟩

theorem checked1053 : row1053.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row1054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2129489/5000000), (106297/78125), (7919383/5000000)⟩],
    .empty⟩

theorem checked1054 : row1054.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row1055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(853557/2000000), (13381697/10000000), (25349/16000)⟩],
    .empty⟩

theorem checked1055 : row1055.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row1056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2137309/5000000), (164467/125000), (7919649/5000000)⟩],
    .empty⟩

theorem checked1056 : row1056.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row1057 : ProjectionRecord :=
  ⟨.defect,
    [⟨(534929/1250000), (6466541/5000000), (3956851/2500000)⟩],
    .empty⟩

theorem checked1057 : row1057.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row1058 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4282189/10000000), (12708941/10000000), (15807563/10000000)⟩],
    .empty⟩

theorem checked1058 : row1058.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row1059 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2127833/5000000), (12446283/10000000), (1968087/1250000)⟩],
    .empty⟩

theorem checked1059 : row1059.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row1060 : ProjectionRecord :=
  ⟨.defect,
    [⟨(212711/500000), (12225359/10000000), (7854729/5000000)⟩],
    .empty⟩

theorem checked1060 : row1060.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row1061 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4250641/10000000), (3002861/2500000), (7833319/5000000)⟩],
    .empty⟩

theorem checked1061 : row1061.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row1062 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2641/6250), (2354251/2000000), (1559153/1000000)⟩],
    .empty⟩

theorem checked1062 : row1062.check Seed.band02.val.rho (Seed.band02.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row1063 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2092461/5000000), (462319/400000), (15407427/10000000)⟩],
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

end Sharp.Seventeen.Projection
