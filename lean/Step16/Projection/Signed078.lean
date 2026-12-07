module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1092 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3715633/10000000), (7106567/5000000), (660571/500000)⟩],
    .empty⟩

theorem checked1092 : row1092.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1093 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3690541/10000000), (14081099/10000000), (2657443/2000000)⟩],
    .empty⟩

theorem checked1093 : row1093.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1094 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3642491/10000000), (13849817/10000000), (667699/500000)⟩],
    .empty⟩

theorem checked1094 : row1094.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1095 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1797139/5000000), (1702211/1250000), (6705877/5000000)⟩],
    .empty⟩

theorem checked1095 : row1095.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1096 : ProjectionRecord :=
  ⟨.defect,
    [⟨(445663/1250000), (16731/12500), (6730293/5000000)⟩],
    .empty⟩

theorem checked1096 : row1096.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1097 : ProjectionRecord :=
  ⟨.defect,
    [⟨(894349/2500000), (3287811/2500000), (13500539/10000000)⟩],
    .empty⟩

theorem checked1097 : row1097.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1098 : ProjectionRecord :=
  ⟨.defect,
    [⟨(896941/2500000), (12917109/10000000), (3382921/2500000)⟩],
    .empty⟩

theorem checked1098 : row1098.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1099 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22477/62500), (1585311/1250000), (13554103/10000000)⟩],
    .empty⟩

theorem checked1099 : row1099.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3602983/10000000), (12447473/10000000), (3391971/2500000)⟩],
    .empty⟩

theorem checked1100 : row1100.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(450961/1250000), (12213377/10000000), (13573133/10000000)⟩],
    .empty⟩

theorem checked1101 : row1101.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3632343/10000000), (12026091/10000000), (2722991/2000000)⟩],
    .empty⟩

theorem checked1102 : row1102.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(366953/1000000), (5950529/5000000), (6864149/5000000)⟩,
     ⟨(2197263/10000000), (384789/625000), (7718031/10000000)⟩],
    .empty⟩

theorem checked1103 : row1103.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row1104 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3673751/10000000), (2345741/2000000), (6896207/5000000)⟩],
    .empty⟩

theorem checked1104 : row1104.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row1105 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3680681/10000000), (11601689/10000000), (13783319/10000000)⟩],
    .empty⟩

theorem checked1105 : row1105.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed078 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1092, checked1092⟩
  | ⟨1, _⟩ => ⟨row1093, checked1093⟩
  | ⟨2, _⟩ => ⟨row1094, checked1094⟩
  | ⟨3, _⟩ => ⟨row1095, checked1095⟩
  | ⟨4, _⟩ => ⟨row1096, checked1096⟩
  | ⟨5, _⟩ => ⟨row1097, checked1097⟩
  | ⟨6, _⟩ => ⟨row1098, checked1098⟩
  | ⟨7, _⟩ => ⟨row1099, checked1099⟩
  | ⟨8, _⟩ => ⟨row1100, checked1100⟩
  | ⟨9, _⟩ => ⟨row1101, checked1101⟩
  | ⟨10, _⟩ => ⟨row1102, checked1102⟩
  | ⟨11, _⟩ => ⟨row1103, checked1103⟩
  | ⟨12, _⟩ => ⟨row1104, checked1104⟩
  | ⟨13, _⟩ => ⟨row1105, checked1105⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
