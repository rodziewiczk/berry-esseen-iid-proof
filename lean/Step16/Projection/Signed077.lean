module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1078 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3887283/10000000), (14299657/10000000), (3515797/2500000)⟩],
    .empty⟩

theorem checked1078 : row1078.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1079 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1931041/5000000), (7082141/5000000), (14133021/10000000)⟩],
    .empty⟩

theorem checked1079 : row1079.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1080 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3875961/10000000), (696887/500000), (1419393/1000000)⟩],
    .empty⟩

theorem checked1080 : row1080.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1081 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3892401/10000000), (6855191/5000000), (3561493/2500000)⟩],
    .empty⟩

theorem checked1081 : row1081.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1082 : ProjectionRecord :=
  ⟨.defect,
    [⟨(976803/2500000), (6741149/5000000), (14289213/10000000)⟩],
    .empty⟩

theorem checked1082 : row1082.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1083 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3920293/10000000), (6626789/5000000), (14323731/10000000)⟩],
    .empty⟩

theorem checked1083 : row1083.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1084 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3931553/10000000), (2604863/2000000), (14349609/10000000)⟩],
    .empty⟩

theorem checked1084 : row1084.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1085 : ProjectionRecord :=
  ⟨.defect,
    [⟨(246307/625000), (63973/50000), (14366939/10000000)⟩],
    .empty⟩

theorem checked1085 : row1085.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1086 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3948297/10000000), (12564527/10000000), (14375819/10000000)⟩],
    .empty⟩

theorem checked1086 : row1086.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1087 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1976823/5000000), (770887/625000), (7188177/5000000)⟩],
    .empty⟩

theorem checked1087 : row1087.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1088 : ProjectionRecord :=
  ⟨.defect,
    [⟨(791381/2000000), (1210369/1000000), (14368651/10000000)⟩],
    .empty⟩

theorem checked1088 : row1088.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1089 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3926889/10000000), (2366933/2000000), (7156521/5000000)⟩,
     ⟨(2425747/10000000), (6345393/10000000), (8160417/10000000)⟩],
    .empty⟩

theorem checked1089 : row1089.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1090 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1975227/5000000), (11664929/10000000), (7171459/5000000)⟩],
    .empty⟩

theorem checked1090 : row1090.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1091 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(988871/2500000), (1154367/1000000), (57309/40000)⟩],
    .empty⟩

theorem checked1091 : row1091.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed077 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1078, checked1078⟩
  | ⟨1, _⟩ => ⟨row1079, checked1079⟩
  | ⟨2, _⟩ => ⟨row1080, checked1080⟩
  | ⟨3, _⟩ => ⟨row1081, checked1081⟩
  | ⟨4, _⟩ => ⟨row1082, checked1082⟩
  | ⟨5, _⟩ => ⟨row1083, checked1083⟩
  | ⟨6, _⟩ => ⟨row1084, checked1084⟩
  | ⟨7, _⟩ => ⟨row1085, checked1085⟩
  | ⟨8, _⟩ => ⟨row1086, checked1086⟩
  | ⟨9, _⟩ => ⟨row1087, checked1087⟩
  | ⟨10, _⟩ => ⟨row1088, checked1088⟩
  | ⟨11, _⟩ => ⟨row1089, checked1089⟩
  | ⟨12, _⟩ => ⟨row1090, checked1090⟩
  | ⟨13, _⟩ => ⟨row1091, checked1091⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
