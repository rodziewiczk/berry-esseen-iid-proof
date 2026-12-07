module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1078 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2140769/5000000), (7256183/5000000), (3563953/2500000)⟩],
    .empty⟩

theorem checked1078 : row1078.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1079 : ProjectionRecord :=
  ⟨.defect,
    [⟨(85059/200000), (1796283/1250000), (7160543/5000000)⟩],
    .empty⟩

theorem checked1079 : row1079.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1080 : ProjectionRecord :=
  ⟨.defect,
    [⟨(428833/1000000), (7085061/5000000), (2881851/2000000)⟩],
    .empty⟩

theorem checked1080 : row1080.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1081 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4305181/10000000), (3484401/2500000), (3614201/2500000)⟩],
    .empty⟩

theorem checked1081 : row1081.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1082 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2147269/5000000), (6836283/5000000), (2892879/2000000)⟩],
    .empty⟩

theorem checked1082 : row1082.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1083 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4307773/10000000), (13439161/10000000), (14494897/10000000)⟩],
    .empty⟩

theorem checked1083 : row1083.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1084 : ProjectionRecord :=
  ⟨.defect,
    [⟨(269941/625000), (13205477/10000000), (1814613/1250000)⟩],
    .empty⟩

theorem checked1084 : row1084.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1085 : ProjectionRecord :=
  ⟨.defect,
    [⟨(270519/625000), (12971599/10000000), (1453051/1000000)⟩],
    .empty⟩

theorem checked1085 : row1085.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1086 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1083861/2500000), (6368807/5000000), (2907163/2000000)⟩,
     ⟨(2696589/10000000), (858181/1250000), (1682041/2000000)⟩],
    .empty⟩

theorem checked1086 : row1086.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1087 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4340413/10000000), (12503609/10000000), (3633231/2500000)⟩,
     ⟨(2684079/10000000), (6727057/10000000), (8385431/10000000)⟩],
    .empty⟩

theorem checked1087 : row1087.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1088 : ProjectionRecord :=
  ⟨.defect,
    [⟨(868631/2000000), (12269673/10000000), (7260973/5000000)⟩,
     ⟨(1335749/5000000), (658953/1000000), (8357241/10000000)⟩],
    .empty⟩

theorem checked1088 : row1088.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1089 : ProjectionRecord :=
  ⟨.defect,
    [⟨(172303/400000), (11991411/10000000), (14460439/10000000)⟩,
     ⟨(531321/2000000), (322469/500000), (8317463/10000000)⟩],
    .empty⟩

theorem checked1089 : row1089.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1090 : ProjectionRecord :=
  ⟨.defect,
    [⟨(866433/2000000), (1181501/1000000), (14487281/10000000)⟩,
     ⟨(666709/2500000), (1269611/2000000), (8316257/10000000)⟩],
    .empty⟩

theorem checked1090 : row1090.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1091 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4337791/10000000), (11691237/10000000), (1809057/1250000)⟩],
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

end Sharp.Step15.Projection
