module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1078 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1786841/5000000), (14172701/10000000), (2786687/2000000)⟩],
    .empty⟩

theorem checked1078 : row1078.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1079 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3550639/10000000), (7020371/5000000), (13998683/10000000)⟩],
    .empty⟩

theorem checked1079 : row1079.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1080 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1780047/5000000), (107922/78125), (3513677/2500000)⟩],
    .empty⟩

theorem checked1080 : row1080.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1081 : ProjectionRecord :=
  ⟨.defect,
    [⟨(111693/312500), (1698307/1250000), (14101573/10000000)⟩],
    .empty⟩

theorem checked1081 : row1081.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1082 : ProjectionRecord :=
  ⟨.defect,
    [⟨(28693/80000), (13358153/10000000), (14139353/10000000)⟩],
    .empty⟩

theorem checked1082 : row1082.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1083 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3597349/10000000), (13129197/10000000), (14168131/10000000)⟩],
    .empty⟩

theorem checked1083 : row1083.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1084 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3606267/10000000), (12899681/10000000), (14188001/10000000)⟩],
    .empty⟩

theorem checked1084 : row1084.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1085 : ProjectionRecord :=
  ⟨.defect,
    [⟨(722661/2000000), (12669697/10000000), (14199061/10000000)⟩],
    .empty⟩

theorem checked1085 : row1085.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1086 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1809201/5000000), (12439341/10000000), (7100709/5000000)⟩],
    .empty⟩

theorem checked1086 : row1086.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1087 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3621503/10000000), (12208707/10000000), (14195183/10000000)⟩],
    .empty⟩

theorem checked1087 : row1087.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1088 : ProjectionRecord :=
  ⟨.defect,
    [⟨(359537/1000000), (11937451/10000000), (7071439/5000000)⟩],
    .empty⟩

theorem checked1088 : row1088.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1089 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3594353/10000000), (292911/250000), (441249/312500)⟩],
    .empty⟩

theorem checked1089 : row1089.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1090 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1807117/5000000), (1443319/1250000), (7071163/5000000)⟩],
    .empty⟩

theorem checked1090 : row1090.check Seed.band02.val.rho (Seed.band02.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1091 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1808263/5000000), (114249/100000), (1764587/1250000)⟩],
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

end Sharp.Seventeen.Projection
