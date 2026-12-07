module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1092 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3413483/10000000), (7044019/5000000), (13082699/10000000)⟩],
    .empty⟩

theorem checked1092 : row1092.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1093 : ProjectionRecord :=
  ⟨.defect,
    [⟨(847483/2500000), (6978111/5000000), (2631889/2000000)⟩],
    .empty⟩

theorem checked1093 : row1093.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1094 : ProjectionRecord :=
  ⟨.defect,
    [⟨(668963/2000000), (2744957/2000000), (3306783/2500000)⟩],
    .empty⟩

theorem checked1094 : row1094.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1095 : ProjectionRecord :=
  ⟨.defect,
    [⟨(65991/200000), (13492489/10000000), (13285797/10000000)⟩],
    .empty⟩

theorem checked1095 : row1095.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1096 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3272213/10000000), (414357/312500), (1333549/1000000)⟩],
    .empty⟩

theorem checked1096 : row1096.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1097 : ProjectionRecord :=
  ⟨.defect,
    [⟨(328361/1000000), (13025679/10000000), (836017/625000)⟩],
    .empty⟩

theorem checked1097 : row1097.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1098 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3293387/10000000), (2558269/2000000), (13408213/10000000)⟩],
    .empty⟩

theorem checked1098 : row1098.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1099 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3301461/10000000), (3139129/2500000), (2686279/2000000)⟩],
    .empty⟩

theorem checked1099 : row1099.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1100 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1653879/5000000), (2464257/2000000), (2689181/2000000)⟩],
    .empty⟩

theorem checked1100 : row1100.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1101 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1656107/5000000), (1208697/1000000), (1681481/1250000)⟩],
    .empty⟩

theorem checked1101 : row1101.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1102 : ProjectionRecord :=
  ⟨.defect,
    [⟨(333533/1000000), (11899607/10000000), (3373607/2500000)⟩],
    .empty⟩

theorem checked1102 : row1102.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1103 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1685099/5000000), (2943557/2500000), (13608269/10000000)⟩],
    .empty⟩

theorem checked1103 : row1103.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row1104 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3376163/10000000), (2902129/2500000), (854709/625000)⟩],
    .empty⟩

theorem checked1104 : row1104.check Seed.band02.val.rho (Seed.band02.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row1105 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(422827/1250000), (2296441/2000000), (13666279/10000000)⟩],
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

end Sharp.Seventeen.Projection
