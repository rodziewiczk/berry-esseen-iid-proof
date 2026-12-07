module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(750129/2500000), (13885427/10000000), (11468279/10000000)⟩],
    .empty⟩

theorem checked1120 : row1120.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row1121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2982099/10000000), (43049/31250), (2890773/2500000)⟩],
    .empty⟩

theorem checked1121 : row1121.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row1122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(740719/2500000), (13589581/10000000), (11691527/10000000)⟩],
    .empty⟩

theorem checked1122 : row1122.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row1123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1459681/5000000), (2672833/2000000), (11770179/10000000)⟩],
    .empty⟩

theorem checked1123 : row1123.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row1124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(575117/2000000), (821087/625000), (2368023/2000000)⟩],
    .empty⟩

theorem checked1124 : row1124.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row1125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2831601/10000000), (3227339/2500000), (11901341/10000000)⟩],
    .empty⟩

theorem checked1125 : row1125.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row1126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(279961/1000000), (6351927/5000000), (11972189/10000000)⟩],
    .empty⟩

theorem checked1126 : row1126.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row1127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2786263/10000000), (6294767/5000000), (12128293/10000000)⟩],
    .empty⟩

theorem checked1127 : row1127.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row1128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1386347/5000000), (12476503/10000000), (12282067/10000000)⟩],
    .empty⟩

theorem checked1128 : row1128.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row1129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2774009/10000000), (3089829/2500000), (6213933/5000000)⟩],
    .empty⟩

theorem checked1129 : row1129.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row1130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2809449/10000000), (6119041/5000000), (6282789/5000000)⟩],
    .empty⟩

theorem checked1130 : row1130.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row1131 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2843573/10000000), (6056457/5000000), (198361/156250)⟩],
    .empty⟩

theorem checked1131 : row1131.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row1132 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(575259/2000000), (1497991/1250000), (3204089/2500000)⟩],
    .empty⟩

theorem checked1132 : row1132.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row1133 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2887159/10000000), (9481/8000), (12829419/10000000)⟩],
    .empty⟩

theorem checked1133 : row1133.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed080 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1120, checked1120⟩
  | ⟨1, _⟩ => ⟨row1121, checked1121⟩
  | ⟨2, _⟩ => ⟨row1122, checked1122⟩
  | ⟨3, _⟩ => ⟨row1123, checked1123⟩
  | ⟨4, _⟩ => ⟨row1124, checked1124⟩
  | ⟨5, _⟩ => ⟨row1125, checked1125⟩
  | ⟨6, _⟩ => ⟨row1126, checked1126⟩
  | ⟨7, _⟩ => ⟨row1127, checked1127⟩
  | ⟨8, _⟩ => ⟨row1128, checked1128⟩
  | ⟨9, _⟩ => ⟨row1129, checked1129⟩
  | ⟨10, _⟩ => ⟨row1130, checked1130⟩
  | ⟨11, _⟩ => ⟨row1131, checked1131⟩
  | ⟨12, _⟩ => ⟨row1132, checked1132⟩
  | ⟨13, _⟩ => ⟨row1133, checked1133⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
