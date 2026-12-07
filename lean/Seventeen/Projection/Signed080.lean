module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3242863/10000000), (13986699/10000000), (2893993/2500000)⟩],
    .empty⟩

theorem checked1120 : row1120.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row1121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(805829/2500000), (693837/500000), (11671479/10000000)⟩],
    .empty⟩

theorem checked1121 : row1121.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row1122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(80117/250000), (2738619/2000000), (2950371/2500000)⟩],
    .empty⟩

theorem checked1122 : row1122.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row1123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3158507/10000000), (6733939/5000000), (11879343/10000000)⟩],
    .empty⟩

theorem checked1123 : row1123.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row1124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3112051/10000000), (6620659/5000000), (11948509/10000000)⟩],
    .empty⟩

theorem checked1124 : row1124.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row1125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3065371/10000000), (1301351/1000000), (12008989/10000000)⟩],
    .empty⟩

theorem checked1125 : row1125.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row1126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1515727/5000000), (12808123/10000000), (6039499/5000000)⟩],
    .empty⟩

theorem checked1126 : row1126.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row1127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1508677/5000000), (6347053/5000000), (12234457/10000000)⟩],
    .empty⟩

theorem checked1127 : row1127.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row1128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(600603/2000000), (393169/312500), (309691/250000)⟩],
    .empty⟩

theorem checked1128 : row1128.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row1129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3004603/10000000), (12464561/10000000), (3133219/2500000)⟩],
    .empty⟩

theorem checked1129 : row1129.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row1130 : ProjectionRecord :=
  ⟨.defect,
    [⟨(608449/2000000), (12343669/10000000), (6335027/5000000)⟩,
     ⟨(1813293/10000000), (6111853/10000000), (3525759/5000000)⟩],
    .empty⟩

theorem checked1130 : row1130.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row1131 : ProjectionRecord :=
  ⟨.defect,
    [⟨(307849/1000000), (6109423/5000000), (12799073/10000000)⟩,
     ⟨(915403/5000000), (3012649/5000000), (7083317/10000000)⟩],
    .empty⟩

theorem checked1131 : row1131.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row1132 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3113247/10000000), (12090207/10000000), (2583969/2000000)⟩],
    .empty⟩

theorem checked1132 : row1132.check Seed.band02.val.rho (Seed.band02.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row1133 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3124819/10000000), (95663/80000), (6466397/5000000)⟩],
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

end Sharp.Seventeen.Projection
