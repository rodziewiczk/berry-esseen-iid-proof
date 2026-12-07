module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1386 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8696177/10000000), (7575707/5000000), (25748021/10000000)⟩],
    .empty⟩

theorem checked1386 : row1386.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row1387 : ProjectionRecord :=
  ⟨.defect,
    [⟨(34779/40000), (15091241/10000000), (12835137/5000000)⟩],
    .empty⟩

theorem checked1387 : row1387.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row1388 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8661321/10000000), (14904319/10000000), (5111739/2000000)⟩],
    .empty⟩

theorem checked1388 : row1388.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row1389 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8656519/10000000), (922093/625000), (25473229/10000000)⟩],
    .empty⟩

theorem checked1389 : row1389.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row1390 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4325021/5000000), (3650747/2500000), (25383961/10000000)⟩],
    .empty⟩

theorem checked1390 : row1390.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row1391 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4310829/5000000), (3607269/2500000), (25271117/10000000)⟩],
    .empty⟩

theorem checked1391 : row1391.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row1392 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8611861/10000000), (14282907/10000000), (25174493/10000000)⟩],
    .empty⟩

theorem checked1392 : row1392.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row1393 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4285807/5000000), (14107229/10000000), (782691/312500)⟩],
    .empty⟩

theorem checked1393 : row1393.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row1394 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2139637/2500000), (2792859/2000000), (24942403/10000000)⟩],
    .empty⟩

theorem checked1394 : row1394.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row1395 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8524003/10000000), (13799407/10000000), (6203963/2500000)⟩],
    .empty⟩

theorem checked1395 : row1395.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row1396 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4253863/5000000), (2731439/2000000), (12352643/5000000)⟩],
    .empty⟩

theorem checked1396 : row1396.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row1397 : ProjectionRecord :=
  ⟨.defect,
    [⟨(848987/1000000), (13515351/10000000), (12295683/5000000)⟩],
    .empty⟩

theorem checked1397 : row1397.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row1398 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8427127/10000000), (13351911/10000000), (24389059/10000000)⟩],
    .empty⟩

theorem checked1398 : row1398.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row1399 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8335137/10000000), (6605453/5000000), (1203461/500000)⟩],
    .empty⟩

theorem checked1399 : row1399.check Seed.band03.val.rho (Seed.band03.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed099 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1386, checked1386⟩
  | ⟨1, _⟩ => ⟨row1387, checked1387⟩
  | ⟨2, _⟩ => ⟨row1388, checked1388⟩
  | ⟨3, _⟩ => ⟨row1389, checked1389⟩
  | ⟨4, _⟩ => ⟨row1390, checked1390⟩
  | ⟨5, _⟩ => ⟨row1391, checked1391⟩
  | ⟨6, _⟩ => ⟨row1392, checked1392⟩
  | ⟨7, _⟩ => ⟨row1393, checked1393⟩
  | ⟨8, _⟩ => ⟨row1394, checked1394⟩
  | ⟨9, _⟩ => ⟨row1395, checked1395⟩
  | ⟨10, _⟩ => ⟨row1396, checked1396⟩
  | ⟨11, _⟩ => ⟨row1397, checked1397⟩
  | ⟨12, _⟩ => ⟨row1398, checked1398⟩
  | ⟨13, _⟩ => ⟨row1399, checked1399⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
