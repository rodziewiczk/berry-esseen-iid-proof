module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(342271/400000), (742361/500000), (26646151/10000000)⟩],
    .empty⟩

theorem checked1372 : row1372.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row1373 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2138223/2500000), (14816377/10000000), (13285287/5000000)⟩],
    .empty⟩

theorem checked1373 : row1373.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row1374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(213247/250000), (7342797/5000000), (6618441/2500000)⟩],
    .empty⟩

theorem checked1374 : row1374.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row1375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8523729/10000000), (14564171/10000000), (6598227/2500000)⟩],
    .empty⟩

theorem checked1375 : row1375.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row1376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4258227/5000000), (14446763/10000000), (6577363/2500000)⟩],
    .empty⟩

theorem checked1376 : row1376.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row1377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8482621/10000000), (14300539/10000000), (13098661/5000000)⟩],
    .empty⟩

theorem checked1377 : row1377.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row1378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8473119/10000000), (14184731/10000000), (2610883/1000000)⟩],
    .empty⟩

theorem checked1378 : row1378.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row1379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2115629/2500000), (14069109/10000000), (6504463/2500000)⟩],
    .empty⟩

theorem checked1379 : row1379.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row1380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2108289/2500000), (13932797/10000000), (404787/156250)⟩],
    .empty⟩

theorem checked1380 : row1380.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row1381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8420377/10000000), (13817617/10000000), (12905281/5000000)⟩],
    .empty⟩

theorem checked1381 : row1381.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row1382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2101631/2500000), (2740531/2000000), (25712383/10000000)⟩],
    .empty⟩

theorem checked1382 : row1382.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row1383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4187053/5000000), (13567309/10000000), (5118807/2000000)⟩],
    .empty⟩

theorem checked1383 : row1383.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row1384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1040099/1250000), (2690571/2000000), (12691141/5000000)⟩],
    .empty⟩

theorem checked1384 : row1384.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row1385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4111681/5000000), (6655239/5000000), (1003481/400000)⟩],
    .empty⟩

theorem checked1385 : row1385.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed098 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1372, checked1372⟩
  | ⟨1, _⟩ => ⟨row1373, checked1373⟩
  | ⟨2, _⟩ => ⟨row1374, checked1374⟩
  | ⟨3, _⟩ => ⟨row1375, checked1375⟩
  | ⟨4, _⟩ => ⟨row1376, checked1376⟩
  | ⟨5, _⟩ => ⟨row1377, checked1377⟩
  | ⟨6, _⟩ => ⟨row1378, checked1378⟩
  | ⟨7, _⟩ => ⟨row1379, checked1379⟩
  | ⟨8, _⟩ => ⟨row1380, checked1380⟩
  | ⟨9, _⟩ => ⟨row1381, checked1381⟩
  | ⟨10, _⟩ => ⟨row1382, checked1382⟩
  | ⟨11, _⟩ => ⟨row1383, checked1383⟩
  | ⟨12, _⟩ => ⟨row1384, checked1384⟩
  | ⟨13, _⟩ => ⟨row1385, checked1385⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
