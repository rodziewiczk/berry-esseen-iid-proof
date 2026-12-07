module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9145853/10000000), (14937757/10000000), (1670291/625000)⟩],
    .empty⟩

theorem checked1372 : row1372.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row1373 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4570899/5000000), (14906679/10000000), (26648873/10000000)⟩],
    .empty⟩

theorem checked1373 : row1373.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row1374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1823259/2000000), (4617/3125), (5310157/2000000)⟩],
    .empty⟩

theorem checked1374 : row1374.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row1375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1821967/2000000), (14652737/10000000), (26469733/10000000)⟩],
    .empty⟩

theorem checked1375 : row1375.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row1376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4551091/5000000), (14531443/10000000), (13193043/5000000)⟩],
    .empty⟩

theorem checked1376 : row1376.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row1377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1133067/1250000), (7191539/5000000), (26272073/10000000)⟩],
    .empty⟩

theorem checked1377 : row1377.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row1378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9054521/10000000), (2853409/2000000), (26183401/10000000)⟩],
    .empty⟩

theorem checked1378 : row1378.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row1379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9043337/10000000), (3537799/2500000), (3261531/1250000)⟩],
    .empty⟩

theorem checked1379 : row1379.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row1380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9011129/10000000), (350337/250000), (519591/200000)⟩],
    .empty⟩

theorem checked1380 : row1380.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row1381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2249409/2500000), (1737259/1250000), (12941789/5000000)⟩],
    .empty⟩

theorem checked1381 : row1381.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row1382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2245751/2500000), (13782879/10000000), (6446309/2500000)⟩],
    .empty⟩

theorem checked1382 : row1382.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row1383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2236891/2500000), (13646143/10000000), (25665703/10000000)⟩],
    .empty⟩

theorem checked1383 : row1383.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row1384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2222771/2500000), (13531457/10000000), (1590871/625000)⟩],
    .empty⟩

theorem checked1384 : row1384.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row1385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1757209/2000000), (6693497/5000000), (5031419/2000000)⟩],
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

end Sharp.Seventeen.Projection
