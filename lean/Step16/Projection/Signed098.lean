module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2456909/2500000), (15047251/10000000), (2681951/1000000)⟩],
    .empty⟩

theorem checked1372 : row1372.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row1373 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2455849/2500000), (15015891/10000000), (668587/250000)⟩],
    .empty⟩

theorem checked1373 : row1373.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row1374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4897427/5000000), (297637/200000), (26643879/10000000)⟩],
    .empty⟩

theorem checked1374 : row1374.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row1375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9788053/10000000), (461247/312500), (5312519/2000000)⟩],
    .empty⟩

theorem checked1375 : row1375.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row1376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9779983/10000000), (3659543/2500000), (41373/15625)⟩],
    .empty⟩

theorem checked1376 : row1376.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row1377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(389509/400000), (7241557/5000000), (26362531/10000000)⟩],
    .empty⟩

theorem checked1377 : row1377.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row1378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9727139/10000000), (448963/312500), (13136823/5000000)⟩],
    .empty⟩

theorem checked1378 : row1378.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row1379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9715309/10000000), (14250699/10000000), (6545571/2500000)⟩],
    .empty⟩

theorem checked1379 : row1379.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row1380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(483983/500000), (14111327/10000000), (26068147/10000000)⟩],
    .empty⟩

theorem checked1380 : row1380.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row1381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9665371/10000000), (13995649/10000000), (12985989/5000000)⟩],
    .empty⟩

theorem checked1381 : row1381.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row1382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2412467/2500000), (2776037/2000000), (5174689/2000000)⟩],
    .empty⟩

theorem checked1382 : row1382.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row1383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9610793/10000000), (858863/625000), (25752507/10000000)⟩],
    .empty⟩

theorem checked1383 : row1383.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row1384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9550747/10000000), (13626847/10000000), (25540727/10000000)⟩],
    .empty⟩

theorem checked1384 : row1384.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row1385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(943681/1000000), (6739987/5000000), (25242063/10000000)⟩],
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

end Sharp.Step16.Projection
