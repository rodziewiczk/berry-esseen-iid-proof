module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1483343/2500000), (15609791/10000000), (18605883/10000000)⟩],
    .empty⟩

theorem checked1484 : row1484.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1192247/2000000), (7705619/5000000), (9316911/5000000)⟩],
    .empty⟩

theorem checked1485 : row1485.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2992819/5000000), (1892189/1250000), (18648927/10000000)⟩],
    .empty⟩

theorem checked1486 : row1486.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1196553/2000000), (7417673/5000000), (2328223/1250000)⟩],
    .empty⟩

theorem checked1487 : row1487.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1199977/2000000), (14561187/10000000), (18616113/10000000)⟩],
    .empty⟩

theorem checked1488 : row1488.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6013219/10000000), (14287011/10000000), (18594331/10000000)⟩],
    .empty⟩

theorem checked1489 : row1489.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6022693/10000000), (14012951/10000000), (4640173/2500000)⟩],
    .empty⟩

theorem checked1490 : row1490.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1200957/2000000), (6855561/5000000), (3698117/2000000)⟩],
    .empty⟩

theorem checked1491 : row1491.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6006379/10000000), (13437677/10000000), (460853/250000)⟩],
    .empty⟩

theorem checked1492 : row1492.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3001993/5000000), (52659/40000), (18366557/10000000)⟩],
    .empty⟩

theorem checked1493 : row1493.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5963029/10000000), (6430219/5000000), (4562981/2500000)⟩],
    .empty⟩

theorem checked1494 : row1494.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(744079/1250000), (12599689/10000000), (18163071/10000000)⟩],
    .empty⟩

theorem checked1495 : row1495.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1496 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1478807/2500000), (12313009/10000000), (3607971/2000000)⟩],
    .empty⟩

theorem checked1496 : row1496.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1497 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1459511/2500000), (12053753/10000000), (17751347/10000000)⟩],
    .empty⟩

theorem checked1497 : row1497.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed106 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1484, checked1484⟩
  | ⟨1, _⟩ => ⟨row1485, checked1485⟩
  | ⟨2, _⟩ => ⟨row1486, checked1486⟩
  | ⟨3, _⟩ => ⟨row1487, checked1487⟩
  | ⟨4, _⟩ => ⟨row1488, checked1488⟩
  | ⟨5, _⟩ => ⟨row1489, checked1489⟩
  | ⟨6, _⟩ => ⟨row1490, checked1490⟩
  | ⟨7, _⟩ => ⟨row1491, checked1491⟩
  | ⟨8, _⟩ => ⟨row1492, checked1492⟩
  | ⟨9, _⟩ => ⟨row1493, checked1493⟩
  | ⟨10, _⟩ => ⟨row1494, checked1494⟩
  | ⟨11, _⟩ => ⟨row1495, checked1495⟩
  | ⟨12, _⟩ => ⟨row1496, checked1496⟩
  | ⟨13, _⟩ => ⟨row1497, checked1497⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
