module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(548189/1000000), (15479813/10000000), (3696057/2000000)⟩],
    .empty⟩

theorem checked1484 : row1484.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5506053/10000000), (7642741/5000000), (9251003/5000000)⟩],
    .empty⟩

theorem checked1485 : row1485.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5526797/10000000), (7505911/5000000), (18510497/10000000)⟩],
    .empty⟩

theorem checked1486 : row1486.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5523189/10000000), (3677823/2500000), (924091/500000)⟩],
    .empty⟩

theorem checked1487 : row1487.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2768387/5000000), (14437173/10000000), (1846477/1000000)⟩],
    .empty⟩

theorem checked1488 : row1488.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(173333/312500), (7081513/5000000), (3687051/2000000)⟩],
    .empty⟩

theorem checked1489 : row1489.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5552771/10000000), (6944493/5000000), (2299193/1250000)⟩],
    .empty⟩

theorem checked1490 : row1490.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(345903/625000), (1358873/1000000), (18316433/10000000)⟩],
    .empty⟩

theorem checked1491 : row1491.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(553291/1000000), (13315287/10000000), (9125623/5000000)⟩],
    .empty⟩

theorem checked1492 : row1492.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5497203/10000000), (260133/200000), (1814039/1000000)⟩],
    .empty⟩

theorem checked1493 : row1493.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1371987/2500000), (12745361/10000000), (9026407/5000000)⟩],
    .empty⟩

theorem checked1494 : row1494.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5454603/10000000), (12459499/10000000), (1793159/1000000)⟩],
    .empty⟩

theorem checked1495 : row1495.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(217507/400000), (6099713/5000000), (17822619/10000000)⟩],
    .empty⟩

theorem checked1496 : row1496.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5332553/10000000), (11904271/10000000), (17488087/10000000)⟩],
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

end Sharp.Seventeen.Projection
