module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2549593/5000000), (7687621/5000000), (9191031/5000000)⟩],
    .empty⟩

theorem checked1484 : row1484.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(204879/400000), (15181223/10000000), (18404569/10000000)⟩],
    .empty⟩

theorem checked1485 : row1485.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5141539/10000000), (7453861/5000000), (18413813/10000000)⟩],
    .empty⟩

theorem checked1486 : row1486.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1284819/2500000), (14608707/10000000), (18387127/10000000)⟩],
    .empty⟩

theorem checked1487 : row1487.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5152087/10000000), (2866949/2000000), (18370757/10000000)⟩],
    .empty⟩

theorem checked1488 : row1488.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1290351/2500000), (3515189/2500000), (18341893/10000000)⟩],
    .empty⟩

theorem checked1489 : row1489.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5167169/10000000), (3446719/2500000), (5719/3125)⟩],
    .empty⟩

theorem checked1490 : row1490.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(643877/1250000), (3372031/2500000), (4556377/2500000)⟩],
    .empty⟩

theorem checked1491 : row1491.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2574783/5000000), (103241/78125), (18160873/10000000)⟩],
    .empty⟩

theorem checked1492 : row1492.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(639707/1250000), (12912567/10000000), (18052469/10000000)⟩],
    .empty⟩

theorem checked1493 : row1493.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1277233/2500000), (12651469/10000000), (898269/500000)⟩],
    .empty⟩

theorem checked1494 : row1494.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(507859/1000000), (12367079/10000000), (8922903/5000000)⟩],
    .empty⟩

theorem checked1495 : row1495.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1265659/2500000), (12107213/10000000), (17737263/10000000)⟩],
    .empty⟩

theorem checked1496 : row1496.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(993053/2000000), (5907157/5000000), (17404629/10000000)⟩],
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

end Sharp.Eighteen.Projection
