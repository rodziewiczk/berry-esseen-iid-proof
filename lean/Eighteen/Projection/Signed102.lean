module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1428 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1697691/2500000), (15359259/10000000), (22549829/10000000)⟩],
    .empty⟩

theorem checked1428 : row1428.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row1429 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6802147/10000000), (608469/400000), (22504793/10000000)⟩],
    .empty⟩

theorem checked1429 : row1429.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row1430 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6810817/10000000), (2998791/2000000), (22451589/10000000)⟩],
    .empty⟩

theorem checked1430 : row1430.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row1431 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1704189/2500000), (2955289/2000000), (5597597/2500000)⟩],
    .empty⟩

theorem checked1431 : row1431.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row1432 : ProjectionRecord :=
  ⟨.defect,
    [⟨(680163/1000000), (2907103/2000000), (2787631/1250000)⟩],
    .empty⟩

theorem checked1432 : row1432.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row1433 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6802087/10000000), (7159377/5000000), (5556111/2500000)⟩],
    .empty⟩

theorem checked1433 : row1433.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row1434 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6772977/10000000), (1406771/1000000), (11055399/5000000)⟩],
    .empty⟩

theorem checked1434 : row1434.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row1435 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1691989/2500000), (6925987/5000000), (1376217/625000)⟩],
    .empty⟩

theorem checked1435 : row1435.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row1436 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6742219/10000000), (13622837/10000000), (10950629/5000000)⟩],
    .empty⟩

theorem checked1436 : row1436.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row1437 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6731767/10000000), (13416979/10000000), (5448951/2500000)⟩],
    .empty⟩

theorem checked1437 : row1437.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row1438 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6693189/10000000), (1647513/1250000), (1082787/500000)⟩],
    .empty⟩

theorem checked1438 : row1438.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row1439 : ProjectionRecord :=
  ⟨.defect,
    [⟨(667739/1000000), (12975423/10000000), (26921/12500)⟩],
    .empty⟩

theorem checked1439 : row1439.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row1440 : ProjectionRecord :=
  ⟨.defect,
    [⟨(415081/625000), (12749511/10000000), (21392107/10000000)⟩],
    .empty⟩

theorem checked1440 : row1440.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row1441 : ProjectionRecord :=
  ⟨.defect,
    [⟨(818023/1250000), (1568281/1250000), (2627611/1250000)⟩],
    .empty⟩

theorem checked1441 : row1441.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed102 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1428, checked1428⟩
  | ⟨1, _⟩ => ⟨row1429, checked1429⟩
  | ⟨2, _⟩ => ⟨row1430, checked1430⟩
  | ⟨3, _⟩ => ⟨row1431, checked1431⟩
  | ⟨4, _⟩ => ⟨row1432, checked1432⟩
  | ⟨5, _⟩ => ⟨row1433, checked1433⟩
  | ⟨6, _⟩ => ⟨row1434, checked1434⟩
  | ⟨7, _⟩ => ⟨row1435, checked1435⟩
  | ⟨8, _⟩ => ⟨row1436, checked1436⟩
  | ⟨9, _⟩ => ⟨row1437, checked1437⟩
  | ⟨10, _⟩ => ⟨row1438, checked1438⟩
  | ⟨11, _⟩ => ⟨row1439, checked1439⟩
  | ⟨12, _⟩ => ⟨row1440, checked1440⟩
  | ⟨13, _⟩ => ⟨row1441, checked1441⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
