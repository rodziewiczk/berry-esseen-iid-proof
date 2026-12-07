module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1428 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7275417/10000000), (15458029/10000000), (22637757/10000000)⟩],
    .empty⟩

theorem checked1428 : row1428.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row1429 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7287531/10000000), (15310147/10000000), (5648057/2500000)⟩],
    .empty⟩

theorem checked1429 : row1429.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row1430 : ProjectionRecord :=
  ⟨.defect,
    [⟨(57006/78125), (15092091/10000000), (5634637/2500000)⟩],
    .empty⟩

theorem checked1430 : row1430.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row1431 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7303111/10000000), (3718573/2500000), (22476887/10000000)⟩],
    .empty⟩

theorem checked1431 : row1431.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row1432 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7285923/10000000), (182897/125000), (2798243/1250000)⟩],
    .empty⟩

theorem checked1432 : row1432.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row1433 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7286451/10000000), (2882941/2000000), (11154459/5000000)⟩],
    .empty⟩

theorem checked1433 : row1433.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row1434 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7253761/10000000), (7080649/5000000), (5548263/2500000)⟩],
    .empty⟩

theorem checked1434 : row1434.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row1435 : ProjectionRecord :=
  ⟨.defect,
    [⟨(45303/62500), (6972631/5000000), (22101341/10000000)⟩],
    .empty⟩

theorem checked1435 : row1435.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row1436 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7220067/10000000), (13710771/10000000), (4396327/2000000)⟩],
    .empty⟩

theorem checked1436 : row1436.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row1437 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7209023/10000000), (13504617/10000000), (5468957/2500000)⟩],
    .empty⟩

theorem checked1437 : row1437.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row1438 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7166321/10000000), (13265477/10000000), (10866827/5000000)⟩],
    .empty⟩

theorem checked1438 : row1438.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row1439 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1787401/2500000), (1306049/1000000), (21614393/10000000)⟩],
    .empty⟩

theorem checked1439 : row1439.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row1440 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7110229/10000000), (12833061/10000000), (1341769/625000)⟩],
    .empty⟩

theorem checked1440 : row1440.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row1441 : ProjectionRecord :=
  ⟨.defect,
    [⟨(875907/1250000), (12629479/10000000), (21097179/10000000)⟩],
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

end Sharp.Seventeen.Projection
