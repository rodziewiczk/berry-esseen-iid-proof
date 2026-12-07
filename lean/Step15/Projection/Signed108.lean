module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5506109/10000000), (3123719/2000000), (33417/20000)⟩],
    .empty⟩

theorem checked1512 : row1512.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(173079/312500), (15421391/10000000), (2096403/1250000)⟩],
    .empty⟩

theorem checked1513 : row1513.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5567633/10000000), (15133637/10000000), (8409891/5000000)⟩],
    .empty⟩

theorem checked1514 : row1514.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5565939/10000000), (925899/625000), (841261/500000)⟩],
    .empty⟩

theorem checked1515 : row1515.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1396951/2500000), (14525337/10000000), (8423153/5000000)⟩],
    .empty⟩

theorem checked1516 : row1516.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1121159/2000000), (14235891/10000000), (8426943/5000000)⟩],
    .empty⟩

theorem checked1517 : row1517.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2809887/5000000), (6973101/5000000), (3369641/2000000)⟩],
    .empty⟩

theorem checked1518 : row1518.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1407407/2500000), (13656427/10000000), (16829519/10000000)⟩],
    .empty⟩

theorem checked1519 : row1519.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5608257/10000000), (1666983/1250000), (3354007/2000000)⟩],
    .empty⟩

theorem checked1520 : row1520.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2804803/5000000), (13046327/10000000), (3345253/2000000)⟩],
    .empty⟩

theorem checked1521 : row1521.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1121323/2000000), (12757181/10000000), (16670273/10000000)⟩,
     ⟨(87441/250000), (3588273/5000000), (4816797/5000000)⟩],
    .empty⟩

theorem checked1522 : row1522.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5559441/10000000), (1554111/1250000), (3312281/2000000)⟩,
     ⟨(86853/250000), (7000503/10000000), (9561319/10000000)⟩],
    .empty⟩

theorem checked1523 : row1523.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(346731/625000), (1519603/1250000), (8240969/5000000)⟩,
     ⟨(3450011/10000000), (1707001/2500000), (2372349/2500000)⟩],
    .empty⟩

theorem checked1524 : row1524.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1525 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(171279/312500), (5944807/5000000), (16252533/10000000)⟩],
    .empty⟩

theorem checked1525 : row1525.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed108 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1512, checked1512⟩
  | ⟨1, _⟩ => ⟨row1513, checked1513⟩
  | ⟨2, _⟩ => ⟨row1514, checked1514⟩
  | ⟨3, _⟩ => ⟨row1515, checked1515⟩
  | ⟨4, _⟩ => ⟨row1516, checked1516⟩
  | ⟨5, _⟩ => ⟨row1517, checked1517⟩
  | ⟨6, _⟩ => ⟨row1518, checked1518⟩
  | ⟨7, _⟩ => ⟨row1519, checked1519⟩
  | ⟨8, _⟩ => ⟨row1520, checked1520⟩
  | ⟨9, _⟩ => ⟨row1521, checked1521⟩
  | ⟨10, _⟩ => ⟨row1522, checked1522⟩
  | ⟨11, _⟩ => ⟨row1523, checked1523⟩
  | ⟨12, _⟩ => ⟨row1524, checked1524⟩
  | ⟨13, _⟩ => ⟨row1525, checked1525⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
