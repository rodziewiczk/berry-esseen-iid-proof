module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3662877/10000000), (929669/625000), (14214137/10000000)⟩],
    .empty⟩

theorem checked1540 : row1540.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3634183/10000000), (1838069/1250000), (572711/400000)⟩],
    .empty⟩

theorem checked1541 : row1541.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3580051/10000000), (1441867/1000000), (14406541/10000000)⟩],
    .empty⟩

theorem checked1542 : row1542.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(449599/1250000), (1413113/1000000), (3620137/2500000)⟩],
    .empty⟩

theorem checked1543 : row1543.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1808473/5000000), (216283/156250), (14539941/10000000)⟩],
    .empty⟩

theorem checked1544 : row1544.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3634341/10000000), (2710359/2000000), (1458489/1000000)⟩],
    .empty⟩

theorem checked1545 : row1545.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3648807/10000000), (6630181/5000000), (456737/312500)⟩],
    .empty⟩

theorem checked1546 : row1546.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18301/50000), (12967997/10000000), (14632231/10000000)⟩],
    .empty⟩

theorem checked1547 : row1547.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(917099/2500000), (6337443/5000000), (2927011/2000000)⟩],
    .empty⟩

theorem checked1548 : row1548.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(45709/125000), (3090179/2500000), (14601487/10000000)⟩],
    .empty⟩

theorem checked1549 : row1549.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3696949/10000000), (2434519/2000000), (14689029/10000000)⟩],
    .empty⟩

theorem checked1550 : row1550.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3738799/10000000), (3005131/2500000), (14816369/10000000)⟩],
    .empty⟩

theorem checked1551 : row1551.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row1552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(755503/2000000), (5931693/5000000), (3732591/2500000)⟩],
    .empty⟩

theorem checked1552 : row1552.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row1553 : ProjectionRecord :=
  ⟨.defect,
    [⟨(234489/625000), (5831323/5000000), (7429331/5000000)⟩],
    .empty⟩

theorem checked1553 : row1553.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed110 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1540, checked1540⟩
  | ⟨1, _⟩ => ⟨row1541, checked1541⟩
  | ⟨2, _⟩ => ⟨row1542, checked1542⟩
  | ⟨3, _⟩ => ⟨row1543, checked1543⟩
  | ⟨4, _⟩ => ⟨row1544, checked1544⟩
  | ⟨5, _⟩ => ⟨row1545, checked1545⟩
  | ⟨6, _⟩ => ⟨row1546, checked1546⟩
  | ⟨7, _⟩ => ⟨row1547, checked1547⟩
  | ⟨8, _⟩ => ⟨row1548, checked1548⟩
  | ⟨9, _⟩ => ⟨row1549, checked1549⟩
  | ⟨10, _⟩ => ⟨row1550, checked1550⟩
  | ⟨11, _⟩ => ⟨row1551, checked1551⟩
  | ⟨12, _⟩ => ⟨row1552, checked1552⟩
  | ⟨13, _⟩ => ⟨row1553, checked1553⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
