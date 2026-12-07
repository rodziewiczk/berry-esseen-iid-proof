module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3956543/10000000), (14982987/10000000), (3581093/2500000)⟩],
    .empty⟩

theorem checked1540 : row1540.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(245381/625000), (14812553/10000000), (901683/625000)⟩],
    .empty⟩

theorem checked1541 : row1541.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1934333/5000000), (1815843/1250000), (14514651/10000000)⟩],
    .empty⟩

theorem checked1542 : row1542.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3886157/10000000), (7119647/5000000), (14587659/10000000)⟩],
    .empty⟩

theorem checked1543 : row1543.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3907491/10000000), (6975189/5000000), (915381/625000)⟩],
    .empty⟩

theorem checked1544 : row1544.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3925899/10000000), (13660177/10000000), (7345067/5000000)⟩],
    .empty⟩

theorem checked1545 : row1545.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1970601/5000000), (1671109/1250000), (14719961/10000000)⟩],
    .empty⟩

theorem checked1546 : row1546.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1976623/5000000), (3269161/2500000), (3683947/2500000)⟩],
    .empty⟩

theorem checked1547 : row1547.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(39619/100000), (12783681/10000000), (3684459/2500000)⟩],
    .empty⟩

theorem checked1548 : row1548.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3948297/10000000), (6234127/5000000), (2940441/2000000)⟩],
    .empty⟩

theorem checked1549 : row1549.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(997763/2500000), (2455389/2000000), (1848637/1250000)⟩],
    .empty⟩

theorem checked1550 : row1550.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4035513/10000000), (2424799/2000000), (7457999/5000000)⟩],
    .empty⟩

theorem checked1551 : row1551.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row1552 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4076649/10000000), (747947/625000), (7514797/5000000)⟩],
    .empty⟩

theorem checked1552 : row1552.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row1553 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2023803/5000000), (235291/200000), (1495587/1000000)⟩],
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

end Sharp.Seventeen.Projection
