module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(861003/2000000), (7556637/5000000), (14456977/10000000)⟩],
    .empty⟩

theorem checked1540 : row1540.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4272587/10000000), (14942503/10000000), (7279123/5000000)⟩],
    .empty⟩

theorem checked1541 : row1541.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4211431/10000000), (14656781/10000000), (14644731/10000000)⟩],
    .empty⟩

theorem checked1542 : row1542.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4229733/10000000), (2873887/2000000), (1839569/1250000)⟩],
    .empty⟩

theorem checked1543 : row1543.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(531549/1250000), (22001/15625), (2954771/2000000)⟩],
    .empty⟩

theorem checked1544 : row1544.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4271939/10000000), (861911/625000), (14816811/10000000)⟩],
    .empty⟩

theorem checked1545 : row1545.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2144091/5000000), (13499421/10000000), (3711403/2500000)⟩],
    .empty⟩

theorem checked1546 : row1546.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4300957/10000000), (13207357/10000000), (7430233/5000000)⟩],
    .empty⟩

theorem checked1547 : row1547.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2155061/5000000), (1614321/1250000), (3715399/2500000)⟩],
    .empty⟩

theorem checked1548 : row1548.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4294097/10000000), (1574711/1250000), (14823549/10000000)⟩],
    .empty⟩

theorem checked1549 : row1549.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2169859/5000000), (6203261/5000000), (14909657/10000000)⟩],
    .empty⟩

theorem checked1550 : row1550.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1551 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2193569/5000000), (2449719/2000000), (15036033/10000000)⟩],
    .empty⟩

theorem checked1551 : row1551.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row1552 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4431017/10000000), (6046047/5000000), (15149149/10000000)⟩],
    .empty⟩

theorem checked1552 : row1552.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row1553 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(879577/2000000), (11887409/10000000), (7536569/5000000)⟩],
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

end Sharp.Step16.Projection
