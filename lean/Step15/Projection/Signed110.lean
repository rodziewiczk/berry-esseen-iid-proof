module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(944933/2000000), (1908893/1250000), (4568/3125)⟩],
    .empty⟩

theorem checked1540 : row1540.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row1541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(234499/500000), (3019993/2000000), (3679333/2500000)⟩],
    .empty⟩

theorem checked1541 : row1541.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row1542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4624581/10000000), (7407169/5000000), (740117/500000)⟩],
    .empty⟩

theorem checked1542 : row1542.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row1543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2321879/5000000), (14527109/10000000), (1859093/1250000)⟩],
    .empty⟩

theorem checked1543 : row1543.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row1544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4667919/10000000), (14238451/10000000), (14928693/10000000)⟩],
    .empty⟩

theorem checked1544 : row1544.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row1545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(937751/2000000), (6974271/5000000), (14970359/10000000)⟩],
    .empty⟩

theorem checked1545 : row1545.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row1546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4706061/10000000), (341439/250000), (2999587/2000000)⟩],
    .empty⟩

theorem checked1546 : row1546.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row1547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(235983/500000), (3341421/2500000), (15011629/10000000)⟩],
    .empty⟩

theorem checked1547 : row1547.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row1548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4729401/10000000), (1634137/1250000), (3002333/2000000)⟩],
    .empty⟩

theorem checked1548 : row1548.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row1549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2355149/5000000), (12754529/10000000), (14970779/10000000)⟩],
    .empty⟩

theorem checked1549 : row1549.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row1550 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1189799/2500000), (6281759/5000000), (7527971/5000000)⟩,
     ⟨(1400933/5000000), (165903/250000), (2115771/2500000)⟩],
    .empty⟩

theorem checked1550 : row1550.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row1551 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4809997/10000000), (12406063/10000000), (3036337/2000000)⟩,
     ⟨(2824373/10000000), (1630059/2500000), (847897/1000000)⟩],
    .empty⟩

theorem checked1551 : row1551.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row1552 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1214253/2500000), (12243559/10000000), (7647111/5000000)⟩],
    .empty⟩

theorem checked1552 : row1552.check Seed.band03.val.rho (Seed.band03.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row1553 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(602353/1250000), (601827/500000), (15215617/10000000)⟩],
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

end Sharp.Step15.Projection
