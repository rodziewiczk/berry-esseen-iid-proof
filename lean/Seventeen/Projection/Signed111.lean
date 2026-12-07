module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(914507/2500000), (116461/80000), (656411/500000)⟩],
    .empty⟩

theorem checked1554 : row1554.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row1555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(146703/400000), (14560537/10000000), (3312773/2500000)⟩],
    .empty⟩

theorem checked1555 : row1555.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row1556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1819859/5000000), (7160269/5000000), (1675359/1250000)⟩],
    .empty⟩

theorem checked1556 : row1556.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row1557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3580927/10000000), (438641/312500), (337411/250000)⟩],
    .empty⟩

theorem checked1557 : row1557.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row1558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3521637/10000000), (275011/200000), (6787831/5000000)⟩],
    .empty⟩

theorem checked1558 : row1558.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row1559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1749607/5000000), (3365709/2500000), (42627/31250)⟩],
    .empty⟩

theorem checked1559 : row1559.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row1560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3516049/10000000), (13173557/10000000), (6845753/5000000)⟩],
    .empty⟩

theorem checked1560 : row1560.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row1561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1765017/5000000), (12884403/10000000), (13728427/10000000)⟩],
    .empty⟩

theorem checked1561 : row1561.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row1562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(713427/2000000), (6326197/5000000), (345159/250000)⟩],
    .empty⟩

theorem checked1562 : row1562.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row1563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3620073/10000000), (12505261/10000000), (6988197/5000000)⟩],
    .empty⟩

theorem checked1563 : row1563.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row1564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1835143/5000000), (6176007/5000000), (7066703/5000000)⟩],
    .empty⟩

theorem checked1564 : row1564.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row1565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3717597/10000000), (6096439/5000000), (14277257/10000000)⟩],
    .empty⟩

theorem checked1565 : row1565.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row1566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1865769/5000000), (5993089/5000000), (7183861/5000000)⟩],
    .empty⟩

theorem checked1566 : row1566.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row1567 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3702441/10000000), (2955741/2500000), (3552589/2500000)⟩],
    .empty⟩

theorem checked1567 : row1567.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed111 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1554, checked1554⟩
  | ⟨1, _⟩ => ⟨row1555, checked1555⟩
  | ⟨2, _⟩ => ⟨row1556, checked1556⟩
  | ⟨3, _⟩ => ⟨row1557, checked1557⟩
  | ⟨4, _⟩ => ⟨row1558, checked1558⟩
  | ⟨5, _⟩ => ⟨row1559, checked1559⟩
  | ⟨6, _⟩ => ⟨row1560, checked1560⟩
  | ⟨7, _⟩ => ⟨row1561, checked1561⟩
  | ⟨8, _⟩ => ⟨row1562, checked1562⟩
  | ⟨9, _⟩ => ⟨row1563, checked1563⟩
  | ⟨10, _⟩ => ⟨row1564, checked1564⟩
  | ⟨11, _⟩ => ⟨row1565, checked1565⟩
  | ⟨12, _⟩ => ⟨row1566, checked1566⟩
  | ⟨13, _⟩ => ⟨row1567, checked1567⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
