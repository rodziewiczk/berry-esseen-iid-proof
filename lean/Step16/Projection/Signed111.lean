module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2042877/5000000), (14979719/10000000), (13462607/10000000)⟩],
    .empty⟩

theorem checked1554 : row1554.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row1555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4077409/10000000), (14844959/10000000), (13610059/10000000)⟩],
    .empty⟩

theorem checked1555 : row1555.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row1556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(401313/1000000), (14555187/10000000), (137117/100000)⟩],
    .empty⟩

theorem checked1556 : row1556.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row1557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3948329/10000000), (7131893/5000000), (6899529/5000000)⟩],
    .empty⟩

theorem checked1557 : row1557.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row1558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(776627/2000000), (558837/400000), (554889/400000)⟩],
    .empty⟩

theorem checked1558 : row1558.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row1559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1937513/5000000), (547071/400000), (6965659/5000000)⟩],
    .empty⟩

theorem checked1559 : row1559.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row1560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(973111/2500000), (1338151/1000000), (3494121/2500000)⟩],
    .empty⟩

theorem checked1560 : row1560.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row1561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3906763/10000000), (6543399/5000000), (140079/100000)⟩],
    .empty⟩

theorem checked1561 : row1561.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row1562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3945717/10000000), (642463/500000), (14080299/10000000)⟩],
    .empty⟩

theorem checked1562 : row1562.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row1563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2000849/5000000), (507901/400000), (89039/62500)⟩],
    .empty⟩

theorem checked1563 : row1563.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row1564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2027367/5000000), (3134993/2500000), (14399307/10000000)⟩],
    .empty⟩

theorem checked1564 : row1564.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row1565 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4081179/10000000), (12345831/10000000), (1813821/1250000)⟩],
    .empty⟩

theorem checked1565 : row1565.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row1566 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4127799/10000000), (12177207/10000000), (182971/125000)⟩],
    .empty⟩

theorem checked1566 : row1566.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row1567 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2068259/5000000), (12004289/10000000), (14627597/10000000)⟩],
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

end Sharp.Step16.Projection
