module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(825497/2000000), (7541153/5000000), (6394191/5000000)⟩],
    .empty⟩

theorem checked1568 : row1568.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row1569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(256199/625000), (2986719/2000000), (64593/50000)⟩],
    .empty⟩

theorem checked1569 : row1569.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row1570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1008681/2500000), (7325327/5000000), (3258791/2500000)⟩],
    .empty⟩

theorem checked1570 : row1570.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row1571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1996523/5000000), (1439543/1000000), (6584511/5000000)⟩],
    .empty⟩

theorem checked1571 : row1571.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row1572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3927351/10000000), (2821759/2000000), (13258003/10000000)⟩],
    .empty⟩

theorem checked1572 : row1572.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row1573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1930617/5000000), (13820521/10000000), (13333407/10000000)⟩],
    .empty⟩

theorem checked1573 : row1573.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row1574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(952019/2500000), (108419/80000), (1341057/1000000)⟩],
    .empty⟩

theorem checked1574 : row1574.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row1575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(191507/500000), (13396561/10000000), (13594313/10000000)⟩],
    .empty⟩

theorem checked1575 : row1575.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row1576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3890611/10000000), (13253153/10000000), (13786063/10000000)⟩],
    .empty⟩

theorem checked1576 : row1576.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row1577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(789737/2000000), (655171/500000), (13965501/10000000)⟩],
    .empty⟩

theorem checked1577 : row1577.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row1578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2002071/5000000), (323689/250000), (3533111/2500000)⟩,
     ⟨(2323159/10000000), (6490057/10000000), (3891939/5000000)⟩],
    .empty⟩

theorem checked1578 : row1578.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row1579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(202839/500000), (2557157/2000000), (1428673/1000000)⟩,
     ⟨(586527/2500000), (6375981/10000000), (3905127/5000000)⟩],
    .empty⟩

theorem checked1579 : row1579.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row1580 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4106417/10000000), (6309157/5000000), (721411/500000)⟩],
    .empty⟩

theorem checked1580 : row1580.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row1581 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4098577/10000000), (775917/625000), (7207161/5000000)⟩],
    .empty⟩

theorem checked1581 : row1581.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed112 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1568, checked1568⟩
  | ⟨1, _⟩ => ⟨row1569, checked1569⟩
  | ⟨2, _⟩ => ⟨row1570, checked1570⟩
  | ⟨3, _⟩ => ⟨row1571, checked1571⟩
  | ⟨4, _⟩ => ⟨row1572, checked1572⟩
  | ⟨5, _⟩ => ⟨row1573, checked1573⟩
  | ⟨6, _⟩ => ⟨row1574, checked1574⟩
  | ⟨7, _⟩ => ⟨row1575, checked1575⟩
  | ⟨8, _⟩ => ⟨row1576, checked1576⟩
  | ⟨9, _⟩ => ⟨row1577, checked1577⟩
  | ⟨10, _⟩ => ⟨row1578, checked1578⟩
  | ⟨11, _⟩ => ⟨row1579, checked1579⟩
  | ⟨12, _⟩ => ⟨row1580, checked1580⟩
  | ⟨13, _⟩ => ⟨row1581, checked1581⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
