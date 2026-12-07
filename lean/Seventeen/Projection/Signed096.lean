module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5032159/5000000), (7228063/5000000), (28663431/10000000)⟩],
    .empty⟩

theorem checked1344 : row1344.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2509737/2500000), (14420637/10000000), (14297237/5000000)⟩],
    .empty⟩

theorem checked1345 : row1345.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row1346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10033123/10000000), (576249/400000), (28543579/10000000)⟩],
    .empty⟩

theorem checked1346 : row1346.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row1347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5013489/5000000), (7195573/5000000), (28492037/10000000)⟩],
    .empty⟩

theorem checked1347 : row1347.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row1348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2004103/2000000), (3590009/2500000), (14219927/5000000)⟩],
    .empty⟩

theorem checked1348 : row1348.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row1349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2002747/2000000), (1788027/1250000), (5677407/2000000)⟩],
    .empty⟩

theorem checked1349 : row1349.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row1350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9986959/10000000), (7113499/5000000), (28315127/10000000)⟩],
    .empty⟩

theorem checked1350 : row1350.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row1351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(199591/200000), (14171299/10000000), (28261067/10000000)⟩],
    .empty⟩

theorem checked1351 : row1351.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row1352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2492957/2500000), (3528913/2500000), (14103193/5000000)⟩],
    .empty⟩

theorem checked1352 : row1352.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row1353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9956597/10000000), (14060057/10000000), (5626379/2000000)⟩],
    .empty⟩

theorem checked1353 : row1353.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row1354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9918607/10000000), (3501129/2500000), (1749801/625000)⟩],
    .empty⟩

theorem checked1354 : row1354.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row1355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(197063/200000), (1391951/1000000), (5567099/2000000)⟩],
    .empty⟩

theorem checked1355 : row1355.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row1356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1962923/2000000), (866507/625000), (5539793/2000000)⟩],
    .empty⟩

theorem checked1356 : row1356.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row1357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4887909/5000000), (13808771/10000000), (27561721/10000000)⟩],
    .empty⟩

theorem checked1357 : row1357.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed096 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1344, checked1344⟩
  | ⟨1, _⟩ => ⟨row1345, checked1345⟩
  | ⟨2, _⟩ => ⟨row1346, checked1346⟩
  | ⟨3, _⟩ => ⟨row1347, checked1347⟩
  | ⟨4, _⟩ => ⟨row1348, checked1348⟩
  | ⟨5, _⟩ => ⟨row1349, checked1349⟩
  | ⟨6, _⟩ => ⟨row1350, checked1350⟩
  | ⟨7, _⟩ => ⟨row1351, checked1351⟩
  | ⟨8, _⟩ => ⟨row1352, checked1352⟩
  | ⟨9, _⟩ => ⟨row1353, checked1353⟩
  | ⟨10, _⟩ => ⟨row1354, checked1354⟩
  | ⟨11, _⟩ => ⟨row1355, checked1355⟩
  | ⟨12, _⟩ => ⟨row1356, checked1356⟩
  | ⟨13, _⟩ => ⟨row1357, checked1357⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
