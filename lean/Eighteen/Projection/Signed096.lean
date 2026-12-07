module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9425361/10000000), (14375203/10000000), (28590223/10000000)⟩],
    .empty⟩

theorem checked1344 : row1344.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9402467/10000000), (14340983/10000000), (28522379/10000000)⟩],
    .empty⟩

theorem checked1345 : row1345.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row1346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1879387/2000000), (14326671/10000000), (28471567/10000000)⟩],
    .empty⟩

theorem checked1346 : row1346.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row1347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9391101/10000000), (14311693/10000000), (28420107/10000000)⟩],
    .empty⟩

theorem checked1347 : row1347.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row1348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9384967/10000000), (3570173/2500000), (5673601/2000000)⟩],
    .empty⟩

theorem checked1348 : row1348.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row1349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4689267/5000000), (7112497/5000000), (14157633/5000000)⟩],
    .empty⟩

theorem checked1349 : row1349.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row1350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9354301/10000000), (14149049/10000000), (28244449/10000000)⟩],
    .empty⟩

theorem checked1350 : row1350.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row1351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2336819/2500000), (14093473/10000000), (14095233/5000000)⟩],
    .empty⟩

theorem checked1351 : row1351.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row1352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1867991/2000000), (3509487/2500000), (28135861/10000000)⟩],
    .empty⟩

theorem checked1352 : row1352.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row1353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9325553/10000000), (3495619/2500000), (1753839/625000)⟩],
    .empty⟩

theorem checked1353 : row1353.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row1354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9289683/10000000), (6963529/5000000), (3490791/1250000)⟩],
    .empty⟩

theorem checked1354 : row1354.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row1355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9229587/10000000), (13844009/10000000), (27766603/10000000)⟩],
    .empty⟩

theorem checked1355 : row1355.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row1356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4596603/5000000), (6894367/5000000), (5526011/2000000)⟩],
    .empty⟩

theorem checked1356 : row1356.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row1357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9156579/10000000), (2746703/2000000), (3436599/1250000)⟩],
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

end Sharp.Eighteen.Projection
