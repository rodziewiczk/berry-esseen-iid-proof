module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11663409/10000000), (1467419/1000000), (28860157/10000000)⟩],
    .empty⟩

theorem checked1344 : row1344.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5815639/5000000), (7317711/5000000), (2878831/1000000)⟩],
    .empty⟩

theorem checked1345 : row1345.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row1346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(181637/156250), (7310373/5000000), (28737197/10000000)⟩],
    .empty⟩

theorem checked1346 : row1346.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row1347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11617893/10000000), (14605403/10000000), (44821/15625)⟩],
    .empty⟩

theorem checked1347 : row1347.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row1348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(362833/312500), (14574007/10000000), (7158261/2500000)⟩],
    .empty⟩

theorem checked1348 : row1348.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row1349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11603057/10000000), (14517869/10000000), (5716003/2000000)⟩],
    .empty⟩

theorem checked1349 : row1349.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row1350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11569363/10000000), (14437359/10000000), (28505269/10000000)⟩],
    .empty⟩

theorem checked1350 : row1350.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row1351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1445131/1250000), (14381343/10000000), (14225503/5000000)⟩],
    .empty⟩

theorem checked1351 : row1351.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row1352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11552377/10000000), (7162689/5000000), (7099031/2500000)⟩],
    .empty⟩

theorem checked1352 : row1352.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row1353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(180237/156250), (14269463/10000000), (28321497/10000000)⟩],
    .empty⟩

theorem checked1353 : row1353.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row1354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11492081/10000000), (14213601/10000000), (28186471/10000000)⟩],
    .empty⟩

theorem checked1354 : row1354.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row1355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(713289/625000), (14123707/10000000), (28021161/10000000)⟩],
    .empty⟩

theorem checked1355 : row1355.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row1356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(710557/625000), (14067991/10000000), (27884687/10000000)⟩],
    .empty⟩

theorem checked1356 : row1356.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row1357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5662449/5000000), (14012331/10000000), (27747503/10000000)⟩],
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

end Sharp.Step15.Projection
