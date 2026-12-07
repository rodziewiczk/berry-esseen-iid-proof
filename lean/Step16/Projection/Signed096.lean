module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1344 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2700477/2500000), (1819281/1250000), (28752023/10000000)⟩],
    .empty⟩

theorem checked1344 : row1344.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1345 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10773517/10000000), (14517259/10000000), (28681747/10000000)⟩],
    .empty⟩

theorem checked1345 : row1345.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row1346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10767367/10000000), (14502727/10000000), (28630753/10000000)⟩],
    .empty⟩

theorem checked1346 : row1346.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row1347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10760877/10000000), (14487529/10000000), (14289557/5000000)⟩],
    .empty⟩

theorem checked1347 : row1347.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row1348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(84016/78125), (14456289/10000000), (14263417/5000000)⟩],
    .empty⟩

theorem checked1348 : row1348.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row1349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5373441/5000000), (3600081/2500000), (88981/31250)⟩],
    .empty⟩

theorem checked1349 : row1349.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row1350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1071701/1000000), (8951/6250), (28400717/10000000)⟩],
    .empty⟩

theorem checked1350 : row1350.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row1351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10709173/10000000), (7132879/5000000), (5669313/2000000)⟩],
    .empty⟩

theorem checked1351 : row1351.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row1352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2675251/2500000), (2841993/2000000), (1768237/625000)⟩],
    .empty⟩

theorem checked1352 : row1352.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row1353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2671211/2500000), (566169/400000), (28217239/10000000)⟩],
    .empty⟩

theorem checked1353 : row1353.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row1354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5322233/5000000), (14098537/10000000), (28082183/10000000)⟩],
    .empty⟩

theorem checked1354 : row1354.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row1355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10572649/10000000), (1401127/1000000), (27919017/10000000)⟩],
    .empty⟩

theorem checked1355 : row1355.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row1356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10531689/10000000), (13955727/10000000), (27782511/10000000)⟩],
    .empty⟩

theorem checked1356 : row1356.check Seed.band03.val.rho (Seed.band03.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row1357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10490447/10000000), (13900241/10000000), (6911323/2500000)⟩],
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

end Sharp.Step16.Projection
