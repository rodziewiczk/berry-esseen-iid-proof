module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10628143/10000000), (759131/500000), (26939647/10000000)⟩],
    .empty⟩

theorem checked1372 : row1372.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row1373 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10625181/10000000), (7576213/5000000), (5373387/2000000)⟩],
    .empty⟩

theorem checked1373 : row1373.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row1374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5297209/5000000), (7506513/5000000), (5353857/2000000)⟩],
    .empty⟩

theorem checked1374 : row1374.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row1375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10588841/10000000), (2978157/2000000), (3336449/1250000)⟩],
    .empty⟩

theorem checked1375 : row1375.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row1376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10581967/10000000), (14768759/10000000), (26611439/10000000)⟩],
    .empty⟩

theorem checked1376 : row1376.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row1377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(329243/312500), (228259/156250), (13248427/5000000)⟩],
    .empty⟩

theorem checked1377 : row1377.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row1378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10526327/10000000), (724451/500000), (26411951/10000000)⟩],
    .empty⟩

theorem checked1378 : row1378.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row1379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5257801/5000000), (3593159/2500000), (5264939/2000000)⟩],
    .empty⟩

theorem checked1379 : row1379.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row1380 : ProjectionRecord :=
  ⟨.defect,
    [⟨(83821/80000), (14231357/10000000), (13106667/5000000)⟩],
    .empty⟩

theorem checked1380 : row1380.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row1381 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16743/16000), (14115413/10000000), (26121513/10000000)⟩],
    .empty⟩

theorem checked1381 : row1381.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row1382 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5224939/5000000), (13999683/10000000), (26027443/10000000)⟩],
    .empty⟩

theorem checked1382 : row1382.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row1383 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5204203/5000000), (13859423/10000000), (12954829/5000000)⟩],
    .empty⟩

theorem checked1383 : row1383.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row1384 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2069293/2000000), (68721/50000), (803227/312500)⟩],
    .empty⟩

theorem checked1384 : row1384.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row1385 : ProjectionRecord :=
  ⟨.defect,
    [⟨(512999/500000), (6814611/5000000), (635947/250000)⟩],
    .empty⟩

theorem checked1385 : row1385.check Seed.band03.val.rho (Seed.band03.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed098 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1372, checked1372⟩
  | ⟨1, _⟩ => ⟨row1373, checked1373⟩
  | ⟨2, _⟩ => ⟨row1374, checked1374⟩
  | ⟨3, _⟩ => ⟨row1375, checked1375⟩
  | ⟨4, _⟩ => ⟨row1376, checked1376⟩
  | ⟨5, _⟩ => ⟨row1377, checked1377⟩
  | ⟨6, _⟩ => ⟨row1378, checked1378⟩
  | ⟨7, _⟩ => ⟨row1379, checked1379⟩
  | ⟨8, _⟩ => ⟨row1380, checked1380⟩
  | ⟨9, _⟩ => ⟨row1381, checked1381⟩
  | ⟨10, _⟩ => ⟨row1382, checked1382⟩
  | ⟨11, _⟩ => ⟨row1383, checked1383⟩
  | ⟨12, _⟩ => ⟨row1384, checked1384⟩
  | ⟨13, _⟩ => ⟨row1385, checked1385⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
