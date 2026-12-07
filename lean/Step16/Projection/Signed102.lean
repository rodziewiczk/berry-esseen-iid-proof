module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1428 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7839767/10000000), (7788567/5000000), (11371899/5000000)⟩],
    .empty⟩

theorem checked1428 : row1428.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row1429 : ProjectionRecord :=
  ⟨.defect,
    [⟨(981589/1250000), (7714419/5000000), (283721/125000)⟩],
    .empty⟩

theorem checked1429 : row1429.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row1430 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7862597/10000000), (15210447/10000000), (22643431/10000000)⟩],
    .empty⟩

theorem checked1430 : row1430.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row1431 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3934701/5000000), (14992307/10000000), (22581223/10000000)⟩],
    .empty⟩

theorem checked1431 : row1431.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row1432 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1962413/2500000), (14747899/10000000), (5622097/2500000)⟩],
    .empty⟩

theorem checked1432 : row1432.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row1433 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7850269/10000000), (7265249/5000000), (22410859/10000000)⟩],
    .empty⟩

theorem checked1433 : row1433.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row1434 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7813227/10000000), (7137197/5000000), (4458487/2000000)⟩],
    .empty⟩

theorem checked1434 : row1434.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row1435 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3903829/5000000), (7029003/5000000), (11100133/5000000)⟩],
    .empty⟩

theorem checked1435 : row1435.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row1436 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3887997/5000000), (13817137/10000000), (55197/25000)⟩],
    .empty⟩

theorem checked1436 : row1436.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row1437 : ProjectionRecord :=
  ⟨.defect,
    [⟨(121317/156250), (2722127/2000000), (10986287/5000000)⟩],
    .empty⟩

theorem checked1437 : row1437.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row1438 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7716621/10000000), (13368901/10000000), (4365593/2000000)⟩],
    .empty⟩

theorem checked1438 : row1438.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row1439 : ProjectionRecord :=
  ⟨.defect,
    [⟨(962359/1250000), (3290889/2500000), (868333/400000)⟩],
    .empty⟩

theorem checked1439 : row1439.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row1440 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1913891/2500000), (12934347/10000000), (21560589/10000000)⟩],
    .empty⟩

theorem checked1440 : row1440.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row1441 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7545977/10000000), (6365197/5000000), (10594793/5000000)⟩],
    .empty⟩

theorem checked1441 : row1441.check Seed.band03.val.rho (Seed.band03.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed102 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1428, checked1428⟩
  | ⟨1, _⟩ => ⟨row1429, checked1429⟩
  | ⟨2, _⟩ => ⟨row1430, checked1430⟩
  | ⟨3, _⟩ => ⟨row1431, checked1431⟩
  | ⟨4, _⟩ => ⟨row1432, checked1432⟩
  | ⟨5, _⟩ => ⟨row1433, checked1433⟩
  | ⟨6, _⟩ => ⟨row1434, checked1434⟩
  | ⟨7, _⟩ => ⟨row1435, checked1435⟩
  | ⟨8, _⟩ => ⟨row1436, checked1436⟩
  | ⟨9, _⟩ => ⟨row1437, checked1437⟩
  | ⟨10, _⟩ => ⟨row1438, checked1438⟩
  | ⟨11, _⟩ => ⟨row1439, checked1439⟩
  | ⟨12, _⟩ => ⟨row1440, checked1440⟩
  | ⟨13, _⟩ => ⟨row1441, checked1441⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
