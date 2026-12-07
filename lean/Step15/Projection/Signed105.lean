module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3479147/5000000), (1576373/1000000), (9876421/5000000)⟩],
    .empty⟩

theorem checked1470 : row1470.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6985003/10000000), (15575113/10000000), (308751/156250)⟩],
    .empty⟩

theorem checked1471 : row1471.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3490317/5000000), (15284723/10000000), (4932111/2500000)⟩],
    .empty⟩

theorem checked1472 : row1472.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6999627/10000000), (3004753/2000000), (9856023/5000000)⟩],
    .empty⟩

theorem checked1473 : row1473.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7014627/10000000), (1845333/1250000), (19684103/10000000)⟩],
    .empty⟩

theorem checked1474 : row1474.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7025563/10000000), (14501539/10000000), (9822431/5000000)⟩],
    .empty⟩

theorem checked1475 : row1475.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3502687/5000000), (2842217/2000000), (19568557/10000000)⟩],
    .empty⟩

theorem checked1476 : row1476.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1477 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7008039/10000000), (13950279/10000000), (152403/78125)⟩],
    .empty⟩

theorem checked1477 : row1477.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1751631/2500000), (13689809/10000000), (9718021/5000000)⟩],
    .empty⟩

theorem checked1478 : row1478.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1740251/2500000), (133863/100000), (9658127/5000000)⟩,
     ⟨(2322891/5000000), (1020597/1250000), (2861147/2500000)⟩],
    .empty⟩

theorem checked1479 : row1479.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6951109/10000000), (2626603/2000000), (2403057/1250000)⟩,
     ⟨(2313329/5000000), (8006181/10000000), (11376559/10000000)⟩],
    .empty⟩

theorem checked1480 : row1480.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6910547/10000000), (6428297/5000000), (9548847/5000000)⟩,
     ⟨(4604177/10000000), (7844771/10000000), (5648053/5000000)⟩],
    .empty⟩

theorem checked1481 : row1481.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(861541/1250000), (1576079/1250000), (4746631/2500000)⟩,
     ⟨(2291609/5000000), (384287/500000), (2244801/2000000)⟩],
    .empty⟩

theorem checked1482 : row1482.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1483 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1690213/2500000), (1232129/1000000), (18632427/10000000)⟩],
    .empty⟩

theorem checked1483 : row1483.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed105 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1470, checked1470⟩
  | ⟨1, _⟩ => ⟨row1471, checked1471⟩
  | ⟨2, _⟩ => ⟨row1472, checked1472⟩
  | ⟨3, _⟩ => ⟨row1473, checked1473⟩
  | ⟨4, _⟩ => ⟨row1474, checked1474⟩
  | ⟨5, _⟩ => ⟨row1475, checked1475⟩
  | ⟨6, _⟩ => ⟨row1476, checked1476⟩
  | ⟨7, _⟩ => ⟨row1477, checked1477⟩
  | ⟨8, _⟩ => ⟨row1478, checked1478⟩
  | ⟨9, _⟩ => ⟨row1479, checked1479⟩
  | ⟨10, _⟩ => ⟨row1480, checked1480⟩
  | ⟨11, _⟩ => ⟨row1481, checked1481⟩
  | ⟨12, _⟩ => ⟨row1482, checked1482⟩
  | ⟨13, _⟩ => ⟨row1483, checked1483⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
