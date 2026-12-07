module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6468481/10000000), (1970313/1250000), (18749481/10000000)⟩],
    .empty⟩

theorem checked1484 : row1484.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row1485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(406141/625000), (15563517/10000000), (1173517/625000)⟩],
    .empty⟩

theorem checked1485 : row1485.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row1486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1304867/2000000), (15289569/10000000), (18790277/10000000)⟩],
    .empty⟩

theorem checked1486 : row1486.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row1487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(407457/625000), (2997067/2000000), (938217/500000)⟩],
    .empty⟩

theorem checked1487 : row1487.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row1488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1634403/2500000), (183887/125000), (2344209/1250000)⟩],
    .empty⟩

theorem checked1488 : row1488.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row1489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3275933/5000000), (1804571/1250000), (18730939/10000000)⟩],
    .empty⟩

theorem checked1489 : row1489.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row1490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3280997/5000000), (1416229/1000000), (2337049/1250000)⟩],
    .empty⟩

theorem checked1490 : row1490.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row1491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1635231/2500000), (2771683/2000000), (18623733/10000000)⟩],
    .empty⟩

theorem checked1491 : row1491.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row1492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6542629/10000000), (6792373/5000000), (2320807/1250000)⟩],
    .empty⟩

theorem checked1492 : row1492.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row1493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(654007/1000000), (6655793/5000000), (4624531/2500000)⟩,
     ⟨(534149/1250000), (7906877/10000000), (10881113/10000000)⟩],
    .empty⟩

theorem checked1493 : row1493.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row1494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3246709/5000000), (3249619/2500000), (4595067/2500000)⟩,
     ⟨(2125857/5000000), (483597/625000), (1351157/1250000)⟩],
    .empty⟩

theorem checked1494 : row1494.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row1495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3241149/5000000), (2547493/2000000), (9145369/5000000)⟩,
     ⟨(845999/2000000), (3785901/5000000), (10739143/10000000)⟩],
    .empty⟩

theorem checked1495 : row1495.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row1496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6440421/10000000), (12448771/10000000), (4541313/2500000)⟩,
     ⟨(65699/156250), (3701773/5000000), (10656173/10000000)⟩],
    .empty⟩

theorem checked1496 : row1496.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row1497 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6357881/10000000), (12189229/10000000), (4469181/2500000)⟩],
    .empty⟩

theorem checked1497 : row1497.check Seed.band03.val.rho (Seed.band03.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed106 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1484, checked1484⟩
  | ⟨1, _⟩ => ⟨row1485, checked1485⟩
  | ⟨2, _⟩ => ⟨row1486, checked1486⟩
  | ⟨3, _⟩ => ⟨row1487, checked1487⟩
  | ⟨4, _⟩ => ⟨row1488, checked1488⟩
  | ⟨5, _⟩ => ⟨row1489, checked1489⟩
  | ⟨6, _⟩ => ⟨row1490, checked1490⟩
  | ⟨7, _⟩ => ⟨row1491, checked1491⟩
  | ⟨8, _⟩ => ⟨row1492, checked1492⟩
  | ⟨9, _⟩ => ⟨row1493, checked1493⟩
  | ⟨10, _⟩ => ⟨row1494, checked1494⟩
  | ⟨11, _⟩ => ⟨row1495, checked1495⟩
  | ⟨12, _⟩ => ⟨row1496, checked1496⟩
  | ⟨13, _⟩ => ⟨row1497, checked1497⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
