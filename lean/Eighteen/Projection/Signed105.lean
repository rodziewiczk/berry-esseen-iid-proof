module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(550633/1000000), (15384417/10000000), (1940193/1000000)⟩],
    .empty⟩

theorem checked1470 : row1470.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5528447/10000000), (7598493/5000000), (19411781/10000000)⟩],
    .empty⟩

theorem checked1471 : row1471.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1105781/2000000), (3728029/2500000), (242339/125000)⟩],
    .empty⟩

theorem checked1472 : row1472.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2772307/5000000), (7325947/5000000), (2421639/1250000)⟩],
    .empty⟩

theorem checked1473 : row1473.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(555701/1000000), (14391533/10000000), (19347457/10000000)⟩],
    .empty⟩

theorem checked1474 : row1474.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1113207/2000000), (2826231/2000000), (4827601/2500000)⟩],
    .empty⟩

theorem checked1475 : row1475.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5553323/10000000), (3461541/2500000), (1924049/1000000)⟩],
    .empty⟩

theorem checked1476 : row1476.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1477 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5555493/10000000), (3396531/2500000), (1198843/625000)⟩],
    .empty⟩

theorem checked1477 : row1477.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2777101/5000000), (13326437/10000000), (19111821/10000000)⟩],
    .empty⟩

theorem checked1478 : row1478.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5522617/10000000), (521647/400000), (760013/400000)⟩],
    .empty⟩

theorem checked1479 : row1479.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5514389/10000000), (1599121/1250000), (1181887/625000)⟩],
    .empty⟩

theorem checked1480 : row1480.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5484717/10000000), (3130467/2500000), (469729/250000)⟩],
    .empty⟩

theorem checked1481 : row1481.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2734803/5000000), (12274789/10000000), (9339733/5000000)⟩],
    .empty⟩

theorem checked1482 : row1482.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(214671/400000), (11995291/10000000), (9165851/5000000)⟩],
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

end Sharp.Eighteen.Projection
