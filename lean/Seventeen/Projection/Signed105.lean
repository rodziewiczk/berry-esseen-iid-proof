module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5913879/10000000), (15487889/10000000), (9748797/5000000)⟩],
    .empty⟩

theorem checked1470 : row1470.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5937339/10000000), (1530013/1000000), (121917/62500)⟩],
    .empty⟩

theorem checked1471 : row1471.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5936627/10000000), (15013699/10000000), (19480113/10000000)⟩],
    .empty⟩

theorem checked1472 : row1472.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(372081/625000), (1844159/1250000), (9732723/5000000)⟩],
    .empty⟩

theorem checked1473 : row1473.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1491613/2500000), (14492703/10000000), (485979/250000)⟩],
    .empty⟩

theorem checked1474 : row1474.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1494009/2500000), (2846423/2000000), (19401501/10000000)⟩],
    .empty⟩

theorem checked1475 : row1475.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2980687/5000000), (6972789/5000000), (9664899/5000000)⟩],
    .empty⟩

theorem checked1476 : row1476.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1477 : ProjectionRecord :=
  ⟨.defect,
    [⟨(745461/1250000), (13685321/10000000), (77081/40000)⟩],
    .empty⟩

theorem checked1477 : row1477.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5962329/10000000), (3356353/2500000), (19200063/10000000)⟩],
    .empty⟩

theorem checked1478 : row1478.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5926979/10000000), (3283457/2500000), (19086183/10000000)⟩],
    .empty⟩

theorem checked1479 : row1479.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5918261/10000000), (2577077/2000000), (18995587/10000000)⟩],
    .empty⟩

theorem checked1480 : row1480.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2942819/5000000), (12612779/10000000), (18872949/10000000)⟩],
    .empty⟩

theorem checked1481 : row1481.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(366851/625000), (1545681/1250000), (18762843/10000000)⟩],
    .empty⟩

theorem checked1482 : row1482.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1151743/2000000), (12083673/10000000), (18413237/10000000)⟩],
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

end Sharp.Seventeen.Projection
