module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3195667/5000000), (7806257/5000000), (9806433/5000000)⟩],
    .empty⟩

theorem checked1470 : row1470.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6416313/10000000), (3084873/2000000), (2452641/1250000)⟩],
    .empty⟩

theorem checked1471 : row1471.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3207019/5000000), (946007/625000), (9796113/5000000)⟩],
    .empty⟩

theorem checked1472 : row1472.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6431793/10000000), (14875443/10000000), (4894193/2500000)⟩],
    .empty⟩

theorem checked1473 : row1473.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(644581/1000000), (14614631/10000000), (19549733/10000000)⟩],
    .empty⟩

theorem checked1474 : row1474.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(258241/400000), (7176899/5000000), (3902271/2000000)⟩],
    .empty⟩

theorem checked1475 : row1475.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(257557/400000), (14065457/10000000), (2429693/1250000)⟩],
    .empty⟩

theorem checked1476 : row1476.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1477 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6441401/10000000), (13804949/10000000), (4844337/2500000)⟩],
    .empty⟩

theorem checked1477 : row1477.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(201249/312500), (13544783/10000000), (1206659/625000)⟩],
    .empty⟩

theorem checked1478 : row1478.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3200027/5000000), (13245779/10000000), (4797481/2500000)⟩],
    .empty⟩

theorem checked1479 : row1479.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1278157/2000000), (12997063/10000000), (954939/500000)⟩],
    .empty⟩

theorem checked1480 : row1480.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3177297/5000000), (12722701/10000000), (4743563/2500000)⟩],
    .empty⟩

theorem checked1481 : row1481.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(792193/1250000), (12475079/10000000), (943183/500000)⟩],
    .empty⟩

theorem checked1482 : row1482.check Seed.band03.val.rho (Seed.band03.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1483 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3108607/5000000), (12190709/10000000), (18511959/10000000)⟩],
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

end Sharp.Step16.Projection
