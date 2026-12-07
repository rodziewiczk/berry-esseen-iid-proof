module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7741999/10000000), (15367029/10000000), (23663329/10000000)⟩],
    .empty⟩

theorem checked1414 : row1414.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row1415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3874939/5000000), (3811437/2500000), (11802299/5000000)⟩],
    .empty⟩

theorem checked1415 : row1415.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row1416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7734567/10000000), (7512433/5000000), (5879467/2500000)⟩],
    .empty⟩

theorem checked1416 : row1416.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row1417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(241791/312500), (14829079/10000000), (23445733/10000000)⟩],
    .empty⟩

theorem checked1417 : row1417.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row1418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(483593/625000), (292671/200000), (11683527/5000000)⟩],
    .empty⟩

theorem checked1418 : row1418.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row1419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7704787/10000000), (3600483/2500000), (4650227/2000000)⟩],
    .empty⟩

theorem checked1419 : row1419.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row1420 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3849919/5000000), (14207137/10000000), (11579939/5000000)⟩],
    .empty⟩

theorem checked1420 : row1420.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row1421 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7672101/10000000), (13989751/10000000), (23041983/10000000)⟩],
    .empty⟩

theorem checked1421 : row1421.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row1422 : ProjectionRecord :=
  ⟨.defect,
    [⟨(306483/400000), (3450931/2500000), (22938621/10000000)⟩],
    .empty⟩

theorem checked1422 : row1422.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row1423 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7620729/10000000), (2716991/2000000), (22800327/10000000)⟩],
    .empty⟩

theorem checked1423 : row1423.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row1424 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3802851/5000000), (53599/40000), (2835673/1250000)⟩],
    .empty⟩

theorem checked1424 : row1424.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row1425 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1513669/2000000), (3298051/2500000), (22544839/10000000)⟩],
    .empty⟩

theorem checked1425 : row1425.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row1426 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3772847/5000000), (3251999/2500000), (700341/312500)⟩],
    .empty⟩

theorem checked1426 : row1426.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row1427 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7419711/10000000), (12801799/10000000), (2751949/1250000)⟩],
    .empty⟩

theorem checked1427 : row1427.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed101 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1414, checked1414⟩
  | ⟨1, _⟩ => ⟨row1415, checked1415⟩
  | ⟨2, _⟩ => ⟨row1416, checked1416⟩
  | ⟨3, _⟩ => ⟨row1417, checked1417⟩
  | ⟨4, _⟩ => ⟨row1418, checked1418⟩
  | ⟨5, _⟩ => ⟨row1419, checked1419⟩
  | ⟨6, _⟩ => ⟨row1420, checked1420⟩
  | ⟨7, _⟩ => ⟨row1421, checked1421⟩
  | ⟨8, _⟩ => ⟨row1422, checked1422⟩
  | ⟨9, _⟩ => ⟨row1423, checked1423⟩
  | ⟨10, _⟩ => ⟨row1424, checked1424⟩
  | ⟨11, _⟩ => ⟨row1425, checked1425⟩
  | ⟨12, _⟩ => ⟨row1426, checked1426⟩
  | ⟨13, _⟩ => ⟨row1427, checked1427⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
