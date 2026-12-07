module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2087789/2500000), (15528743/10000000), (371951/156250)⟩],
    .empty⟩

theorem checked1414 : row1414.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row1415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4179291/5000000), (15403147/10000000), (4748483/2000000)⟩],
    .empty⟩

theorem checked1415 : row1415.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row1416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8363289/10000000), (7601447/5000000), (2959159/1250000)⟩],
    .empty⟩

theorem checked1416 : row1416.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row1417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2085453/2500000), (7488353/5000000), (1178757/500000)⟩],
    .empty⟩

theorem checked1417 : row1417.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row1418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4170539/5000000), (14777297/10000000), (23493103/10000000)⟩],
    .empty⟩

theorem checked1418 : row1418.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row1419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8303067/10000000), (3634909/2500000), (23371911/10000000)⟩],
    .empty⟩

theorem checked1419 : row1419.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row1420 : ProjectionRecord :=
  ⟨.defect,
    [⟨(518557/625000), (7170637/5000000), (2327753/1000000)⟩],
    .empty⟩

theorem checked1420 : row1420.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row1421 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4132523/5000000), (3529427/2500000), (180901/78125)⟩],
    .empty⟩

theorem checked1421 : row1421.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row1422 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2063381/2500000), (3481141/2500000), (23049069/10000000)⟩],
    .empty⟩

theorem checked1422 : row1422.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row1423 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8206423/10000000), (6850293/5000000), (22905987/10000000)⟩],
    .empty⟩

theorem checked1423 : row1423.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row1424 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4094809/5000000), (13512521/10000000), (1424273/625000)⟩],
    .empty⟩

theorem checked1424 : row1424.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row1425 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8147629/10000000), (332521/250000), (5660997/2500000)⟩],
    .empty⟩

theorem checked1425 : row1425.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row1426 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8125009/10000000), (6557011/5000000), (22513721/10000000)⟩],
    .empty⟩

theorem checked1426 : row1426.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row1427 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7987551/10000000), (6451973/5000000), (22112121/10000000)⟩],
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

end Sharp.Step16.Projection
