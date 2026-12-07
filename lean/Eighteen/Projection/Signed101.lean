module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3615289/5000000), (7634707/5000000), (23577223/10000000)⟩],
    .empty⟩

theorem checked1414 : row1414.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row1415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(180949/250000), (7574239/5000000), (23518913/10000000)⟩],
    .empty⟩

theorem checked1415 : row1415.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row1416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1806149/2500000), (7464599/5000000), (23433741/10000000)⟩],
    .empty⟩

theorem checked1416 : row1416.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row1417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1445427/2000000), (7366853/5000000), (5840499/2500000)⟩],
    .empty⟩

theorem checked1417 : row1417.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row1418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(28909/40000), (14538477/10000000), (23283693/10000000)⟩],
    .empty⟩

theorem checked1418 : row1418.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row1419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3599061/5000000), (7154607/5000000), (23169931/10000000)⟩],
    .empty⟩

theorem checked1419 : row1419.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row1420 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3596703/5000000), (14114721/10000000), (23079019/10000000)⟩],
    .empty⟩

theorem checked1420 : row1420.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row1421 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3584149/5000000), (13902649/10000000), (11481283/5000000)⟩],
    .empty⟩

theorem checked1421 : row1421.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row1422 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7158797/10000000), (2743383/2000000), (22859523/10000000)⟩],
    .empty⟩

theorem checked1422 : row1422.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row1423 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7121487/10000000), (13500393/10000000), (22723287/10000000)⟩],
    .empty⟩

theorem checked1423 : row1423.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row1424 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7107271/10000000), (13315487/10000000), (5652159/2500000)⟩],
    .empty⟩

theorem checked1424 : row1424.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row1425 : ProjectionRecord :=
  ⟨.defect,
    [⟨(707307/1000000), (6554721/5000000), (22469447/10000000)⟩],
    .empty⟩

theorem checked1425 : row1425.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row1426 : ProjectionRecord :=
  ⟨.defect,
    [⟨(705167/1000000), (12925543/10000000), (11167889/5000000)⟩],
    .empty⟩

theorem checked1426 : row1426.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row1427 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6933903/10000000), (12720839/10000000), (21941411/10000000)⟩],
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

end Sharp.Eighteen.Projection
