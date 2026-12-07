module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1414 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9052273/10000000), (3917973/2500000), (23931139/10000000)⟩],
    .empty⟩

theorem checked1414 : row1414.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row1415 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9060289/10000000), (15545807/10000000), (23868089/10000000)⟩],
    .empty⟩

theorem checked1415 : row1415.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row1416 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9065401/10000000), (7672571/5000000), (4759673/2000000)⟩],
    .empty⟩

theorem checked1416 : row1416.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row1417 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2260149/2500000), (3023349/2000000), (23698081/10000000)⟩],
    .empty⟩

theorem checked1417 : row1417.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row1418 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9039891/10000000), (7458459/5000000), (5903877/2500000)⟩],
    .empty⟩

theorem checked1418 : row1418.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row1419 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8996471/10000000), (3669041/2500000), (11745719/5000000)⟩],
    .empty⟩

theorem checked1419 : row1419.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row1420 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2247493/2500000), (14477379/10000000), (23396567/10000000)⟩],
    .empty⟩

theorem checked1420 : row1420.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row1421 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4477051/5000000), (14251631/10000000), (23272347/10000000)⟩],
    .empty⟩

theorem checked1421 : row1421.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row1422 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8941863/10000000), (7027023/5000000), (23165637/10000000)⟩],
    .empty⟩

theorem checked1422 : row1422.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row1423 : ProjectionRecord :=
  ⟨.defect,
    [⟨(222219/250000), (13825717/10000000), (115099/50000)⟩],
    .empty⟩

theorem checked1423 : row1423.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row1424 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8870869/10000000), (6818617/5000000), (2290177/1000000)⟩,
     ⟨(1559409/2500000), (1134139/1250000), (3476939/2500000)⟩],
    .empty⟩

theorem checked1424 : row1424.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row1425 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8824211/10000000), (1342347/1000000), (2275549/1000000)⟩,
     ⟨(3109997/5000000), (8946077/10000000), (6916259/5000000)⟩],
    .empty⟩

theorem checked1425 : row1425.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row1426 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8800099/10000000), (13236223/10000000), (22624851/10000000)⟩,
     ⟨(6202257/10000000), (8821647/10000000), (2751737/2000000)⟩],
    .empty⟩

theorem checked1426 : row1426.check Seed.band03.val.rho (Seed.band03.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row1427 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8651389/10000000), (13024069/10000000), (173609/78125)⟩],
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

end Sharp.Step15.Projection
