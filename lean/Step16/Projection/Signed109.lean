module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(914011/2000000), (15283211/10000000), (15484691/10000000)⟩],
    .empty⟩

theorem checked1526 : row1526.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2300001/5000000), (7549767/5000000), (15564561/10000000)⟩],
    .empty⟩

theorem checked1527 : row1527.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(115677/250000), (115716/78125), (7814797/5000000)⟩],
    .empty⟩

theorem checked1528 : row1528.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4651053/10000000), (3630649/2500000), (1567997/1000000)⟩],
    .empty⟩

theorem checked1529 : row1529.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4671713/10000000), (444767/312500), (1571589/1000000)⟩],
    .empty⟩

theorem checked1530 : row1530.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(58611/125000), (697083/500000), (3934393/2500000)⟩],
    .empty⟩

theorem checked1531 : row1531.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4702397/10000000), (6825057/5000000), (15745249/10000000)⟩],
    .empty⟩

theorem checked1532 : row1532.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2356067/5000000), (6679039/5000000), (15739167/10000000)⟩],
    .empty⟩

theorem checked1533 : row1533.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2347261/5000000), (13036147/10000000), (15692287/10000000)⟩],
    .empty⟩

theorem checked1534 : row1534.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4696401/10000000), (6371781/5000000), (15659601/10000000)⟩],
    .empty⟩

theorem checked1535 : row1535.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1173561/2500000), (12451651/10000000), (15613931/10000000)⟩],
    .empty⟩

theorem checked1536 : row1536.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(933399/2000000), (12151449/10000000), (1941459/1250000)⟩],
    .empty⟩

theorem checked1537 : row1537.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1538 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2352527/5000000), (599341/500000), (15611199/10000000)⟩],
    .empty⟩

theorem checked1538 : row1538.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1539 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4698843/10000000), (11827939/10000000), (3887973/2500000)⟩],
    .empty⟩

theorem checked1539 : row1539.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed109 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1526, checked1526⟩
  | ⟨1, _⟩ => ⟨row1527, checked1527⟩
  | ⟨2, _⟩ => ⟨row1528, checked1528⟩
  | ⟨3, _⟩ => ⟨row1529, checked1529⟩
  | ⟨4, _⟩ => ⟨row1530, checked1530⟩
  | ⟨5, _⟩ => ⟨row1531, checked1531⟩
  | ⟨6, _⟩ => ⟨row1532, checked1532⟩
  | ⟨7, _⟩ => ⟨row1533, checked1533⟩
  | ⟨8, _⟩ => ⟨row1534, checked1534⟩
  | ⟨9, _⟩ => ⟨row1535, checked1535⟩
  | ⟨10, _⟩ => ⟨row1536, checked1536⟩
  | ⟨11, _⟩ => ⟨row1537, checked1537⟩
  | ⟨12, _⟩ => ⟨row1538, checked1538⟩
  | ⟨13, _⟩ => ⟨row1539, checked1539⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
