module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3897397/10000000), (235121/156250), (15250421/10000000)⟩],
    .empty⟩

theorem checked1526 : row1526.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1962001/5000000), (3716169/2500000), (7666241/5000000)⟩],
    .empty⟩

theorem checked1527 : row1527.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(197403/500000), (14576763/10000000), (15399617/10000000)⟩],
    .empty⟩

theorem checked1528 : row1528.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3969363/10000000), (14287661/10000000), (3863001/2500000)⟩],
    .empty⟩

theorem checked1529 : row1529.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3987729/10000000), (13997539/10000000), (7744921/5000000)⟩],
    .empty⟩

theorem checked1530 : row1530.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2001499/5000000), (1713321/1250000), (15513351/10000000)⟩],
    .empty⟩

theorem checked1531 : row1531.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4015033/10000000), (335373/250000), (15522761/10000000)⟩],
    .empty⟩

theorem checked1532 : row1532.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(100593/250000), (13122769/10000000), (193979/125000)⟩],
    .empty⟩

theorem checked1533 : row1533.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2005319/5000000), (80023/62500), (15475809/10000000)⟩],
    .empty⟩

theorem checked1534 : row1534.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(802473/2000000), (2502193/2000000), (3088913/2000000)⟩],
    .empty⟩

theorem checked1535 : row1535.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4010519/10000000), (764287/625000), (7700123/5000000)⟩],
    .empty⟩

theorem checked1536 : row1536.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3990133/10000000), (11933063/10000000), (1532371/1000000)⟩],
    .empty⟩

theorem checked1537 : row1537.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4023679/10000000), (235361/200000), (15404023/10000000)⟩],
    .empty⟩

theorem checked1538 : row1538.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1539 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1004511/2500000), (464347/400000), (15344447/10000000)⟩],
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

end Sharp.Eighteen.Projection
