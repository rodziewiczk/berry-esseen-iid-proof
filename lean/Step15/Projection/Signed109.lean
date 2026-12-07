module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1526 : ProjectionRecord :=
  ⟨.defect,
    [⟨(31301/62500), (1929889/1250000), (15639817/10000000)⟩],
    .empty⟩

theorem checked1526 : row1526.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row1527 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1260029/2500000), (3051007/2000000), (15718263/10000000)⟩],
    .empty⟩

theorem checked1527 : row1527.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row1528 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5069009/10000000), (14967161/10000000), (1578193/1000000)⟩],
    .empty⟩

theorem checked1528 : row1528.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row1529 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1018917/2000000), (1834767/1250000), (15831/10000)⟩],
    .empty⟩

theorem checked1529 : row1529.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row1530 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2558311/5000000), (23021/16000), (634627/400000)⟩],
    .empty⟩

theorem checked1530 : row1530.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row1531 : ProjectionRecord :=
  ⟨.defect,
    [⟨(205397/400000), (7048647/5000000), (3971543/2500000)⟩],
    .empty⟩

theorem checked1531 : row1531.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row1532 : ProjectionRecord :=
  ⟨.defect,
    [⟨(514933/1000000), (3451453/2500000), (7946363/5000000)⟩],
    .empty⟩

theorem checked1532 : row1532.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row1533 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2579847/5000000), (1689231/1250000), (15885581/10000000)⟩],
    .empty⟩

theorem checked1533 : row1533.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row1534 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2569447/5000000), (6595071/5000000), (15835927/10000000)⟩],
    .empty⟩

theorem checked1534 : row1534.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row1535 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5140857/10000000), (12897641/10000000), (3950577/2500000)⟩],
    .empty⟩

theorem checked1535 : row1535.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row1536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(642313/1250000), (12605177/10000000), (7877883/5000000)⟩,
     ⟨(1558981/5000000), (6875837/10000000), (562319/625000)⟩],
    .empty⟩

theorem checked1536 : row1536.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row1537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5106537/10000000), (12296543/10000000), (3917497/2500000)⟩,
     ⟨(124399/400000), (6719167/10000000), (8948891/10000000)⟩],
    .empty⟩

theorem checked1537 : row1537.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row1538 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(257367/500000), (2426431/2000000), (15748991/10000000)⟩],
    .empty⟩

theorem checked1538 : row1538.check Seed.band03.val.rho (Seed.band03.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row1539 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5140799/10000000), (11973589/10000000), (3922463/2500000)⟩],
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

end Sharp.Step15.Projection
