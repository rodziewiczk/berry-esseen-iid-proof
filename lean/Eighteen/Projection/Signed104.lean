module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1456 : ProjectionRecord :=
  ⟨.defect,
    [⟨(742049/1250000), (15431791/10000000), (20470171/10000000)⟩],
    .empty⟩

theorem checked1456 : row1456.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1457 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5954351/10000000), (15252081/10000000), (20456423/10000000)⟩],
    .empty⟩

theorem checked1457 : row1457.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1458 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5950653/10000000), (468033/312500), (20409931/10000000)⟩],
    .empty⟩

theorem checked1458 : row1458.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1459 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2981119/5000000), (368167/250000), (20374553/10000000)⟩],
    .empty⟩

theorem checked1459 : row1459.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1460 : ProjectionRecord :=
  ⟨.defect,
    [⟨(746321/1250000), (723823/500000), (20328637/10000000)⟩],
    .empty⟩

theorem checked1460 : row1460.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1461 : ProjectionRecord :=
  ⟨.defect,
    [⟨(744661/1250000), (14202139/10000000), (2531397/1250000)⟩],
    .empty⟩

theorem checked1461 : row1461.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1489757/2500000), (13952547/10000000), (10092489/5000000)⟩],
    .empty⟩

theorem checked1462 : row1462.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1489363/2500000), (2740683/2000000), (20108927/10000000)⟩],
    .empty⟩

theorem checked1463 : row1463.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5925733/10000000), (6710659/5000000), (1999251/1000000)⟩],
    .empty⟩

theorem checked1464 : row1464.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(591753/1000000), (82397/62500), (3979511/2000000)⟩],
    .empty⟩

theorem checked1465 : row1465.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(147201/250000), (12923279/10000000), (2471613/1250000)⟩],
    .empty⟩

theorem checked1466 : row1466.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(734159/1250000), (3171671/2500000), (19659877/10000000)⟩],
    .empty⟩

theorem checked1467 : row1467.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5829827/10000000), (12418287/10000000), (19509211/10000000)⟩],
    .empty⟩

theorem checked1468 : row1468.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5726329/10000000), (6080331/5000000), (19145249/10000000)⟩],
    .empty⟩

theorem checked1469 : row1469.check Seed.band03.val.rho (Seed.band03.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed104 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1456, checked1456⟩
  | ⟨1, _⟩ => ⟨row1457, checked1457⟩
  | ⟨2, _⟩ => ⟨row1458, checked1458⟩
  | ⟨3, _⟩ => ⟨row1459, checked1459⟩
  | ⟨4, _⟩ => ⟨row1460, checked1460⟩
  | ⟨5, _⟩ => ⟨row1461, checked1461⟩
  | ⟨6, _⟩ => ⟨row1462, checked1462⟩
  | ⟨7, _⟩ => ⟨row1463, checked1463⟩
  | ⟨8, _⟩ => ⟨row1464, checked1464⟩
  | ⟨9, _⟩ => ⟨row1465, checked1465⟩
  | ⟨10, _⟩ => ⟨row1466, checked1466⟩
  | ⟨11, _⟩ => ⟨row1467, checked1467⟩
  | ⟨12, _⟩ => ⟨row1468, checked1468⟩
  | ⟨13, _⟩ => ⟨row1469, checked1469⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
