module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2301449/5000000), (3806651/2500000), (3269921/2000000)⟩],
    .empty⟩

theorem checked1512 : row1512.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2316181/5000000), (187987/125000), (1641987/1000000)⟩],
    .empty⟩

theorem checked1513 : row1513.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(931789/2000000), (2951753/2000000), (8237849/5000000)⟩],
    .empty⟩

theorem checked1514 : row1514.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(93649/200000), (3619359/2500000), (8258647/5000000)⟩],
    .empty⟩

theorem checked1515 : row1515.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4702707/10000000), (14195141/10000000), (206811/125000)⟩],
    .empty⟩

theorem checked1516 : row1516.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(294973/625000), (13912047/10000000), (517459/312500)⟩],
    .empty⟩

theorem checked1517 : row1517.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2366453/5000000), (545133/400000), (16558963/10000000)⟩],
    .empty⟩

theorem checked1518 : row1518.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(592827/1250000), (6672073/5000000), (16545959/10000000)⟩],
    .empty⟩

theorem checked1519 : row1519.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2363993/5000000), (13032221/10000000), (1030943/625000)⟩],
    .empty⟩

theorem checked1520 : row1520.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23651/50000), (199181/156250), (411411/250000)⟩],
    .empty⟩

theorem checked1521 : row1521.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(945717/2000000), (12471839/10000000), (8202649/5000000)⟩],
    .empty⟩

theorem checked1522 : row1522.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2346399/5000000), (3039977/2500000), (16305823/10000000)⟩],
    .empty⟩

theorem checked1523 : row1523.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4683447/10000000), (2971933/2500000), (3246131/2000000)⟩],
    .empty⟩

theorem checked1524 : row1524.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4627491/10000000), (2906911/2500000), (8001813/5000000)⟩],
    .empty⟩

theorem checked1525 : row1525.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed108 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1512, checked1512⟩
  | ⟨1, _⟩ => ⟨row1513, checked1513⟩
  | ⟨2, _⟩ => ⟨row1514, checked1514⟩
  | ⟨3, _⟩ => ⟨row1515, checked1515⟩
  | ⟨4, _⟩ => ⟨row1516, checked1516⟩
  | ⟨5, _⟩ => ⟨row1517, checked1517⟩
  | ⟨6, _⟩ => ⟨row1518, checked1518⟩
  | ⟨7, _⟩ => ⟨row1519, checked1519⟩
  | ⟨8, _⟩ => ⟨row1520, checked1520⟩
  | ⟨9, _⟩ => ⟨row1521, checked1521⟩
  | ⟨10, _⟩ => ⟨row1522, checked1522⟩
  | ⟨11, _⟩ => ⟨row1523, checked1523⟩
  | ⟨12, _⟩ => ⟨row1524, checked1524⟩
  | ⟨13, _⟩ => ⟨row1525, checked1525⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
