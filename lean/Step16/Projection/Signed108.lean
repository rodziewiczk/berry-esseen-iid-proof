module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2516847/5000000), (15462659/10000000), (1655647/1000000)⟩],
    .empty⟩

theorem checked1512 : row1512.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5064061/10000000), (15265849/10000000), (16620543/10000000)⟩],
    .empty⟩

theorem checked1513 : row1513.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(203653/400000), (14978163/10000000), (8335197/5000000)⟩],
    .empty⟩

theorem checked1514 : row1514.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5091597/10000000), (14660831/10000000), (2084859/1250000)⟩],
    .empty⟩

theorem checked1515 : row1515.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5112083/10000000), (14371831/10000000), (2087641/1250000)⟩],
    .empty⟩

theorem checked1516 : row1516.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5128943/10000000), (7041213/5000000), (8354911/5000000)⟩],
    .empty⟩

theorem checked1517 : row1517.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5142049/10000000), (3448193/2500000), (16705201/10000000)⟩],
    .empty⟩

theorem checked1518 : row1518.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(80489/156250), (13503029/10000000), (16687519/10000000)⟩],
    .empty⟩

theorem checked1519 : row1519.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1026627/2000000), (13184341/10000000), (4157681/2500000)⟩],
    .empty⟩

theorem checked1520 : row1520.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5134427/10000000), (2578967/2000000), (16587841/10000000)⟩],
    .empty⟩

theorem checked1521 : row1521.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(256583/500000), (3152171/2500000), (16532683/10000000)⟩],
    .empty⟩

theorem checked1522 : row1522.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1018049/2000000), (12290329/10000000), (16427169/10000000)⟩],
    .empty⟩

theorem checked1523 : row1523.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1524 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2539647/5000000), (12014357/10000000), (16348421/10000000)⟩],
    .empty⟩

theorem checked1524 : row1524.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1525 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2509271/5000000), (1468643/1250000), (16120881/10000000)⟩],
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

end Sharp.Step16.Projection
