module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4271983/10000000), (15120943/10000000), (16246719/10000000)⟩],
    .empty⟩

theorem checked1512 : row1512.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row1513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2149897/5000000), (14933587/10000000), (2039741/1250000)⟩],
    .empty⟩

theorem checked1513 : row1513.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row1514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1081221/2500000), (3663363/2500000), (8187331/5000000)⟩],
    .empty⟩

theorem checked1514 : row1514.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row1515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4347071/10000000), (898261/625000), (8208563/5000000)⟩],
    .empty⟩

theorem checked1515 : row1515.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row1516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2183097/5000000), (1761241/1250000), (16445541/10000000)⟩],
    .empty⟩

theorem checked1516 : row1516.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row1517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4382113/10000000), (3451719/2500000), (16460141/10000000)⟩],
    .empty⟩

theorem checked1517 : row1517.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row1518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4394709/10000000), (1690399/1250000), (16461169/10000000)⟩],
    .empty⟩

theorem checked1518 : row1518.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row1519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1100971/2500000), (13239049/10000000), (205611/125000)⟩],
    .empty⟩

theorem checked1519 : row1519.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row1520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4391231/10000000), (12928521/10000000), (409999/250000)⟩],
    .empty⟩

theorem checked1520 : row1520.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row1521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4393339/10000000), (12645357/10000000), (8180973/5000000)⟩],
    .empty⟩

theorem checked1521 : row1521.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row1522 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4391837/10000000), (12372537/10000000), (8155701/5000000)⟩],
    .empty⟩

theorem checked1522 : row1522.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row1523 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4359871/10000000), (6031387/5000000), (16214479/10000000)⟩],
    .empty⟩

theorem checked1523 : row1523.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row1524 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4351077/10000000), (11790679/10000000), (4034957/2500000)⟩],
    .empty⟩

theorem checked1524 : row1524.check Seed.band03.val.rho (Seed.band03.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row1525 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2149687/5000000), (2306411/2000000), (15914147/10000000)⟩],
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

end Sharp.Eighteen.Projection
