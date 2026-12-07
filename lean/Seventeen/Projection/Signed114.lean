module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(67667/156250), (15662269/10000000), (3006397/2500000)⟩],
    .empty⟩

theorem checked1596 : row1596.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row1597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1077901/2500000), (15545701/10000000), (12164843/10000000)⟩],
    .empty⟩

theorem checked1597 : row1597.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row1598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4283101/10000000), (3064489/2000000), (1233279/1000000)⟩],
    .empty⟩

theorem checked1598 : row1598.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row1599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1062107/2500000), (3777219/2500000), (2498209/2000000)⟩],
    .empty⟩

theorem checked1599 : row1599.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row1600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(264547/625000), (375061/250000), (12739369/10000000)⟩],
    .empty⟩

theorem checked1600 : row1600.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row1601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2118009/5000000), (2982917/2000000), (13005441/10000000)⟩],
    .empty⟩

theorem checked1601 : row1601.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row1602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1054273/2500000), (3698503/2500000), (2646803/2000000)⟩,
     ⟨(642779/2500000), (7880329/10000000), (7987839/10000000)⟩],
    .empty⟩

theorem checked1602 : row1602.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row1603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1049181/2500000), (14666547/10000000), (13452341/10000000)⟩,
     ⟨(1304527/5000000), (7762949/10000000), (8109331/10000000)⟩],
    .empty⟩

theorem checked1603 : row1603.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row1604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4175043/10000000), (14532337/10000000), (109281/80000)⟩,
     ⟨(529427/2000000), (1528743/2000000), (4113041/5000000)⟩],
    .empty⟩

theorem checked1604 : row1604.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row1605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(830437/2000000), (2878307/2000000), (6928553/5000000)⟩,
     ⟨(2677073/10000000), (1504567/2000000), (8290451/10000000)⟩],
    .empty⟩

theorem checked1605 : row1605.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row1606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2064147/5000000), (14244307/10000000), (2808609/2000000)⟩,
     ⟨(134889/500000), (3700259/5000000), (8300719/10000000)⟩],
    .empty⟩

theorem checked1606 : row1606.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row1607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4149819/10000000), (3529299/2500000), (3561/2500)⟩,
     ⟨(1359289/5000000), (291327/400000), (83147/100000)⟩],
    .empty⟩

theorem checked1607 : row1607.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row1608 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2089577/5000000), (1741409/1250000), (7190487/5000000)⟩,
     ⟨(684587/2500000), (7167651/10000000), (4162851/5000000)⟩],
    .empty⟩

theorem checked1608 : row1608.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row1609 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4204767/10000000), (13765841/10000000), (14441453/10000000)⟩,
     ⟨(1369147/5000000), (1762423/2500000), (8225209/10000000)⟩],
    .empty⟩

theorem checked1609 : row1609.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed114 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1596, checked1596⟩
  | ⟨1, _⟩ => ⟨row1597, checked1597⟩
  | ⟨2, _⟩ => ⟨row1598, checked1598⟩
  | ⟨3, _⟩ => ⟨row1599, checked1599⟩
  | ⟨4, _⟩ => ⟨row1600, checked1600⟩
  | ⟨5, _⟩ => ⟨row1601, checked1601⟩
  | ⟨6, _⟩ => ⟨row1602, checked1602⟩
  | ⟨7, _⟩ => ⟨row1603, checked1603⟩
  | ⟨8, _⟩ => ⟨row1604, checked1604⟩
  | ⟨9, _⟩ => ⟨row1605, checked1605⟩
  | ⟨10, _⟩ => ⟨row1606, checked1606⟩
  | ⟨11, _⟩ => ⟨row1607, checked1607⟩
  | ⟨12, _⟩ => ⟨row1608, checked1608⟩
  | ⟨13, _⟩ => ⟨row1609, checked1609⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
