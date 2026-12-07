module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4532387/10000000), (15237663/10000000), (12954239/10000000)⟩],
    .empty⟩

theorem checked1568 : row1568.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row1569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4502121/10000000), (15088523/10000000), (2616569/2000000)⟩],
    .empty⟩

theorem checked1569 : row1569.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row1570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(443319/1000000), (7402901/5000000), (6598921/5000000)⟩],
    .empty⟩

theorem checked1570 : row1570.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row1571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2195263/5000000), (14552681/10000000), (3333019/2500000)⟩],
    .empty⟩

theorem checked1571 : row1571.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row1572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1080063/2500000), (14266323/10000000), (13419583/10000000)⟩],
    .empty⟩

theorem checked1572 : row1572.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row1573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1062379/2500000), (873647/625000), (6746787/5000000)⟩],
    .empty⟩

theorem checked1573 : row1573.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row1574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4192689/10000000), (13710373/10000000), (13569249/10000000)⟩],
    .empty⟩

theorem checked1574 : row1574.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row1575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(527007/1250000), (13554989/10000000), (13751797/10000000)⟩],
    .empty⟩

theorem checked1575 : row1575.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row1576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4280799/10000000), (1676519/1250000), (3485633/2500000)⟩],
    .empty⟩

theorem checked1576 : row1576.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row1577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2171489/5000000), (13263/10000), (1765127/1250000)⟩,
     ⟨(100639/400000), (6707063/10000000), (7885603/10000000)⟩],
    .empty⟩

theorem checked1577 : row1577.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row1578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4402359/10000000), (819233/625000), (7143531/5000000)⟩,
     ⟨(50859/200000), (3296993/5000000), (7921739/10000000)⟩],
    .empty⟩

theorem checked1578 : row1578.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row1579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(178349/400000), (6473271/5000000), (225633/156250)⟩,
     ⟨(1284173/5000000), (6479547/10000000), (3975269/5000000)⟩],
    .empty⟩

theorem checked1579 : row1579.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row1580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4511881/10000000), (6389831/5000000), (1822653/1250000)⟩,
     ⟨(1296049/5000000), (254557/400000), (1992977/2500000)⟩],
    .empty⟩

theorem checked1580 : row1580.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row1581 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4501663/10000000), (12574741/10000000), (14565333/10000000)⟩],
    .empty⟩

theorem checked1581 : row1581.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed112 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1568, checked1568⟩
  | ⟨1, _⟩ => ⟨row1569, checked1569⟩
  | ⟨2, _⟩ => ⟨row1570, checked1570⟩
  | ⟨3, _⟩ => ⟨row1571, checked1571⟩
  | ⟨4, _⟩ => ⟨row1572, checked1572⟩
  | ⟨5, _⟩ => ⟨row1573, checked1573⟩
  | ⟨6, _⟩ => ⟨row1574, checked1574⟩
  | ⟨7, _⟩ => ⟨row1575, checked1575⟩
  | ⟨8, _⟩ => ⟨row1576, checked1576⟩
  | ⟨9, _⟩ => ⟨row1577, checked1577⟩
  | ⟨10, _⟩ => ⟨row1578, checked1578⟩
  | ⟨11, _⟩ => ⟨row1579, checked1579⟩
  | ⟨12, _⟩ => ⟨row1580, checked1580⟩
  | ⟨13, _⟩ => ⟨row1581, checked1581⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
