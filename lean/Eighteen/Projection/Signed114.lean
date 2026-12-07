module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(40153/100000), (7779903/5000000), (11916583/10000000)⟩],
    .empty⟩

theorem checked1596 : row1596.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row1597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3998183/10000000), (308949/200000), (12050879/10000000)⟩],
    .empty⟩

theorem checked1597 : row1597.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row1598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(394259/1000000), (15186143/10000000), (2434761/2000000)⟩],
    .empty⟩

theorem checked1598 : row1598.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row1599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(30754/78125), (15008111/10000000), (12363273/10000000)⟩],
    .empty⟩

theorem checked1599 : row1599.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row1600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3921507/10000000), (14901169/10000000), (1260061/1000000)⟩],
    .empty⟩

theorem checked1600 : row1600.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row1601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1952463/5000000), (7393529/5000000), (2566481/2000000)⟩],
    .empty⟩

theorem checked1601 : row1601.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row1602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(781041/2000000), (1469043/1000000), (817479/625000)⟩],
    .empty⟩

theorem checked1602 : row1602.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row1603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(242863/625000), (14562449/10000000), (6645123/5000000)⟩,
     ⟨(603801/2500000), (768653/1000000), (12413/15625)⟩],
    .empty⟩

theorem checked1603 : row1603.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row1604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1932593/5000000), (14427723/10000000), (13489889/10000000)⟩,
     ⟨(2449207/10000000), (7567751/10000000), (8056217/10000000)⟩],
    .empty⟩

theorem checked1604 : row1604.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row1605 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1921733/5000000), (1785801/1250000), (13678337/10000000)⟩,
     ⟨(2476333/10000000), (372369/500000), (8119063/10000000)⟩],
    .empty⟩

theorem checked1605 : row1605.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row1606 : ProjectionRecord :=
  ⟨.defect,
    [⟨(238799/625000), (1413867/1000000), (6927679/5000000)⟩,
     ⟨(2495639/10000000), (3662811/5000000), (4065631/5000000)⟩],
    .empty⟩

theorem checked1606 : row1606.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row1607 : ProjectionRecord :=
  ⟨.defect,
    [⟨(760341/2000000), (3496171/2500000), (14020749/10000000)⟩,
     ⟨(1256883/5000000), (7203583/10000000), (8137529/10000000)⟩],
    .empty⟩

theorem checked1607 : row1607.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row1608 : ProjectionRecord :=
  ⟨.defect,
    [⟨(384627/1000000), (2764927/2000000), (1771791/1250000)⟩,
     ⟨(1266263/5000000), (1417957/2000000), (8152341/10000000)⟩],
    .empty⟩

theorem checked1608 : row1608.check Seed.band03.val.rho (Seed.band03.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row1609 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3867673/10000000), (13658719/10000000), (2844737/2000000)⟩,
     ⟨(634367/2500000), (3485859/5000000), (8081831/10000000)⟩],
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

end Sharp.Eighteen.Projection
