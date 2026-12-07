module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(750089/2000000), (3040901/2000000), (1218899/1000000)⟩],
    .empty⟩

theorem checked1582 : row1582.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row1583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(938863/2500000), (15108883/10000000), (3092011/2500000)⟩],
    .empty⟩

theorem checked1583 : row1583.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row1584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(924703/2500000), (3708871/2500000), (12495947/10000000)⟩],
    .empty⟩

theorem checked1584 : row1584.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row1585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(728289/2000000), (14559821/10000000), (12611063/10000000)⟩],
    .empty⟩

theorem checked1585 : row1585.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row1586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3602659/10000000), (2862269/2000000), (12740419/10000000)⟩],
    .empty⟩

theorem checked1586 : row1586.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row1587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1790161/5000000), (14130453/10000000), (12919583/10000000)⟩],
    .empty⟩

theorem checked1587 : row1587.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row1588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3562617/10000000), (3501027/2500000), (13144041/10000000)⟩],
    .empty⟩

theorem checked1588 : row1588.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row1589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(708741/2000000), (13870909/10000000), (667867/500000)⟩],
    .empty⟩

theorem checked1589 : row1589.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row1590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(704743/2000000), (686551/500000), (1355921/1000000)⟩],
    .empty⟩

theorem checked1590 : row1590.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row1591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3535127/10000000), (2716923/2000000), (13749409/10000000)⟩],
    .empty⟩

theorem checked1591 : row1591.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row1592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1792777/5000000), (13431879/10000000), (3481931/2500000)⟩,
     ⟨(1122923/5000000), (6842481/10000000), (7891453/10000000)⟩],
    .empty⟩

theorem checked1592 : row1592.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row1593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(908449/2500000), (13273007/10000000), (3523491/2500000)⟩,
     ⟨(2265477/10000000), (6729093/10000000), (7912587/10000000)⟩],
    .empty⟩

theorem checked1593 : row1593.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row1594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3679673/10000000), (2621641/2000000), (14247963/10000000)⟩,
     ⟨(2283801/10000000), (6614489/10000000), (7926479/10000000)⟩],
    .empty⟩

theorem checked1594 : row1594.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row1595 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(924779/2500000), (1293769/1000000), (14287497/10000000)⟩],
    .empty⟩

theorem checked1595 : row1595.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed113 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1582, checked1582⟩
  | ⟨1, _⟩ => ⟨row1583, checked1583⟩
  | ⟨2, _⟩ => ⟨row1584, checked1584⟩
  | ⟨3, _⟩ => ⟨row1585, checked1585⟩
  | ⟨4, _⟩ => ⟨row1586, checked1586⟩
  | ⟨5, _⟩ => ⟨row1587, checked1587⟩
  | ⟨6, _⟩ => ⟨row1588, checked1588⟩
  | ⟨7, _⟩ => ⟨row1589, checked1589⟩
  | ⟨8, _⟩ => ⟨row1590, checked1590⟩
  | ⟨9, _⟩ => ⟨row1591, checked1591⟩
  | ⟨10, _⟩ => ⟨row1592, checked1592⟩
  | ⟨11, _⟩ => ⟨row1593, checked1593⟩
  | ⟨12, _⟩ => ⟨row1594, checked1594⟩
  | ⟨13, _⟩ => ⟨row1595, checked1595⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
