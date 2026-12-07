module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2023077/5000000), (956511/625000), (6147357/5000000)⟩],
    .empty⟩

theorem checked1582 : row1582.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row1583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2026661/5000000), (15210343/10000000), (623883/500000)⟩],
    .empty⟩

theorem checked1583 : row1583.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row1584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1996617/5000000), (14937049/10000000), (12604539/10000000)⟩],
    .empty⟩

theorem checked1584 : row1584.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row1585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3932367/10000000), (3665377/2500000), (6359327/5000000)⟩],
    .empty⟩

theorem checked1585 : row1585.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row1586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3892391/10000000), (450453/312500), (6424207/5000000)⟩],
    .empty⟩

theorem checked1586 : row1586.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row1587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3868789/10000000), (14233733/10000000), (2605317/2000000)⟩],
    .empty⟩

theorem checked1587 : row1587.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row1588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3850089/10000000), (3526939/2500000), (13250323/10000000)⟩],
    .empty⟩

theorem checked1588 : row1588.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row1589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(766021/2000000), (2794987/2000000), (3365733/2500000)⟩],
    .empty⟩

theorem checked1589 : row1589.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row1590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3808973/10000000), (13835431/10000000), (13664143/10000000)⟩],
    .empty⟩

theorem checked1590 : row1590.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row1591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1910453/5000000), (13689419/10000000), (3463429/2500000)⟩,
     ⟨(2393183/10000000), (702303/1000000), (7954823/10000000)⟩],
    .empty⟩

theorem checked1591 : row1591.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row1592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(968613/2500000), (13537081/10000000), (14031437/10000000)⟩,
     ⟨(2415929/10000000), (3455479/5000000), (3992529/5000000)⟩],
    .empty⟩

theorem checked1592 : row1592.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row1593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1962839/5000000), (13378609/10000000), (14197117/10000000)⟩,
     ⟨(243733/1000000), (3398723/5000000), (800817/1000000)⟩],
    .empty⟩

theorem checked1593 : row1593.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row1594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(794879/2000000), (13214209/10000000), (1435059/1000000)⟩,
     ⟨(1228667/5000000), (6682661/10000000), (4012031/5000000)⟩],
    .empty⟩

theorem checked1594 : row1594.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row1595 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(159803/400000), (6522047/5000000), (14389939/10000000)⟩],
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

end Sharp.Seventeen.Projection
