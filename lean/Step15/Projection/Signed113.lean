module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12043/25000), (15570449/10000000), (12583729/10000000)⟩],
    .empty⟩

theorem checked1582 : row1582.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row1583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4830667/10000000), (7740427/5000000), (255387/200000)⟩],
    .empty⟩

theorem checked1583 : row1583.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row1584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4762247/10000000), (608313/400000), (322339/250000)⟩],
    .empty⟩

theorem checked1584 : row1584.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row1585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4692919/10000000), (14932597/10000000), (13005069/10000000)⟩],
    .empty⟩

theorem checked1585 : row1585.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row1586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2325441/5000000), (7344637/5000000), (2627149/2000000)⟩],
    .empty⟩

theorem checked1586 : row1586.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row1587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4624269/10000000), (14508799/10000000), (6655649/5000000)⟩,
     ⟨(665531/2500000), (7688421/10000000), (3874789/5000000)⟩],
    .empty⟩

theorem checked1587 : row1587.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row1588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(920641/2000000), (14383747/10000000), (676657/500000)⟩,
     ⟨(67799/250000), (3785167/5000000), (197817/250000)⟩],
    .empty⟩

theorem checked1588 : row1588.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row1589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2290333/5000000), (3562969/2500000), (3435983/2500000)⟩,
     ⟨(551221/2000000), (1862571/2500000), (125547/156250)⟩],
    .empty⟩

theorem checked1589 : row1589.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row1590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(455681/1000000), (2822669/2000000), (871463/625000)⟩,
     ⟨(2800237/10000000), (7328497/10000000), (4076067/5000000)⟩],
    .empty⟩

theorem checked1590 : row1590.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row1591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2284961/5000000), (558733/400000), (3532833/2500000)⟩,
     ⟨(2832437/10000000), (3605497/5000000), (2051827/2500000)⟩],
    .empty⟩

theorem checked1591 : row1591.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row1592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(185241/400000), (431781/312500), (1430749/1000000)⟩,
     ⟨(14301/50000), (1419743/2000000), (8242817/10000000)⟩],
    .empty⟩

theorem checked1592 : row1592.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row1593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(937897/2000000), (2731907/2000000), (2894339/2000000)⟩,
     ⟨(2886421/10000000), (6984857/10000000), (8271287/10000000)⟩],
    .empty⟩

theorem checked1593 : row1593.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row1594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4745087/10000000), (6748077/5000000), (7311891/5000000)⟩,
     ⟨(1455517/5000000), (6869581/10000000), (1036577/1250000)⟩],
    .empty⟩

theorem checked1594 : row1594.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row1595 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2384389/5000000), (13327059/10000000), (14662631/10000000)⟩,
     ⟨(1453813/5000000), (1349829/2000000), (4089309/5000000)⟩],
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

end Sharp.Step15.Projection
