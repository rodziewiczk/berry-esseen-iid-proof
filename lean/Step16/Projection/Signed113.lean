module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4396351/10000000), (15424399/10000000), (6212659/5000000)⟩],
    .empty⟩

theorem checked1582 : row1582.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row1583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4406273/10000000), (7666283/5000000), (12609561/10000000)⟩],
    .empty⟩

theorem checked1583 : row1583.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row1584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4342289/10000000), (3011879/2000000), (12735223/10000000)⟩],
    .empty⟩

theorem checked1584 : row1584.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row1585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4277467/10000000), (924/625), (256963/200000)⟩],
    .empty⟩

theorem checked1585 : row1585.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row1586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2118191/5000000), (14538693/10000000), (12978351/10000000)⟩],
    .empty⟩

theorem checked1586 : row1586.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row1587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1052841/2500000), (14358069/10000000), (13155333/10000000)⟩],
    .empty⟩

theorem checked1587 : row1587.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row1588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(65493/156250), (355813/250000), (418069/312500)⟩],
    .empty⟩

theorem checked1588 : row1588.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row1589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4170367/10000000), (14100137/10000000), (1358999/1000000)⟩],
    .empty⟩

theorem checked1589 : row1589.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row1590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(829591/2000000), (13961083/10000000), (3447603/2500000)⟩,
     ⟨(2563101/10000000), (3611929/5000000), (8013693/10000000)⟩],
    .empty⟩

theorem checked1590 : row1590.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row1591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2080227/5000000), (1726941/1250000), (2795847/2000000)⟩,
     ⟨(1296189/5000000), (3553453/5000000), (8067219/10000000)⟩],
    .empty⟩

theorem checked1591 : row1591.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row1592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4217529/10000000), (13663653/10000000), (2831249/2000000)⟩,
     ⟨(523473/2000000), (6994743/10000000), (8099813/10000000)⟩],
    .empty⟩

theorem checked1592 : row1592.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row1593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4272133/10000000), (13505649/10000000), (7160627/5000000)⟩,
     ⟨(1320457/5000000), (1720269/2500000), (8125319/10000000)⟩],
    .empty⟩

theorem checked1593 : row1593.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row1594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2162033/5000000), (6670859/5000000), (7237049/5000000)⟩,
     ⟨(2662967/10000000), (676607/1000000), (2035909/2500000)⟩],
    .empty⟩

theorem checked1594 : row1594.check Seed.band03.val.rho (Seed.band03.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row1595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4346149/10000000), (13172073/10000000), (14513221/10000000)⟩,
     ⟨(66653/250000), (3323131/5000000), (4031629/5000000)⟩],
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

end Sharp.Step16.Projection
