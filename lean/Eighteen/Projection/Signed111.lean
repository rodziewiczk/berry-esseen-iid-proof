module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1554 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3384687/10000000), (14450943/10000000), (406781/312500)⟩],
    .empty⟩

theorem checked1554 : row1554.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row1555 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1696851/5000000), (289093/200000), (2628199/2000000)⟩],
    .empty⟩

theorem checked1555 : row1555.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row1556 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3365697/10000000), (3553073/2500000), (6645803/5000000)⟩],
    .empty⟩

theorem checked1556 : row1556.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row1557 : ProjectionRecord :=
  ⟨.defect,
    [⟨(206893/625000), (1741013/1250000), (13386243/10000000)⟩],
    .empty⟩

theorem checked1557 : row1557.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row1558 : ProjectionRecord :=
  ⟨.defect,
    [⟨(203401/625000), (13641961/10000000), (13466491/10000000)⟩],
    .empty⟩

theorem checked1558 : row1558.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row1559 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3233463/10000000), (13354049/10000000), (270649/200000)⟩],
    .empty⟩

theorem checked1559 : row1559.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row1560 : ProjectionRecord :=
  ⟨.defect,
    [⟨(162469/500000), (6532277/5000000), (54337/40000)⟩],
    .empty⟩

theorem checked1560 : row1560.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row1561 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3262609/10000000), (3193793/2500000), (13622057/10000000)⟩],
    .empty⟩

theorem checked1561 : row1561.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row1562 : ProjectionRecord :=
  ⟨.defect,
    [⟨(412193/1250000), (6271531/5000000), (548037/400000)⟩],
    .empty⟩

theorem checked1562 : row1562.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row1563 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3347389/10000000), (6197763/5000000), (1387159/1000000)⟩],
    .empty⟩

theorem checked1563 : row1563.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row1564 : ProjectionRecord :=
  ⟨.defect,
    [⟨(424333/1250000), (19587/16000), (14029189/10000000)⟩],
    .empty⟩

theorem checked1564 : row1564.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row1565 : ProjectionRecord :=
  ⟨.defect,
    [⟨(687841/2000000), (6041167/5000000), (14173583/10000000)⟩],
    .empty⟩

theorem checked1565 : row1565.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row1566 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3454037/10000000), (5941043/5000000), (14266679/10000000)⟩],
    .empty⟩

theorem checked1566 : row1566.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row1567 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1713273/5000000), (11718531/10000000), (7054431/5000000)⟩],
    .empty⟩

theorem checked1567 : row1567.check Seed.band03.val.rho (Seed.band03.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed111 : SignedCertificate Seed.band03.val.rho
    (Seed.band03.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1554, checked1554⟩
  | ⟨1, _⟩ => ⟨row1555, checked1555⟩
  | ⟨2, _⟩ => ⟨row1556, checked1556⟩
  | ⟨3, _⟩ => ⟨row1557, checked1557⟩
  | ⟨4, _⟩ => ⟨row1558, checked1558⟩
  | ⟨5, _⟩ => ⟨row1559, checked1559⟩
  | ⟨6, _⟩ => ⟨row1560, checked1560⟩
  | ⟨7, _⟩ => ⟨row1561, checked1561⟩
  | ⟨8, _⟩ => ⟨row1562, checked1562⟩
  | ⟨9, _⟩ => ⟨row1563, checked1563⟩
  | ⟨10, _⟩ => ⟨row1564, checked1564⟩
  | ⟨11, _⟩ => ⟨row1565, checked1565⟩
  | ⟨12, _⟩ => ⟨row1566, checked1566⟩
  | ⟨13, _⟩ => ⟨row1567, checked1567⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
