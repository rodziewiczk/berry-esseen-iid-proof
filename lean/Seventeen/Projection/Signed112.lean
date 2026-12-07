module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3791631/10000000), (2990827/2000000), (3162837/2500000)⟩],
    .empty⟩

theorem checked1568 : row1568.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row1569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1882527/5000000), (7402889/5000000), (319573/250000)⟩],
    .empty⟩

theorem checked1569 : row1569.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row1570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3704521/10000000), (2904529/2000000), (12900799/10000000)⟩],
    .empty⟩

theorem checked1570 : row1570.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row1571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1831991/5000000), (1783201/1250000), (6517149/5000000)⟩],
    .empty⟩

theorem checked1571 : row1571.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row1572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(720461/2000000), (6989367/5000000), (3281129/2500000)⟩],
    .empty⟩

theorem checked1572 : row1572.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row1573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(44253/125000), (13690197/10000000), (13201109/10000000)⟩],
    .empty⟩

theorem checked1573 : row1573.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row1574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(27268/78125), (13421899/10000000), (13279517/10000000)⟩],
    .empty⟩

theorem checked1574 : row1574.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row1575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3511201/10000000), (1326571/1000000), (673213/500000)⟩],
    .empty⟩

theorem checked1575 : row1575.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row1576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3567929/10000000), (13121811/10000000), (13656859/10000000)⟩],
    .empty⟩

theorem checked1576 : row1576.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row1577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3622407/10000000), (648579/500000), (13837097/10000000)⟩],
    .empty⟩

theorem checked1577 : row1577.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row1578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3674427/10000000), (12815217/10000000), (14004789/10000000)⟩],
    .empty⟩

theorem checked1578 : row1578.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row1579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3723801/10000000), (2530587/2000000), (566391/400000)⟩,
     ⟨(1081199/5000000), (6292677/10000000), (1539533/2000000)⟩],
    .empty⟩

theorem checked1579 : row1579.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row1580 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(942589/2500000), (12484959/10000000), (3575479/2500000)⟩],
    .empty⟩

theorem checked1580 : row1580.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row1581 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(235271/625000), (491297/400000), (14289723/10000000)⟩],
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

end Sharp.Seventeen.Projection
