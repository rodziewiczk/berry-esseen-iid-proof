module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1568 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3508877/10000000), (463989/312500), (12537371/10000000)⟩],
    .empty⟩

theorem checked1568 : row1568.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row1569 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3483827/10000000), (3674897/2500000), (3167521/2500000)⟩],
    .empty⟩

theorem checked1569 : row1569.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row1570 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3426769/10000000), (14416291/10000000), (799317/625000)⟩],
    .empty⟩

theorem checked1570 : row1570.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row1571 : ProjectionRecord :=
  ⟨.defect,
    [⟨(423431/1250000), (2831539/2000000), (12922237/10000000)⟩],
    .empty⟩

theorem checked1571 : row1571.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row1572 : ProjectionRecord :=
  ⟨.defect,
    [⟨(133173/400000), (1733827/1250000), (26027/20000)⟩],
    .empty⟩

theorem checked1572 : row1572.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row1573 : ProjectionRecord :=
  ⟨.defect,
    [⟨(817711/2500000), (2716371/2000000), (13091097/10000000)⟩],
    .empty⟩

theorem checked1573 : row1573.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row1574 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3223761/10000000), (6656711/5000000), (13170553/10000000)⟩],
    .empty⟩

theorem checked1574 : row1574.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row1575 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1621803/5000000), (13156907/10000000), (13356133/10000000)⟩],
    .empty⟩

theorem checked1575 : row1575.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row1576 : ProjectionRecord :=
  ⟨.defect,
    [⟨(824257/2500000), (6506293/5000000), (13549443/10000000)⟩],
    .empty⟩

theorem checked1576 : row1576.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row1577 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3348329/10000000), (6430963/5000000), (274607/200000)⟩],
    .empty⟩

theorem checked1577 : row1577.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row1578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1698657/5000000), (12705131/10000000), (1389867/1000000)⟩],
    .empty⟩

theorem checked1578 : row1578.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row1579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(688761/2000000), (2508483/2000000), (14054241/10000000)⟩],
    .empty⟩

theorem checked1579 : row1579.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row1580 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1743819/5000000), (2474801/2000000), (14196927/10000000)⟩],
    .empty⟩

theorem checked1580 : row1580.check Seed.band03.val.rho (Seed.band03.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row1581 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1741513/5000000), (12172431/10000000), (2837239/2000000)⟩],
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

end Sharp.Eighteen.Projection
