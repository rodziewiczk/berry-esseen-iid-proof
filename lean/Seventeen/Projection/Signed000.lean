module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row0 : ProjectionRecord :=
  ⟨.defect,
    [⟨(45679/100000), (2469239/2000000), (17328587/10000000)⟩],
    .empty⟩

theorem checked0 : row0.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2284231/5000000), (61711/50000), (3465259/2000000)⟩],
    .empty⟩

theorem checked1 : row1.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row2 : ProjectionRecord :=
  ⟨.defect,
    [⟨(284243/625000), (6152947/5000000), (8647493/5000000)⟩],
    .empty⟩

theorem checked2 : row2.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1137099/2500000), (12301667/10000000), (54039/31250)⟩],
    .empty⟩

theorem checked3 : row3.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row4 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4548877/10000000), (12297321/10000000), (17289859/10000000)⟩],
    .empty⟩

theorem checked4 : row4.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row5 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4547471/10000000), (12292857/10000000), (8639459/5000000)⟩],
    .empty⟩

theorem checked5 : row5.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row6 : ProjectionRecord :=
  ⟨.defect,
    [⟨(567759/1250000), (12288277/10000000), (17250369/10000000)⟩],
    .empty⟩

theorem checked6 : row6.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row7 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4536641/10000000), (12283581/10000000), (17221681/10000000)⟩],
    .empty⟩

theorem checked7 : row7.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row8 : ProjectionRecord :=
  ⟨.defect,
    [⟨(566397/1250000), (3067919/2500000), (3438571/2000000)⟩],
    .empty⟩

theorem checked8 : row8.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row9 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4525679/10000000), (1224611/1000000), (17163893/10000000)⟩],
    .empty⟩

theorem checked9 : row9.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row10 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4520151/10000000), (3055139/2500000), (17134797/10000000)⟩],
    .empty⟩

theorem checked10 : row10.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row11 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4514591/10000000), (6097507/5000000), (17105569/10000000)⟩],
    .empty⟩

theorem checked11 : row11.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row12 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4509001/10000000), (6084857/5000000), (1707621/1000000)⟩],
    .empty⟩

theorem checked12 : row12.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row13 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4503381/10000000), (6072671/5000000), (17046723/10000000)⟩],
    .empty⟩

theorem checked13 : row13.check Seed.band00.val.rho (Seed.band00.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed000 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row0, checked0⟩
  | ⟨1, _⟩ => ⟨row1, checked1⟩
  | ⟨2, _⟩ => ⟨row2, checked2⟩
  | ⟨3, _⟩ => ⟨row3, checked3⟩
  | ⟨4, _⟩ => ⟨row4, checked4⟩
  | ⟨5, _⟩ => ⟨row5, checked5⟩
  | ⟨6, _⟩ => ⟨row6, checked6⟩
  | ⟨7, _⟩ => ⟨row7, checked7⟩
  | ⟨8, _⟩ => ⟨row8, checked8⟩
  | ⟨9, _⟩ => ⟨row9, checked9⟩
  | ⟨10, _⟩ => ⟨row10, checked10⟩
  | ⟨11, _⟩ => ⟨row11, checked11⟩
  | ⟨12, _⟩ => ⟨row12, checked12⟩
  | ⟨13, _⟩ => ⟨row13, checked13⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
