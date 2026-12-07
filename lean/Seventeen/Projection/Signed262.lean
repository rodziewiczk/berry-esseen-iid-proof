module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3595561/2500000), (4895983/2500000), (33070229/10000000)⟩],
    .empty⟩

theorem checked3668 : row3668.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row3669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14360411/10000000), (1913097/1000000), (2047401/625000)⟩],
    .empty⟩

theorem checked3669 : row3669.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row3670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14319279/10000000), (18675513/10000000), (2026279/625000)⟩],
    .empty⟩

theorem checked3670 : row3670.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row3671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7131867/5000000), (18222139/10000000), (32060939/10000000)⟩],
    .empty⟩

theorem checked3671 : row3671.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row3672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1419183/1000000), (17769211/10000000), (6335867/2000000)⟩],
    .empty⟩

theorem checked3672 : row3672.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row3673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14101903/10000000), (17315321/10000000), (31275297/10000000)⟩],
    .empty⟩

theorem checked3673 : row3673.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row3674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3492071/2500000), (8418901/5000000), (7707843/2500000)⟩],
    .empty⟩

theorem checked3674 : row3674.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row3675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6925113/5000000), (16399799/10000000), (7597581/2500000)⟩],
    .empty⟩

theorem checked3675 : row3675.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row3676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13688367/10000000), (15943821/10000000), (29910643/10000000)⟩],
    .empty⟩

theorem checked3676 : row3676.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row3677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13542363/10000000), (3878749/2500000), (29435011/10000000)⟩],
    .empty⟩

theorem checked3677 : row3677.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row3678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13354673/10000000), (15064489/10000000), (14461629/5000000)⟩],
    .empty⟩

theorem checked3678 : row3678.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row3679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13155367/10000000), (3654399/2500000), (28396979/10000000)⟩],
    .empty⟩

theorem checked3679 : row3679.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row3680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2577759/2000000), (5667/4000), (693953/250000)⟩],
    .empty⟩

theorem checked3680 : row3680.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row3681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1236993/1000000), (13733259/10000000), (13302419/5000000)⟩],
    .empty⟩

theorem checked3681 : row3681.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed262 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3668, checked3668⟩
  | ⟨1, _⟩ => ⟨row3669, checked3669⟩
  | ⟨2, _⟩ => ⟨row3670, checked3670⟩
  | ⟨3, _⟩ => ⟨row3671, checked3671⟩
  | ⟨4, _⟩ => ⟨row3672, checked3672⟩
  | ⟨5, _⟩ => ⟨row3673, checked3673⟩
  | ⟨6, _⟩ => ⟨row3674, checked3674⟩
  | ⟨7, _⟩ => ⟨row3675, checked3675⟩
  | ⟨8, _⟩ => ⟨row3676, checked3676⟩
  | ⟨9, _⟩ => ⟨row3677, checked3677⟩
  | ⟨10, _⟩ => ⟨row3678, checked3678⟩
  | ⟨11, _⟩ => ⟨row3679, checked3679⟩
  | ⟨12, _⟩ => ⟨row3680, checked3680⟩
  | ⟨13, _⟩ => ⟨row3681, checked3681⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
