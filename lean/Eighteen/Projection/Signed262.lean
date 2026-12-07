module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3668 : ProjectionRecord :=
  ⟨.defect,
    [⟨(839713/625000), (9724537/5000000), (32958517/10000000)⟩],
    .empty⟩

theorem checked3668 : row3668.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row3669 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13416081/10000000), (474963/250000), (1305957/400000)⟩],
    .empty⟩

theorem checked3669 : row3669.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row3670 : ProjectionRecord :=
  ⟨.defect,
    [⟨(535159/400000), (18545843/10000000), (32313427/10000000)⟩],
    .empty⟩

theorem checked3670 : row3670.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row3671 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13327829/10000000), (3618963/2000000), (31955933/10000000)⟩],
    .empty⟩

theorem checked3671 : row3671.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row3672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6630623/5000000), (1102763/625000), (15788137/5000000)⟩],
    .empty⟩

theorem checked3672 : row3672.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row3673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13178073/10000000), (3438599/2000000), (15587203/5000000)⟩],
    .empty⟩

theorem checked3673 : row3673.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row3674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3263821/2500000), (3343897/2000000), (30733707/10000000)⟩],
    .empty⟩

theorem checked3674 : row3674.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row3675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12945163/10000000), (8143967/5000000), (30294367/10000000)⟩],
    .empty⟩

theorem checked3675 : row3675.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row3676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12795663/10000000), (247433/156250), (5963541/2000000)⟩],
    .empty⟩

theorem checked3676 : row3676.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row3677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3164797/2500000), (120383/78125), (14671823/5000000)⟩],
    .empty⟩

theorem checked3677 : row3677.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row3678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12485261/10000000), (14962183/10000000), (28834731/10000000)⟩],
    .empty⟩

theorem checked3678 : row3678.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row3679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3075081/2500000), (2903779/2000000), (28311191/10000000)⟩],
    .empty⟩

theorem checked3679 : row3679.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row3680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12056959/10000000), (14076829/10000000), (221429/80000)⟩],
    .empty⟩

theorem checked3680 : row3680.check Seed.band08.val.rho (Seed.band08.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row3681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5784833/5000000), (6822629/5000000), (26526361/10000000)⟩],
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

end Sharp.Eighteen.Projection
