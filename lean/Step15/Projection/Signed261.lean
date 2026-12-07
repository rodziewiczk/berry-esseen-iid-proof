module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8927963/5000000), (19738421/10000000), (2187143/625000)⟩],
    .empty⟩

theorem checked3654 : row3654.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row3655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1112577/625000), (9659333/5000000), (6927777/2000000)⟩],
    .empty⟩

theorem checked3655 : row3655.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row3656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17687429/10000000), (18861609/10000000), (1369537/400000)⟩],
    .empty⟩

theorem checked3656 : row3656.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row3657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3520081/2000000), (18438443/10000000), (4230857/1250000)⟩],
    .empty⟩

theorem checked3657 : row3657.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row3658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17493861/10000000), (18013339/10000000), (33436027/10000000)⟩],
    .empty⟩

theorem checked3658 : row3658.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row3659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4343933/2500000), (17592371/10000000), (33011377/10000000)⟩],
    .empty⟩

theorem checked3659 : row3659.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row3660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8601189/5000000), (1071393/625000), (6509363/2000000)⟩],
    .empty⟩

theorem checked3660 : row3660.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row3661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17055349/10000000), (4182847/2500000), (802313/250000)⟩],
    .empty⟩

theorem checked3661 : row3661.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row3662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8427687/5000000), (16302223/10000000), (31600637/10000000)⟩,
     ⟨(1141187/1000000), (11649347/10000000), (19762799/10000000)⟩],
    .empty⟩

theorem checked3662 : row3662.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row3663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(833937/500000), (1987719/1250000), (31117847/10000000)⟩,
     ⟨(5656939/5000000), (2839269/2500000), (19421689/10000000)⟩],
    .empty⟩

theorem checked3663 : row3663.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row3664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8228649/5000000), (7740117/5000000), (15301553/5000000)⟩,
     ⟨(1400557/1250000), (55319/50000), (19057581/10000000)⟩],
    .empty⟩

theorem checked3664 : row3664.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row3665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8108363/5000000), (3011251/2000000), (375903/125000)⟩,
     ⟨(2218049/2000000), (2692729/2500000), (9345379/5000000)⟩],
    .empty⟩

theorem checked3665 : row3665.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row3666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3974993/2500000), (14651719/10000000), (3674671/1250000)⟩,
     ⟨(5469649/5000000), (10470993/10000000), (364827/200000)⟩],
    .empty⟩

theorem checked3666 : row3666.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row3667 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3827549/2500000), (14244139/10000000), (28268639/10000000)⟩],
    .empty⟩

theorem checked3667 : row3667.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed261 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[5]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3654, checked3654⟩
  | ⟨1, _⟩ => ⟨row3655, checked3655⟩
  | ⟨2, _⟩ => ⟨row3656, checked3656⟩
  | ⟨3, _⟩ => ⟨row3657, checked3657⟩
  | ⟨4, _⟩ => ⟨row3658, checked3658⟩
  | ⟨5, _⟩ => ⟨row3659, checked3659⟩
  | ⟨6, _⟩ => ⟨row3660, checked3660⟩
  | ⟨7, _⟩ => ⟨row3661, checked3661⟩
  | ⟨8, _⟩ => ⟨row3662, checked3662⟩
  | ⟨9, _⟩ => ⟨row3663, checked3663⟩
  | ⟨10, _⟩ => ⟨row3664, checked3664⟩
  | ⟨11, _⟩ => ⟨row3665, checked3665⟩
  | ⟨12, _⟩ => ⟨row3666, checked3666⟩
  | ⟨13, _⟩ => ⟨row3667, checked3667⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
