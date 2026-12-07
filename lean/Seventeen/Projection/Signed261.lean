module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15343361/10000000), (19392653/10000000), (3471077/1000000)⟩],
    .empty⟩

theorem checked3654 : row3654.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row3655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7649287/5000000), (18978897/10000000), (8590117/2500000)⟩],
    .empty⟩

theorem checked3655 : row3655.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row3656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15207583/10000000), (18532411/10000000), (33968793/10000000)⟩],
    .empty⟩

theorem checked3656 : row3656.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row3657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3783567/2500000), (113219/62500), (16790943/5000000)⟩],
    .empty⟩

theorem checked3657 : row3657.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row3658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3009/2000), (3539343/2000000), (33176387/10000000)⟩],
    .empty⟩

theorem checked3658 : row3658.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row3659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7472159/5000000), (8640717/5000000), (32756059/10000000)⟩],
    .empty⟩

theorem checked3659 : row3659.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row3660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3700129/2500000), (16843529/10000000), (4037407/1250000)⟩],
    .empty⟩

theorem checked3660 : row3660.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row3661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7337197/5000000), (1644657/1000000), (636979/200000)⟩],
    .empty⟩

theorem checked3661 : row3661.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row3662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14506973/10000000), (8013361/5000000), (15682187/5000000)⟩],
    .empty⟩

theorem checked3662 : row3662.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row3663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14355827/10000000), (7816157/5000000), (30885973/10000000)⟩],
    .empty⟩

theorem checked3663 : row3663.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row3664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14168339/10000000), (15219063/10000000), (30377453/10000000)⟩],
    .empty⟩

theorem checked3664 : row3664.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row3665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(279393/200000), (14807921/10000000), (29856557/10000000)⟩],
    .empty⟩

theorem checked3665 : row3665.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row3666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13702121/10000000), (2882961/2000000), (456091/156250)⟩],
    .empty⟩

theorem checked3666 : row3666.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row3667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6595213/5000000), (875941/625000), (28064657/10000000)⟩],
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

end Sharp.Seventeen.Projection
