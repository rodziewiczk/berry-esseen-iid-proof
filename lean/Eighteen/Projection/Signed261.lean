module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(356791/250000), (3827949/2000000), (17247369/5000000)⟩],
    .empty⟩

theorem checked3654 : row3654.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row3655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(142327/100000), (146384/78125), (2134617/625000)⟩],
    .empty⟩

theorem checked3655 : row3655.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row3656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14181689/10000000), (916539/500000), (4224363/1250000)⟩],
    .empty⟩

theorem checked3656 : row3656.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row3657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14117159/10000000), (8962177/5000000), (208859/62500)⟩],
    .empty⟩

theorem checked3657 : row3657.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row3658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14037889/10000000), (1751677/1000000), (16510607/5000000)⟩],
    .empty⟩

theorem checked3658 : row3658.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row3659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1743417/1250000), (2138913/1250000), (254761/78125)⟩],
    .empty⟩

theorem checked3659 : row3659.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row3660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13817987/10000000), (16690167/10000000), (32162083/10000000)⟩],
    .empty⟩

theorem checked3660 : row3660.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row3661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2740639/2000000), (16301609/10000000), (31719439/10000000)⟩],
    .empty⟩

theorem checked3661 : row3661.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row3662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6775621/5000000), (15891283/10000000), (31243461/10000000)⟩],
    .empty⟩

theorem checked3662 : row3662.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row3663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(335323/250000), (7752329/5000000), (6154433/2000000)⟩],
    .empty⟩

theorem checked3663 : row3663.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row3664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1655173/1250000), (15099717/10000000), (7567799/2500000)⟩],
    .empty⟩

theorem checked3664 : row3664.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row3665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2611883/2000000), (1469671/1000000), (29757689/10000000)⟩],
    .empty⟩

theorem checked3665 : row3665.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row3666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12788113/10000000), (14295819/10000000), (29071173/10000000)⟩],
    .empty⟩

theorem checked3666 : row3666.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row3667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12334381/10000000), (1740161/1250000), (27973721/10000000)⟩],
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

end Sharp.Eighteen.Projection
