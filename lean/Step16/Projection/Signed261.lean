module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8250667/5000000), (19550519/10000000), (34840057/10000000)⟩],
    .empty⟩

theorem checked3654 : row3654.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 0 := by decide +kernel

def row3655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16452059/10000000), (1913399/1000000), (17243703/5000000)⟩],
    .empty⟩

theorem checked3655 : row3655.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 1 := by decide +kernel

def row3656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16350803/10000000), (18682621/10000000), (34091687/10000000)⟩],
    .empty⟩

theorem checked3656 : row3656.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 2 := by decide +kernel

def row3657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16271217/10000000), (1826257/1000000), (33702631/10000000)⟩],
    .empty⟩

theorem checked3657 : row3657.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 3 := by decide +kernel

def row3658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16174081/10000000), (17841127/10000000), (1040459/312500)⟩],
    .empty⟩

theorem checked3658 : row3658.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 4 := by decide +kernel

def row3659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16065379/10000000), (1088951/625000), (2054523/625000)⟩],
    .empty⟩

theorem checked3659 : row3659.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 5 := by decide +kernel

def row3660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15908143/10000000), (265289/156250), (16205997/5000000)⟩],
    .empty⟩

theorem checked3660 : row3660.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 6 := by decide +kernel

def row3661 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15772379/10000000), (1657633/1000000), (3994981/1250000)⟩],
    .empty⟩

theorem checked3661 : row3661.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 7 := by decide +kernel

def row3662 : ProjectionRecord :=
  ⟨.defect,
    [⟨(487191/312500), (16152183/10000000), (31471909/10000000)⟩],
    .empty⟩

theorem checked3662 : row3662.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 8 := by decide +kernel

def row3663 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15427247/10000000), (15754989/10000000), (3873937/1250000)⟩],
    .empty⟩

theorem checked3663 : row3663.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 9 := by decide +kernel

def row3664 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1903023/1250000), (1533791/1000000), (30480099/10000000)⟩],
    .empty⟩

theorem checked3664 : row3664.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 10 := by decide +kernel

def row3665 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7504403/5000000), (7461327/5000000), (936129/312500)⟩],
    .empty⟩

theorem checked3665 : row3665.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 11 := by decide +kernel

def row3666 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7358027/5000000), (14522183/10000000), (14641947/5000000)⟩],
    .empty⟩

theorem checked3666 : row3666.check Seed.band08.val.rho (Seed.band08.val.signs[5]'(by decide +kernel)) 12 := by decide +kernel

def row3667 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14168149/10000000), (14118829/10000000), (1126283/400000)⟩],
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

end Sharp.Step16.Projection
