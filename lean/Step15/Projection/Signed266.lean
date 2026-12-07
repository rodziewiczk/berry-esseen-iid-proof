module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3724 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3151069/2500000), (1008519/500000), (2684353/1000000)⟩],
    .empty⟩

theorem checked3724 : row3724.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row3725 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12725147/10000000), (19671473/10000000), (5363093/2000000)⟩],
    .empty⟩

theorem checked3725 : row3725.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row3726 : ProjectionRecord :=
  ⟨.defect,
    [⟨(399513/312500), (9563177/5000000), (5343271/2000000)⟩],
    .empty⟩

theorem checked3726 : row3726.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row3727 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1607473/1250000), (18609383/10000000), (26602733/10000000)⟩],
    .empty⟩

theorem checked3727 : row3727.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row3728 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12868753/10000000), (18056011/10000000), (6605069/2500000)⟩],
    .empty⟩

theorem checked3728 : row3728.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row3729 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3224253/2500000), (3507039/2000000), (2622919/1000000)⟩],
    .empty⟩

theorem checked3729 : row3729.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row3730 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6431561/5000000), (265363/156250), (25976601/10000000)⟩],
    .empty⟩

theorem checked3730 : row3730.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row3731 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6403057/5000000), (3286333/2000000), (1284523/500000)⟩],
    .empty⟩

theorem checked3731 : row3731.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row3732 : ProjectionRecord :=
  ⟨.defect,
    [⟨(397581/312500), (7939159/5000000), (12685003/5000000)⟩],
    .empty⟩

theorem checked3732 : row3732.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row3733 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1257989/1000000), (15314413/10000000), (999811/400000)⟩,
     ⟨(1581839/2000000), (302311/312500), (15026337/10000000)⟩],
    .empty⟩

theorem checked3733 : row3733.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row3734 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12456577/10000000), (14786969/10000000), (3077339/1250000)⟩,
     ⟨(7820467/10000000), (4666019/5000000), (7373971/5000000)⟩],
    .empty⟩

theorem checked3734 : row3734.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row3735 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2462487/2000000), (14262307/10000000), (24214997/10000000)⟩,
     ⟨(7717253/10000000), (2247169/2500000), (14442343/10000000)⟩],
    .empty⟩

theorem checked3735 : row3735.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row3736 : ProjectionRecord :=
  ⟨.defect,
    [⟨(605461/500000), (3427857/2500000), (2376023/1000000)⟩,
     ⟨(3799689/5000000), (4322029/5000000), (14107177/10000000)⟩],
    .empty⟩

theorem checked3736 : row3736.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row3737 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5827533/5000000), (1646153/1250000), (4572063/2000000)⟩],
    .empty⟩

theorem checked3737 : row3737.check Seed.band08.val.rho (Seed.band08.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed266 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3724, checked3724⟩
  | ⟨1, _⟩ => ⟨row3725, checked3725⟩
  | ⟨2, _⟩ => ⟨row3726, checked3726⟩
  | ⟨3, _⟩ => ⟨row3727, checked3727⟩
  | ⟨4, _⟩ => ⟨row3728, checked3728⟩
  | ⟨5, _⟩ => ⟨row3729, checked3729⟩
  | ⟨6, _⟩ => ⟨row3730, checked3730⟩
  | ⟨7, _⟩ => ⟨row3731, checked3731⟩
  | ⟨8, _⟩ => ⟨row3732, checked3732⟩
  | ⟨9, _⟩ => ⟨row3733, checked3733⟩
  | ⟨10, _⟩ => ⟨row3734, checked3734⟩
  | ⟨11, _⟩ => ⟨row3735, checked3735⟩
  | ⟨12, _⟩ => ⟨row3736, checked3736⟩
  | ⟨13, _⟩ => ⟨row3737, checked3737⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
