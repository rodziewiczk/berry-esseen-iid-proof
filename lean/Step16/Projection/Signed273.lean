module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7784097/10000000), (9621543/5000000), (2101339/1250000)⟩],
    .empty⟩

theorem checked3822 : row3822.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row3823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7793141/10000000), (4762623/2500000), (8597159/5000000)⟩],
    .empty⟩

theorem checked3823 : row3823.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row3824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7739603/10000000), (18637509/10000000), (4390299/2500000)⟩],
    .empty⟩

theorem checked3824 : row3824.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row3825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7647813/10000000), (18187999/10000000), (2231439/1250000)⟩],
    .empty⟩

theorem checked3825 : row3825.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row3826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7627799/10000000), (17728249/10000000), (18092471/10000000)⟩],
    .empty⟩

theorem checked3826 : row3826.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row3827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7746867/10000000), (17251467/10000000), (9134303/5000000)⟩],
    .empty⟩

theorem checked3827 : row3827.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row3828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7972101/10000000), (16998313/10000000), (9326637/5000000)⟩],
    .empty⟩

theorem checked3828 : row3828.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row3829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1640517/2000000), (16808067/10000000), (19098473/10000000)⟩],
    .empty⟩

theorem checked3829 : row3829.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row3830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8383787/10000000), (16563689/10000000), (19474637/10000000)⟩],
    .empty⟩

theorem checked3830 : row3830.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row3831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1710151/2000000), (4074313/2500000), (19810747/10000000)⟩,
     ⟨(2524511/5000000), (548363/625000), (11406731/10000000)⟩],
    .empty⟩

theorem checked3831 : row3831.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row3832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1740391/2000000), (2001209/1250000), (1005301/500000)⟩,
     ⟨(5084099/10000000), (533981/625000), (2844911/2500000)⟩],
    .empty⟩

theorem checked3832 : row3832.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row3833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2209017/2500000), (15701961/10000000), (1272489/625000)⟩,
     ⟨(5107663/10000000), (4153391/5000000), (1415223/1250000)⟩],
    .empty⟩

theorem checked3833 : row3833.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row3834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2237999/2500000), (1537523/1000000), (20571671/10000000)⟩,
     ⟨(2559681/5000000), (2016019/2500000), (112319/100000)⟩],
    .empty⟩

theorem checked3834 : row3834.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row3835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(896037/1000000), (14998391/10000000), (10300789/5000000)⟩,
     ⟨(2539827/5000000), (1951411/2500000), (5495351/5000000)⟩],
    .empty⟩

theorem checked3835 : row3835.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed273 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3822, checked3822⟩
  | ⟨1, _⟩ => ⟨row3823, checked3823⟩
  | ⟨2, _⟩ => ⟨row3824, checked3824⟩
  | ⟨3, _⟩ => ⟨row3825, checked3825⟩
  | ⟨4, _⟩ => ⟨row3826, checked3826⟩
  | ⟨5, _⟩ => ⟨row3827, checked3827⟩
  | ⟨6, _⟩ => ⟨row3828, checked3828⟩
  | ⟨7, _⟩ => ⟨row3829, checked3829⟩
  | ⟨8, _⟩ => ⟨row3830, checked3830⟩
  | ⟨9, _⟩ => ⟨row3831, checked3831⟩
  | ⟨10, _⟩ => ⟨row3832, checked3832⟩
  | ⟨11, _⟩ => ⟨row3833, checked3833⟩
  | ⟨12, _⟩ => ⟨row3834, checked3834⟩
  | ⟨13, _⟩ => ⟨row3835, checked3835⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
