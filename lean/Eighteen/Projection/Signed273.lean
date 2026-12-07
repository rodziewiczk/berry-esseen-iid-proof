module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6633243/10000000), (18959509/10000000), (26413/16000)⟩],
    .empty⟩

theorem checked3822 : row3822.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row3823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(207493/312500), (18774191/10000000), (8440689/5000000)⟩],
    .empty⟩

theorem checked3823 : row3823.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row3824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(327923/500000), (9164833/5000000), (860379/500000)⟩],
    .empty⟩

theorem checked3824 : row3824.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row3825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6497519/10000000), (8950753/5000000), (17511121/10000000)⟩],
    .empty⟩

theorem checked3825 : row3825.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row3826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6434469/10000000), (8706731/5000000), (3542919/2000000)⟩],
    .empty⟩

theorem checked3826 : row3826.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row3827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6559633/10000000), (169621/100000), (17905887/10000000)⟩],
    .empty⟩

theorem checked3827 : row3827.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row3828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1687051/2500000), (8352531/5000000), (182751/100000)⟩],
    .empty⟩

theorem checked3828 : row3828.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row3829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3455917/5000000), (824083/500000), (18675717/10000000)⟩],
    .empty⟩

theorem checked3829 : row3829.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row3830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7063933/10000000), (811767/500000), (19036169/10000000)⟩],
    .empty⟩

theorem checked3830 : row3830.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row3831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1440601/2000000), (319339/200000), (9677767/5000000)⟩],
    .empty⟩

theorem checked3831 : row3831.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row3832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7327753/10000000), (3919357/2500000), (2454133/1250000)⟩],
    .empty⟩

theorem checked3832 : row3832.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row3833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7437077/10000000), (7683907/5000000), (19868171/10000000)⟩,
     ⟨(53971/125000), (8072773/10000000), (2691847/2500000)⟩],
    .empty⟩

theorem checked3833 : row3833.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row3834 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7530077/10000000), (15039249/10000000), (2006041/1000000)⟩],
    .empty⟩

theorem checked3834 : row3834.check Seed.band08.val.rho (Seed.band08.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row3835 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(150663/200000), (3667641/2500000), (20069603/10000000)⟩],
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

end Sharp.Eighteen.Projection
