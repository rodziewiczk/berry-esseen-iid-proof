module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6211557/10000000), (4648597/2500000), (8595157/5000000)⟩],
    .empty⟩

theorem checked3808 : row3808.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row3809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1557039/2500000), (9191701/5000000), (17571567/10000000)⟩],
    .empty⟩

theorem checked3809 : row3809.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row3810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(768271/1250000), (1120169/625000), (4468373/2500000)⟩],
    .empty⟩

theorem checked3810 : row3810.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row3811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(77507/125000), (4356297/2500000), (3619271/2000000)⟩],
    .empty⟩

theorem checked3811 : row3811.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row3812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6326733/10000000), (8473251/5000000), (9147701/5000000)⟩],
    .empty⟩

theorem checked3812 : row3812.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row3813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3220127/5000000), (4115317/2500000), (9222753/5000000)⟩],
    .empty⟩

theorem checked3813 : row3813.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row3814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1629091/2500000), (7977267/5000000), (18526097/10000000)⟩],
    .empty⟩

theorem checked3814 : row3814.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row3815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(332959/500000), (7812413/5000000), (18775993/10000000)⟩],
    .empty⟩

theorem checked3815 : row3815.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row3816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(170141/250000), (1921241/1250000), (19113213/10000000)⟩],
    .empty⟩

theorem checked3816 : row3816.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row3817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1734417/2500000), (15093211/10000000), (19407679/10000000)⟩],
    .empty⟩

theorem checked3817 : row3817.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row3818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3527049/5000000), (7397863/5000000), (19658781/10000000)⟩],
    .empty⟩

theorem checked3818 : row3818.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row3819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7125689/10000000), (14453129/10000000), (9918441/5000000)⟩],
    .empty⟩

theorem checked3819 : row3819.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row3820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1794583/2500000), (7051239/5000000), (19966899/10000000)⟩],
    .empty⟩

theorem checked3820 : row3820.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row3821 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7159167/10000000), (13761669/10000000), (3975689/2000000)⟩],
    .empty⟩

theorem checked3821 : row3821.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed272 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3808, checked3808⟩
  | ⟨1, _⟩ => ⟨row3809, checked3809⟩
  | ⟨2, _⟩ => ⟨row3810, checked3810⟩
  | ⟨3, _⟩ => ⟨row3811, checked3811⟩
  | ⟨4, _⟩ => ⟨row3812, checked3812⟩
  | ⟨5, _⟩ => ⟨row3813, checked3813⟩
  | ⟨6, _⟩ => ⟨row3814, checked3814⟩
  | ⟨7, _⟩ => ⟨row3815, checked3815⟩
  | ⟨8, _⟩ => ⟨row3816, checked3816⟩
  | ⟨9, _⟩ => ⟨row3817, checked3817⟩
  | ⟨10, _⟩ => ⟨row3818, checked3818⟩
  | ⟨11, _⟩ => ⟨row3819, checked3819⟩
  | ⟨12, _⟩ => ⟨row3820, checked3820⟩
  | ⟨13, _⟩ => ⟨row3821, checked3821⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
