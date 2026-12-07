module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4008863/5000000), (9538973/5000000), (2831/1600)⟩],
    .empty⟩

theorem checked3808 : row3808.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row3809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8051127/10000000), (18866627/10000000), (2261257/1250000)⟩],
    .empty⟩

theorem checked3809 : row3809.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row3810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3980961/5000000), (18411793/10000000), (18403/10000)⟩],
    .empty⟩

theorem checked3810 : row3810.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row3811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2019069/2500000), (3589083/2000000), (18662391/10000000)⟩],
    .empty⟩

theorem checked3811 : row3811.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row3812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4102257/5000000), (348799/200000), (18841893/10000000)⟩],
    .empty⟩

theorem checked3812 : row3812.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row3813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1044539/1250000), (8479817/5000000), (9502129/5000000)⟩],
    .empty⟩

theorem checked3813 : row3813.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row3814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1057047/1250000), (164529/100000), (19093217/10000000)⟩],
    .empty⟩

theorem checked3814 : row3814.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row3815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8681739/10000000), (16159507/10000000), (19386807/10000000)⟩],
    .empty⟩

theorem checked3815 : row3815.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row3816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8869243/10000000), (15907691/10000000), (1973867/1000000)⟩],
    .empty⟩

theorem checked3816 : row3816.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row3817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2259953/2500000), (15634083/10000000), (20049049/10000000)⟩,
     ⟨(2486713/5000000), (8297337/10000000), (11245207/10000000)⟩],
    .empty⟩

theorem checked3817 : row3817.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row3818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(457451/500000), (15303907/10000000), (4057167/2000000)⟩,
     ⟨(1251791/2500000), (1611541/2000000), (280293/250000)⟩],
    .empty⟩

theorem checked3818 : row3818.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row3819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(580093/625000), (749483/500000), (20511663/10000000)⟩,
     ⟨(5032809/10000000), (1954641/2500000), (5578669/5000000)⟩],
    .empty⟩

theorem checked3819 : row3819.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row3820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4677373/5000000), (1828053/1250000), (5166631/2500000)⟩,
     ⟨(5042721/10000000), (7570839/10000000), (11060933/10000000)⟩],
    .empty⟩

theorem checked3820 : row3820.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row3821 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4684539/5000000), (14282519/10000000), (20654707/10000000)⟩],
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

end Sharp.Step15.Projection
