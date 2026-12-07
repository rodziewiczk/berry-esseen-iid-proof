module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2405619/2000000), (10230427/5000000), (14794151/5000000)⟩],
    .empty⟩

theorem checked4158 : row4158.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row4159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1514871/1250000), (4981763/2500000), (2945443/1000000)⟩],
    .empty⟩

theorem checked4159 : row4159.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row4160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12157587/10000000), (19362807/10000000), (14626159/5000000)⟩],
    .empty⟩

theorem checked4160 : row4160.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row4161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12169521/10000000), (4698317/2500000), (29005091/10000000)⟩],
    .empty⟩

theorem checked4161 : row4161.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row4162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1519953/1250000), (18223847/10000000), (28718867/10000000)⟩],
    .empty⟩

theorem checked4162 : row4162.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row4163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(378861/312500), (17651251/10000000), (1774527/625000)⟩],
    .empty⟩

theorem checked4163 : row4163.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row4164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(482641/400000), (3416077/2000000), (14015621/5000000)⟩],
    .empty⟩

theorem checked4164 : row4164.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row4165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11985437/10000000), (8255303/5000000), (27635739/10000000)⟩],
    .empty⟩

theorem checked4165 : row4165.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row4166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5927061/5000000), (7968233/5000000), (2718691/1000000)⟩],
    .empty⟩

theorem checked4166 : row4166.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row4167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5864059/5000000), (15387711/10000000), (2672763/1000000)⟩],
    .empty⟩

theorem checked4167 : row4167.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row4168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11557463/10000000), (7410193/5000000), (6555503/2500000)⟩],
    .empty⟩

theorem checked4168 : row4168.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row4169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5683179/5000000), (2851159/2000000), (25688889/10000000)⟩],
    .empty⟩

theorem checked4169 : row4169.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row4170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1115767/1000000), (13696349/10000000), (25131147/10000000)⟩],
    .empty⟩

theorem checked4170 : row4170.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row4171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2658077/2500000), (6560781/5000000), (4793151/2000000)⟩],
    .empty⟩

theorem checked4171 : row4171.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed297 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4158, checked4158⟩
  | ⟨1, _⟩ => ⟨row4159, checked4159⟩
  | ⟨2, _⟩ => ⟨row4160, checked4160⟩
  | ⟨3, _⟩ => ⟨row4161, checked4161⟩
  | ⟨4, _⟩ => ⟨row4162, checked4162⟩
  | ⟨5, _⟩ => ⟨row4163, checked4163⟩
  | ⟨6, _⟩ => ⟨row4164, checked4164⟩
  | ⟨7, _⟩ => ⟨row4165, checked4165⟩
  | ⟨8, _⟩ => ⟨row4166, checked4166⟩
  | ⟨9, _⟩ => ⟨row4167, checked4167⟩
  | ⟨10, _⟩ => ⟨row4168, checked4168⟩
  | ⟨11, _⟩ => ⟨row4169, checked4169⟩
  | ⟨12, _⟩ => ⟨row4170, checked4170⟩
  | ⟨13, _⟩ => ⟨row4171, checked4171⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
