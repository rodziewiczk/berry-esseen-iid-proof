module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15137411/10000000), (2622639/1250000), (15027711/5000000)⟩],
    .empty⟩

theorem checked4158 : row4158.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row4159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15257727/10000000), (20443931/10000000), (29931571/10000000)⟩],
    .empty⟩

theorem checked4159 : row4159.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row4160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15307973/10000000), (4967819/2500000), (14867997/5000000)⟩],
    .empty⟩

theorem checked4160 : row4160.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row4161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(306487/200000), (9645903/5000000), (29494947/10000000)⟩],
    .empty⟩

theorem checked4161 : row4161.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row4162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15358201/10000000), (585773/312500), (2924263/1000000)⟩],
    .empty⟩

theorem checked4162 : row4162.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row4163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3830601/2500000), (9082949/5000000), (7231741/2500000)⟩],
    .empty⟩

theorem checked4163 : row4163.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row4164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15253603/10000000), (17583313/10000000), (3571599/1250000)⟩],
    .empty⟩

theorem checked4164 : row4164.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row4165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15122261/10000000), (8487847/5000000), (28163979/10000000)⟩],
    .empty⟩

theorem checked4165 : row4165.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row4166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1874967/1250000), (16400361/10000000), (27745237/10000000)⟩,
     ⟨(9586189/10000000), (10726373/10000000), (4263791/2500000)⟩],
    .empty⟩

theorem checked4166 : row4166.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row4167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2962551/2000000), (7907469/5000000), (27273603/10000000)⟩,
     ⟨(1896121/2000000), (5174217/5000000), (16718593/10000000)⟩],
    .empty⟩

theorem checked4167 : row4167.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row4168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3661019/2500000), (15262897/10000000), (26799901/10000000)⟩,
     ⟨(9365401/10000000), (4989423/5000000), (2045981/1250000)⟩],
    .empty⟩

theorem checked4168 : row4168.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row4169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7204983/5000000), (587391/400000), (26274889/10000000)⟩,
     ⟨(9228291/10000000), (384193/400000), (15976673/10000000)⟩],
    .empty⟩

theorem checked4169 : row4169.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row4170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7077303/5000000), (7055977/5000000), (3215729/1250000)⟩,
     ⟨(9076847/10000000), (9232423/10000000), (1945343/1250000)⟩],
    .empty⟩

theorem checked4170 : row4170.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row4171 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(13516779/10000000), (3379887/2500000), (24589321/10000000)⟩],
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

end Sharp.Step15.Projection
