module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6963083/5000000), (20777689/10000000), (29862227/10000000)⟩],
    .empty⟩

theorem checked4158 : row4158.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row4159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2805913/2000000), (20241709/10000000), (29724483/10000000)⟩],
    .empty⟩

theorem checked4159 : row4159.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row4160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7034773/5000000), (9836069/5000000), (14757993/5000000)⟩],
    .empty⟩

theorem checked4160 : row4160.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row4161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14078129/10000000), (1193521/625000), (29261867/10000000)⟩],
    .empty⟩

theorem checked4161 : row4161.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row4162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14063453/10000000), (4630447/2500000), (2896999/1000000)⟩],
    .empty⟩

theorem checked4162 : row4162.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row4163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14017991/10000000), (4485787/2500000), (14318701/5000000)⟩],
    .empty⟩

theorem checked4163 : row4163.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row4164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(557983/400000), (8683633/5000000), (14135589/5000000)⟩],
    .empty⟩

theorem checked4164 : row4164.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row4165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3463779/2500000), (3358413/2000000), (27870913/10000000)⟩],
    .empty⟩

theorem checked4165 : row4165.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row4166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2739601/2000000), (3240001/2000000), (6853571/2500000)⟩],
    .empty⟩

theorem checked4166 : row4166.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row4167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13551151/10000000), (1564561/1000000), (26950059/10000000)⟩],
    .empty⟩

theorem checked4167 : row4167.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row4168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13350897/10000000), (15070661/10000000), (2643797/1000000)⟩],
    .empty⟩

theorem checked4168 : row4168.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row4169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1312659/1000000), (2899543/2000000), (3237249/1250000)⟩],
    .empty⟩

theorem checked4169 : row4169.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row4170 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12882563/10000000), (2785999/2000000), (25333693/10000000)⟩],
    .empty⟩

theorem checked4170 : row4170.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row4171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12277323/10000000), (13344387/10000000), (6040507/2500000)⟩],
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

end Sharp.Step16.Projection
