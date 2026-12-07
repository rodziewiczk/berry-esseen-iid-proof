module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12905381/10000000), (20606343/10000000), (742849/250000)⟩],
    .empty⟩

theorem checked4158 : row4158.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row4159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13002113/10000000), (4014309/2000000), (29578309/10000000)⟩],
    .empty⟩

theorem checked4159 : row4159.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row4160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13041501/10000000), (19504829/10000000), (7343311/2500000)⟩],
    .empty⟩

theorem checked4160 : row4160.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row4161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13052051/10000000), (9466197/5000000), (14561419/5000000)⟩],
    .empty⟩

theorem checked4161 : row4161.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row4162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3260009/2500000), (18360593/10000000), (14416999/5000000)⟩],
    .empty⟩

theorem checked4162 : row4162.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row4163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(649987/500000), (8892601/5000000), (14252363/5000000)⟩],
    .empty⟩

theorem checked4163 : row4163.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row4164 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1617153/1250000), (8606003/5000000), (7035301/2500000)⟩],
    .empty⟩

theorem checked4164 : row4164.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row4165 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12850247/10000000), (8319739/5000000), (5548699/2000000)⟩],
    .empty⟩

theorem checked4165 : row4165.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row4166 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6353573/5000000), (16057277/10000000), (5458211/2000000)⟩],
    .empty⟩

theorem checked4166 : row4166.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row4167 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12571533/10000000), (15505913/10000000), (13414747/5000000)⟩],
    .empty⟩

theorem checked4167 : row4167.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row4168 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2477449/2000000), (3733759/2500000), (6580217/2500000)⟩],
    .empty⟩

theorem checked4168 : row4168.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row4169 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12180867/10000000), (1795821/1250000), (6446143/2500000)⟩],
    .empty⟩

theorem checked4169 : row4169.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row4170 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11955899/10000000), (13803283/10000000), (12611897/5000000)⟩],
    .empty⟩

theorem checked4170 : row4170.check Seed.band09.val.rho (Seed.band09.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row4171 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11393469/10000000), (13223469/10000000), (24055481/10000000)⟩],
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

end Sharp.Seventeen.Projection
