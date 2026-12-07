module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4214 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5383333/5000000), (20469079/10000000), (11595601/5000000)⟩],
    .empty⟩

theorem checked4214 : row4214.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row4215 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2192991/2000000), (1249271/625000), (11691147/5000000)⟩],
    .empty⟩

theorem checked4215 : row4215.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row4216 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5591257/5000000), (19459021/10000000), (2942713/1250000)⟩],
    .empty⟩

theorem checked4216 : row4216.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row4217 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11335337/10000000), (18890629/10000000), (23613419/10000000)⟩],
    .empty⟩

theorem checked4217 : row4217.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row4218 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11462381/10000000), (18316137/10000000), (23629503/10000000)⟩],
    .empty⟩

theorem checked4218 : row4218.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row4219 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11562243/10000000), (17736749/10000000), (4718497/2000000)⟩],
    .empty⟩

theorem checked4219 : row4219.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row4220 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5816969/5000000), (17153653/10000000), (293811/125000)⟩],
    .empty⟩

theorem checked4220 : row4220.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row4221 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11636041/10000000), (16536733/10000000), (729447/312500)⟩],
    .empty⟩

theorem checked4221 : row4221.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row4222 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11649929/10000000), (79749/50000), (23161177/10000000)⟩],
    .empty⟩

theorem checked4222 : row4222.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row4223 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5794831/5000000), (7669917/5000000), (22907617/10000000)⟩,
     ⟨(3333991/5000000), (358919/400000), (13321319/10000000)⟩],
    .empty⟩

theorem checked4223 : row4223.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row4224 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11610427/10000000), (14879459/10000000), (11404707/5000000)⟩,
     ⟨(1333811/2000000), (8673551/10000000), (2635037/2000000)⟩],
    .empty⟩

theorem checked4224 : row4224.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row4225 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2332229/2000000), (1452153/1000000), (1145059/500000)⟩,
     ⟨(6671983/10000000), (419663/500000), (6521483/5000000)⟩],
    .empty⟩

theorem checked4225 : row4225.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row4226 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11640517/10000000), (1411319/1000000), (22916999/10000000)⟩,
     ⟨(3328023/5000000), (1621247/2000000), (402111/312500)⟩],
    .empty⟩

theorem checked4226 : row4226.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row4227 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(286623/250000), (13718799/10000000), (22618107/10000000)⟩],
    .empty⟩

theorem checked4227 : row4227.check Seed.band09.val.rho (Seed.band09.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed301 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4214, checked4214⟩
  | ⟨1, _⟩ => ⟨row4215, checked4215⟩
  | ⟨2, _⟩ => ⟨row4216, checked4216⟩
  | ⟨3, _⟩ => ⟨row4217, checked4217⟩
  | ⟨4, _⟩ => ⟨row4218, checked4218⟩
  | ⟨5, _⟩ => ⟨row4219, checked4219⟩
  | ⟨6, _⟩ => ⟨row4220, checked4220⟩
  | ⟨7, _⟩ => ⟨row4221, checked4221⟩
  | ⟨8, _⟩ => ⟨row4222, checked4222⟩
  | ⟨9, _⟩ => ⟨row4223, checked4223⟩
  | ⟨10, _⟩ => ⟨row4224, checked4224⟩
  | ⟨11, _⟩ => ⟨row4225, checked4225⟩
  | ⟨12, _⟩ => ⟨row4226, checked4226⟩
  | ⟨13, _⟩ => ⟨row4227, checked4227⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
