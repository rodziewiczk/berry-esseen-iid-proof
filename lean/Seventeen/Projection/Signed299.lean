module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1088007/1000000), (20360583/10000000), (26151953/10000000)⟩],
    .empty⟩

theorem checked4186 : row4186.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row4187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5513641/5000000), (9917411/5000000), (13096933/5000000)⟩],
    .empty⟩

theorem checked4187 : row4187.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row4188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(557529/500000), (9642561/5000000), (26179491/10000000)⟩],
    .empty⟩

theorem checked4188 : row4188.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row4189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5624443/5000000), (9364611/5000000), (13055827/5000000)⟩],
    .empty⟩

theorem checked4189 : row4189.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row4190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11321463/10000000), (18168313/10000000), (12996557/5000000)⟩],
    .empty⟩

theorem checked4190 : row4190.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row4191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11336809/10000000), (1757633/1000000), (12901769/5000000)⟩],
    .empty⟩

theorem checked4191 : row4191.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row4192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5661637/5000000), (16979517/10000000), (3195889/1250000)⟩],
    .empty⟩

theorem checked4192 : row4192.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row4193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11286609/10000000), (3276787/2000000), (25290379/10000000)⟩],
    .empty⟩

theorem checked4193 : row4193.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row4194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11224327/10000000), (7898421/5000000), (12486769/5000000)⟩],
    .empty⟩

theorem checked4194 : row4194.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row4195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11134427/10000000), (7609871/5000000), (3077121/1250000)⟩],
    .empty⟩

theorem checked4195 : row4195.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row4196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11022749/10000000), (1464611/1000000), (24226467/10000000)⟩],
    .empty⟩

theorem checked4196 : row4196.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row4197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5427999/5000000), (14048629/10000000), (1188981/500000)⟩],
    .empty⟩

theorem checked4197 : row4197.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row4198 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5355133/5000000), (1688243/1250000), (233471/100000)⟩],
    .empty⟩

theorem checked4198 : row4198.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row4199 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2086083/2000000), (13119973/10000000), (22834171/10000000)⟩],
    .empty⟩

theorem checked4199 : row4199.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed299 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4186, checked4186⟩
  | ⟨1, _⟩ => ⟨row4187, checked4187⟩
  | ⟨2, _⟩ => ⟨row4188, checked4188⟩
  | ⟨3, _⟩ => ⟨row4189, checked4189⟩
  | ⟨4, _⟩ => ⟨row4190, checked4190⟩
  | ⟨5, _⟩ => ⟨row4191, checked4191⟩
  | ⟨6, _⟩ => ⟨row4192, checked4192⟩
  | ⟨7, _⟩ => ⟨row4193, checked4193⟩
  | ⟨8, _⟩ => ⟨row4194, checked4194⟩
  | ⟨9, _⟩ => ⟨row4195, checked4195⟩
  | ⟨10, _⟩ => ⟨row4196, checked4196⟩
  | ⟨11, _⟩ => ⟨row4197, checked4197⟩
  | ⟨12, _⟩ => ⟨row4198, checked4198⟩
  | ⟨13, _⟩ => ⟨row4199, checked4199⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
