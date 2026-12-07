module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5882819/5000000), (10265063/5000000), (6576257/2500000)⟩],
    .empty⟩

theorem checked4186 : row4186.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row4187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11922529/10000000), (4000657/2000000), (26344259/10000000)⟩],
    .empty⟩

theorem checked4187 : row4187.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row4188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6027001/5000000), (4863151/2500000), (5265483/2000000)⟩],
    .empty⟩

theorem checked4188 : row4188.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row4189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12158897/10000000), (18895767/10000000), (6564327/2500000)⟩],
    .empty⟩

theorem checked4189 : row4189.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row4190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12236417/10000000), (18333951/10000000), (5227337/2000000)⟩],
    .empty⟩

theorem checked4190 : row4190.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row4191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6125331/5000000), (8869711/5000000), (25943721/10000000)⟩],
    .empty⟩

theorem checked4191 : row4191.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row4192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6116741/5000000), (17139557/10000000), (6425913/2500000)⟩],
    .empty⟩

theorem checked4192 : row4192.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row4193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12192383/10000000), (4135373/2500000), (5084787/2000000)⟩],
    .empty⟩

theorem checked4193 : row4193.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row4194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12124013/10000000), (15946611/10000000), (25104291/10000000)⟩],
    .empty⟩

theorem checked4194 : row4194.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row4195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12025581/10000000), (3073319/2000000), (4948931/2000000)⟩],
    .empty⟩

theorem checked4195 : row4195.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row4196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(372019/312500), (1479053/1000000), (6087919/2500000)⟩],
    .empty⟩

theorem checked4196 : row4196.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row4197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5861089/5000000), (14188621/10000000), (11950377/5000000)⟩],
    .empty⟩

theorem checked4197 : row4197.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row4198 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2312489/2000000), (13641501/10000000), (23464407/10000000)⟩],
    .empty⟩

theorem checked4198 : row4198.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row4199 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2251997/2000000), (13252233/10000000), (22949659/10000000)⟩],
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

end Sharp.Step16.Projection
