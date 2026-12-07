module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6410599/5000000), (20740411/10000000), (5300743/2000000)⟩],
    .empty⟩

theorem checked4186 : row4186.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row4187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12997821/10000000), (10101763/5000000), (13278159/5000000)⟩],
    .empty⟩

theorem checked4187 : row4187.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row4188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(205439/156250), (9825963/5000000), (26553603/10000000)⟩],
    .empty⟩

theorem checked4188 : row4188.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row4189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13270683/10000000), (19094253/10000000), (13249153/5000000)⟩],
    .empty⟩

theorem checked4189 : row4189.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row4190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(106917/80000), (18531673/10000000), (5278619/2000000)⟩],
    .empty⟩

theorem checked4190 : row4190.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row4191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13388497/10000000), (4483637/2500000), (655361/250000)⟩],
    .empty⟩

theorem checked4191 : row4191.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row4192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13423649/10000000), (694627/400000), (26017411/10000000)⟩],
    .empty⟩

theorem checked4192 : row4192.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row4193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6691953/5000000), (16761219/10000000), (25749507/10000000)⟩],
    .empty⟩

theorem checked4193 : row4193.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row4194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6660043/5000000), (1010023/625000), (3180651/1250000)⟩,
     ⟨(1016703/1250000), (1004671/1000000), (3815417/2500000)⟩],
    .empty⟩

theorem checked4194 : row4194.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row4195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13227819/10000000), (15576391/10000000), (6275891/2500000)⟩,
     ⟨(8053787/10000000), (1208699/1250000), (15004627/10000000)⟩],
    .empty⟩

theorem checked4195 : row4195.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row4196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6532097/5000000), (7483037/5000000), (12349847/5000000)⟩,
     ⟨(3976979/5000000), (1857519/2000000), (14703993/10000000)⟩],
    .empty⟩

theorem checked4196 : row4196.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row4197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6456817/5000000), (7193807/5000000), (24287221/10000000)⟩,
     ⟨(7839071/10000000), (8907191/10000000), (1797441/1250000)⟩],
    .empty⟩

theorem checked4197 : row4197.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row4198 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1594007/1250000), (345951/250000), (5966929/2500000)⟩,
     ⟨(1938931/2500000), (4285181/5000000), (7032959/5000000)⟩],
    .empty⟩

theorem checked4198 : row4198.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row4199 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1555051/1250000), (13444811/10000000), (23388599/10000000)⟩],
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

end Sharp.Step15.Projection
