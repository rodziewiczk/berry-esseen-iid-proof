module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5060961/5000000), (10108319/5000000), (3252773/1250000)⟩],
    .empty⟩

theorem checked4186 : row4186.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row4187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1282573/1250000), (19691781/10000000), (1303319/500000)⟩],
    .empty⟩

theorem checked4187 : row4187.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row4188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5188333/5000000), (3828581/2000000), (6513527/2500000)⟩],
    .empty⟩

theorem checked4188 : row4188.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row4189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2617291/2500000), (18587793/10000000), (5197641/2000000)⟩],
    .empty⟩

theorem checked4189 : row4189.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row4190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10537391/10000000), (18027647/10000000), (25871441/10000000)⟩],
    .empty⟩

theorem checked4190 : row4190.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row4191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10553453/10000000), (17437873/10000000), (12842393/5000000)⟩],
    .empty⟩

theorem checked4191 : row4191.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row4192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10542773/10000000), (16843687/10000000), (5090297/2000000)⟩],
    .empty⟩

theorem checked4192 : row4192.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row4193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5254889/5000000), (16250263/10000000), (25177327/10000000)⟩],
    .empty⟩

theorem checked4193 : row4193.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row4194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1045263/1000000), (3917471/2500000), (24862911/10000000)⟩],
    .empty⟩

theorem checked4194 : row4194.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row4195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2592479/2500000), (7547649/5000000), (24508971/10000000)⟩],
    .empty⟩

theorem checked4195 : row4195.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row4196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1026621/1000000), (2904757/2000000), (3015077/1250000)⟩],
    .empty⟩

theorem checked4196 : row4196.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row4197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10112707/10000000), (13930149/10000000), (2959661/1250000)⟩],
    .empty⟩

theorem checked4197 : row4197.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row4198 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9978769/10000000), (2678261/2000000), (11624033/5000000)⟩],
    .empty⟩

theorem checked4198 : row4198.check Seed.band09.val.rho (Seed.band09.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row4199 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9718341/10000000), (2601641/2000000), (22736723/10000000)⟩],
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

end Sharp.Eighteen.Projection
