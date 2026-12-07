module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14069791/10000000), (19327931/10000000), (14973019/5000000)⟩],
    .empty⟩

theorem checked3234 : row3234.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row3235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14066787/10000000), (9443581/5000000), (29732833/10000000)⟩],
    .empty⟩

theorem checked3235 : row3235.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row3236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7025499/5000000), (9218307/5000000), (29496841/10000000)⟩],
    .empty⟩

theorem checked3236 : row3236.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row3237 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14055679/10000000), (900813/500000), (7315423/2500000)⟩],
    .empty⟩

theorem checked3237 : row3237.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row3238 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7003723/5000000), (3513199/2000000), (28978293/10000000)⟩],
    .empty⟩

theorem checked3238 : row3238.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row3239 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2788061/2000000), (8557029/5000000), (28670859/10000000)⟩],
    .empty⟩

theorem checked3239 : row3239.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row3240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6930423/5000000), (833299/500000), (14172317/5000000)⟩],
    .empty⟩

theorem checked3240 : row3240.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row3241 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3432003/2500000), (16188449/10000000), (27972951/10000000)⟩],
    .empty⟩

theorem checked3241 : row3241.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row3242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6809523/5000000), (3150333/2000000), (6902011/2500000)⟩],
    .empty⟩

theorem checked3242 : row3242.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row3243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6742707/5000000), (1531731/1000000), (5443617/2000000)⟩,
     ⟨(8962097/10000000), (1031387/1000000), (16646921/10000000)⟩],
    .empty⟩

theorem checked3243 : row3243.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row3244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6648311/5000000), (14852849/10000000), (5356683/2000000)⟩,
     ⟨(2218713/2500000), (10019503/10000000), (16354791/10000000)⟩],
    .empty⟩

theorem checked3244 : row3244.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row3245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(525969/400000), (1443369/1000000), (13184269/5000000)⟩,
     ⟨(8787009/10000000), (1946573/2000000), (1606549/1000000)⟩],
    .empty⟩

theorem checked3245 : row3245.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row3246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12937243/10000000), (559079/400000), (25903543/10000000)⟩,
     ⟨(2171981/2500000), (472097/500000), (3938287/2500000)⟩],
    .empty⟩

theorem checked3246 : row3246.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row3247 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(12431373/10000000), (13525457/10000000), (24893159/10000000)⟩],
    .empty⟩

theorem checked3247 : row3247.check Seed.band07.val.rho (Seed.band07.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed231 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3234, checked3234⟩
  | ⟨1, _⟩ => ⟨row3235, checked3235⟩
  | ⟨2, _⟩ => ⟨row3236, checked3236⟩
  | ⟨3, _⟩ => ⟨row3237, checked3237⟩
  | ⟨4, _⟩ => ⟨row3238, checked3238⟩
  | ⟨5, _⟩ => ⟨row3239, checked3239⟩
  | ⟨6, _⟩ => ⟨row3240, checked3240⟩
  | ⟨7, _⟩ => ⟨row3241, checked3241⟩
  | ⟨8, _⟩ => ⟨row3242, checked3242⟩
  | ⟨9, _⟩ => ⟨row3243, checked3243⟩
  | ⟨10, _⟩ => ⟨row3244, checked3244⟩
  | ⟨11, _⟩ => ⟨row3245, checked3245⟩
  | ⟨12, _⟩ => ⟨row3246, checked3246⟩
  | ⟨13, _⟩ => ⟨row3247, checked3247⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
