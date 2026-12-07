module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4242 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1347641/2000000), (1910143/1000000), (4800657/2500000)⟩],
    .empty⟩

theorem checked4242 : row4242.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row4243 : ProjectionRecord :=
  ⟨.defect,
    [⟨(431983/625000), (295423/156250), (19559/10000)⟩],
    .empty⟩

theorem checked4243 : row4243.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row4244 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7090487/10000000), (18399849/10000000), (3970047/2000000)⟩],
    .empty⟩

theorem checked4244 : row4244.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row4245 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3627559/5000000), (8941277/5000000), (20079991/10000000)⟩],
    .empty⟩

theorem checked4245 : row4245.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row4246 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3688007/5000000), (4332401/2500000), (20225291/10000000)⟩],
    .empty⟩

theorem checked4246 : row4246.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row4247 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1876953/2500000), (8399103/5000000), (20340487/10000000)⟩],
    .empty⟩

theorem checked4247 : row4247.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row4248 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1518033/2000000), (1014467/625000), (10187179/5000000)⟩],
    .empty⟩

theorem checked4248 : row4248.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row4249 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3825823/5000000), (979217/625000), (10178249/5000000)⟩],
    .empty⟩

theorem checked4249 : row4249.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row4250 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1939227/2500000), (15248761/10000000), (10245897/5000000)⟩],
    .empty⟩

theorem checked4250 : row4250.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row4251 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7899887/10000000), (14948559/10000000), (20778383/10000000)⟩],
    .empty⟩

theorem checked4251 : row4251.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row4252 : ProjectionRecord :=
  ⟨.defect,
    [⟨(499693/625000), (146083/100000), (104959/50000)⟩],
    .empty⟩

theorem checked4252 : row4252.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row4253 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4047807/5000000), (1427287/1000000), (21177639/10000000)⟩],
    .empty⟩

theorem checked4253 : row4253.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row4254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1629357/2000000), (6945701/5000000), (10645007/5000000)⟩],
    .empty⟩

theorem checked4254 : row4254.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row4255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(24943/31250), (13489947/10000000), (20917473/10000000)⟩],
    .empty⟩

theorem checked4255 : row4255.check Seed.band09.val.rho (Seed.band09.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed303 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4242, checked4242⟩
  | ⟨1, _⟩ => ⟨row4243, checked4243⟩
  | ⟨2, _⟩ => ⟨row4244, checked4244⟩
  | ⟨3, _⟩ => ⟨row4245, checked4245⟩
  | ⟨4, _⟩ => ⟨row4246, checked4246⟩
  | ⟨5, _⟩ => ⟨row4247, checked4247⟩
  | ⟨6, _⟩ => ⟨row4248, checked4248⟩
  | ⟨7, _⟩ => ⟨row4249, checked4249⟩
  | ⟨8, _⟩ => ⟨row4250, checked4250⟩
  | ⟨9, _⟩ => ⟨row4251, checked4251⟩
  | ⟨10, _⟩ => ⟨row4252, checked4252⟩
  | ⟨11, _⟩ => ⟨row4253, checked4253⟩
  | ⟨12, _⟩ => ⟨row4254, checked4254⟩
  | ⟨13, _⟩ => ⟨row4255, checked4255⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
