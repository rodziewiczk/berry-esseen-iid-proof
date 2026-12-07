module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4228 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7478841/10000000), (9659077/5000000), (324581/156250)⟩],
    .empty⟩

theorem checked4228 : row4228.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row4229 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7673063/10000000), (2398229/1250000), (21077457/10000000)⟩],
    .empty⟩

theorem checked4229 : row4229.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row4230 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7826037/10000000), (18637939/10000000), (2129339/1000000)⟩],
    .empty⟩

theorem checked4230 : row4230.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row4231 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3994607/5000000), (3621531/2000000), (671039/312500)⟩],
    .empty⟩

theorem checked4231 : row4231.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row4232 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1621293/2000000), (17543307/10000000), (2696257/1250000)⟩],
    .empty⟩

theorem checked4232 : row4232.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row4233 : ProjectionRecord :=
  ⟨.defect,
    [⟨(329309/400000), (17001369/10000000), (338071/156250)⟩],
    .empty⟩

theorem checked4233 : row4233.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row4234 : ProjectionRecord :=
  ⟨.defect,
    [⟨(332317/400000), (8212869/5000000), (4324723/2000000)⟩],
    .empty⟩

theorem checked4234 : row4234.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row4235 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4165613/5000000), (3163531/2000000), (5383701/2500000)⟩],
    .empty⟩

theorem checked4235 : row4235.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row4236 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8361191/10000000), (762171/500000), (2142279/1000000)⟩],
    .empty⟩

theorem checked4236 : row4236.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row4237 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1057633/1250000), (14841471/10000000), (5370677/2500000)⟩],
    .empty⟩

theorem checked4237 : row4237.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row4238 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2136967/2500000), (1450273/1000000), (21669959/10000000)⟩],
    .empty⟩

theorem checked4238 : row4238.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row4239 : ProjectionRecord :=
  ⟨.defect,
    [⟨(344503/400000), (14143791/10000000), (4361557/2000000)⟩],
    .empty⟩

theorem checked4239 : row4239.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row4240 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4326311/5000000), (13764381/10000000), (21894329/10000000)⟩],
    .empty⟩

theorem checked4240 : row4240.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row4241 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4248373/5000000), (417811/312500), (21548843/10000000)⟩],
    .empty⟩

theorem checked4241 : row4241.check Seed.band09.val.rho (Seed.band09.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed302 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4228, checked4228⟩
  | ⟨1, _⟩ => ⟨row4229, checked4229⟩
  | ⟨2, _⟩ => ⟨row4230, checked4230⟩
  | ⟨3, _⟩ => ⟨row4231, checked4231⟩
  | ⟨4, _⟩ => ⟨row4232, checked4232⟩
  | ⟨5, _⟩ => ⟨row4233, checked4233⟩
  | ⟨6, _⟩ => ⟨row4234, checked4234⟩
  | ⟨7, _⟩ => ⟨row4235, checked4235⟩
  | ⟨8, _⟩ => ⟨row4236, checked4236⟩
  | ⟨9, _⟩ => ⟨row4237, checked4237⟩
  | ⟨10, _⟩ => ⟨row4238, checked4238⟩
  | ⟨11, _⟩ => ⟨row4239, checked4239⟩
  | ⟨12, _⟩ => ⟨row4240, checked4240⟩
  | ⟨13, _⟩ => ⟨row4241, checked4241⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
