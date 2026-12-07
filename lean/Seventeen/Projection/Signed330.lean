module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(413561/312500), (10716433/5000000), (7376287/2500000)⟩],
    .empty⟩

theorem checked4620 : row4620.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row4621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(209087/156250), (651231/312500), (14716457/5000000)⟩],
    .empty⟩

theorem checked4621 : row4621.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row4622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13460549/10000000), (4041681/2000000), (5855293/2000000)⟩],
    .empty⟩

theorem checked4622 : row4622.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row4623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13545329/10000000), (2450461/1250000), (29092393/10000000)⟩],
    .empty⟩

theorem checked4623 : row4623.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row4624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3391243/2500000), (18967981/10000000), (1153379/400000)⟩],
    .empty⟩

theorem checked4624 : row4624.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row4625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(677643/500000), (4582543/2500000), (28529141/10000000)⟩],
    .empty⟩

theorem checked4625 : row4625.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row4626 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13505503/10000000), (4422089/2500000), (28176673/10000000)⟩],
    .empty⟩

theorem checked4626 : row4626.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row4627 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13431087/10000000), (17049967/10000000), (5556979/2000000)⟩],
    .empty⟩

theorem checked4627 : row4627.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row4628 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13291347/10000000), (819867/500000), (27330433/10000000)⟩],
    .empty⟩

theorem checked4628 : row4628.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row4629 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2624733/2000000), (984791/625000), (13420003/5000000)⟩],
    .empty⟩

theorem checked4629 : row4629.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row4630 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12962877/10000000), (15146303/10000000), (26337991/10000000)⟩],
    .empty⟩

theorem checked4630 : row4630.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row4631 : ProjectionRecord :=
  ⟨.defect,
    [⟨(317799/250000), (14489977/10000000), (25761689/10000000)⟩],
    .empty⟩

theorem checked4631 : row4631.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row4632 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6234021/5000000), (2772867/2000000), (5035223/2000000)⟩],
    .empty⟩

theorem checked4632 : row4632.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row4633 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5979177/5000000), (13290953/10000000), (24081511/10000000)⟩],
    .empty⟩

theorem checked4633 : row4633.check Seed.band10.val.rho (Seed.band10.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed330 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4620, checked4620⟩
  | ⟨1, _⟩ => ⟨row4621, checked4621⟩
  | ⟨2, _⟩ => ⟨row4622, checked4622⟩
  | ⟨3, _⟩ => ⟨row4623, checked4623⟩
  | ⟨4, _⟩ => ⟨row4624, checked4624⟩
  | ⟨5, _⟩ => ⟨row4625, checked4625⟩
  | ⟨6, _⟩ => ⟨row4626, checked4626⟩
  | ⟨7, _⟩ => ⟨row4627, checked4627⟩
  | ⟨8, _⟩ => ⟨row4628, checked4628⟩
  | ⟨9, _⟩ => ⟨row4629, checked4629⟩
  | ⟨10, _⟩ => ⟨row4630, checked4630⟩
  | ⟨11, _⟩ => ⟨row4631, checked4631⟩
  | ⟨12, _⟩ => ⟨row4632, checked4632⟩
  | ⟨13, _⟩ => ⟨row4633, checked4633⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
