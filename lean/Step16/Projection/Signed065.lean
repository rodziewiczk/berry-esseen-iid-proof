module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8505669/10000000), (14171269/10000000), (6172287/2500000)⟩],
    .empty⟩

theorem checked910 : row910.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1700811/2000000), (14153489/10000000), (49301/20000)⟩],
    .empty⟩

theorem checked911 : row911.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1694473/2000000), (7050129/5000000), (6145419/2500000)⟩],
    .empty⟩

theorem checked912 : row912.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2117477/2500000), (14040717/10000000), (2454107/1000000)⟩],
    .empty⟩

theorem checked913 : row913.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(846703/1000000), (1745777/1250000), (24499477/10000000)⟩],
    .empty⟩

theorem checked914 : row914.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8463733/10000000), (1389473/1000000), (12228453/5000000)⟩],
    .empty⟩

theorem checked915 : row915.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8460017/10000000), (13823533/10000000), (4882673/2000000)⟩],
    .empty⟩

theorem checked916 : row916.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2113971/2500000), (13752423/10000000), (24368863/10000000)⟩],
    .empty⟩

theorem checked917 : row917.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(842979/1000000), (13657479/10000000), (24302339/10000000)⟩],
    .empty⟩

theorem checked918 : row918.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8424827/10000000), (543463/400000), (6063991/2500000)⟩],
    .empty⟩

theorem checked919 : row919.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8419451/10000000), (13515767/10000000), (12104327/5000000)⟩],
    .empty⟩

theorem checked920 : row920.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1678741/2000000), (210079/156250), (3012917/1250000)⟩],
    .empty⟩

theorem checked921 : row921.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8354539/10000000), (3343611/2500000), (11979837/5000000)⟩],
    .empty⟩

theorem checked922 : row922.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4146869/5000000), (3320077/2500000), (23794239/10000000)⟩],
    .empty⟩

theorem checked923 : row923.check Seed.band02.val.rho (Seed.band02.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed065 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row910, checked910⟩
  | ⟨1, _⟩ => ⟨row911, checked911⟩
  | ⟨2, _⟩ => ⟨row912, checked912⟩
  | ⟨3, _⟩ => ⟨row913, checked913⟩
  | ⟨4, _⟩ => ⟨row914, checked914⟩
  | ⟨5, _⟩ => ⟨row915, checked915⟩
  | ⟨6, _⟩ => ⟨row916, checked916⟩
  | ⟨7, _⟩ => ⟨row917, checked917⟩
  | ⟨8, _⟩ => ⟨row918, checked918⟩
  | ⟨9, _⟩ => ⟨row919, checked919⟩
  | ⟨10, _⟩ => ⟨row920, checked920⟩
  | ⟨11, _⟩ => ⟨row921, checked921⟩
  | ⟨12, _⟩ => ⟨row922, checked922⟩
  | ⟨13, _⟩ => ⟨row923, checked923⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
