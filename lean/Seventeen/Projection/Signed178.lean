module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1382183/2500000), (17195489/10000000), (13597681/10000000)⟩],
    .empty⟩

theorem checked2492 : row2492.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5536927/10000000), (854439/500000), (13856263/10000000)⟩],
    .empty⟩

theorem checked2493 : row2493.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2746567/5000000), (16786299/10000000), (7054457/5000000)⟩],
    .empty⟩

theorem checked2494 : row2494.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(543363/1000000), (16467579/10000000), (14321043/10000000)⟩],
    .empty⟩

theorem checked2495 : row2495.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1355927/2500000), (3252773/2000000), (14619227/10000000)⟩],
    .empty⟩

theorem checked2496 : row2496.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1350231/2500000), (3225413/2000000), (233831/156250)⟩],
    .empty⟩

theorem checked2497 : row2497.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5413583/10000000), (8009401/5000000), (15334997/10000000)⟩],
    .empty⟩

theorem checked2498 : row2498.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2691869/5000000), (15855627/10000000), (122203/78125)⟩],
    .empty⟩

theorem checked2499 : row2499.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5401707/10000000), (15679687/10000000), (7964363/5000000)⟩],
    .empty⟩

theorem checked2500 : row2500.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(43107/78125), (15516461/10000000), (16219303/10000000)⟩,
     ⟨(3547587/10000000), (4105649/5000000), (2381727/2500000)⟩],
    .empty⟩

theorem checked2501 : row2501.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2802763/5000000), (7658081/5000000), (823187/500000)⟩,
     ⟨(447183/1250000), (8054803/10000000), (1907821/2000000)⟩],
    .empty⟩

theorem checked2502 : row2502.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2843969/5000000), (3776059/2500000), (8343241/5000000)⟩,
     ⟨(1801871/5000000), (986851/1250000), (4768577/5000000)⟩],
    .empty⟩

theorem checked2503 : row2503.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2882219/5000000), (14881121/10000000), (675487/400000)⟩,
     ⟨(36263/100000), (7731689/10000000), (9520691/10000000)⟩],
    .empty⟩

theorem checked2504 : row2504.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2505 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5803831/10000000), (3661821/2500000), (1696773/1000000)⟩,
     ⟨(3621977/10000000), (945183/1250000), (4693517/5000000)⟩],
    .empty⟩

theorem checked2505 : row2505.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed178 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2492, checked2492⟩
  | ⟨1, _⟩ => ⟨row2493, checked2493⟩
  | ⟨2, _⟩ => ⟨row2494, checked2494⟩
  | ⟨3, _⟩ => ⟨row2495, checked2495⟩
  | ⟨4, _⟩ => ⟨row2496, checked2496⟩
  | ⟨5, _⟩ => ⟨row2497, checked2497⟩
  | ⟨6, _⟩ => ⟨row2498, checked2498⟩
  | ⟨7, _⟩ => ⟨row2499, checked2499⟩
  | ⟨8, _⟩ => ⟨row2500, checked2500⟩
  | ⟨9, _⟩ => ⟨row2501, checked2501⟩
  | ⟨10, _⟩ => ⟨row2502, checked2502⟩
  | ⟨11, _⟩ => ⟨row2503, checked2503⟩
  | ⟨12, _⟩ => ⟨row2504, checked2504⟩
  | ⟨13, _⟩ => ⟨row2505, checked2505⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
