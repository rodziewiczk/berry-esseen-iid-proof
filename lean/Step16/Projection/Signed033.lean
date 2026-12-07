module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(416773/625000), (6705971/5000000), (21166901/10000000)⟩],
    .empty⟩

theorem checked462 : row462.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(416817/625000), (6700471/5000000), (10575497/5000000)⟩],
    .empty⟩

theorem checked463 : row463.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1667397/2500000), (6694709/5000000), (845381/400000)⟩],
    .empty⟩

theorem checked464 : row464.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(166079/250000), (13343309/10000000), (5271981/2500000)⟩],
    .empty⟩

theorem checked465 : row465.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3321651/5000000), (13289347/10000000), (2107037/1000000)⟩],
    .empty⟩

theorem checked466 : row466.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1328651/2000000), (2646831/2000000), (21052261/10000000)⟩],
    .empty⟩

theorem checked467 : row467.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6643021/10000000), (1647377/1250000), (21033601/10000000)⟩],
    .empty⟩

theorem checked468 : row468.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6642599/10000000), (13123931/10000000), (21014393/10000000)⟩],
    .empty⟩

theorem checked469 : row469.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6641989/10000000), (2614203/2000000), (262433/125000)⟩],
    .empty⟩

theorem checked470 : row470.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6641191/10000000), (13018391/10000000), (4194869/2000000)⟩],
    .empty⟩

theorem checked471 : row471.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3317313/5000000), (12965809/10000000), (2616861/1250000)⟩],
    .empty⟩

theorem checked472 : row472.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6614431/10000000), (1614159/1250000), (20849971/10000000)⟩],
    .empty⟩

theorem checked473 : row473.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(205421/312500), (513429/400000), (2592731/1250000)⟩],
    .empty⟩

theorem checked474 : row474.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(819121/1250000), (12783291/10000000), (10327947/5000000)⟩],
    .empty⟩

theorem checked475 : row475.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed033 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row462, checked462⟩
  | ⟨1, _⟩ => ⟨row463, checked463⟩
  | ⟨2, _⟩ => ⟨row464, checked464⟩
  | ⟨3, _⟩ => ⟨row465, checked465⟩
  | ⟨4, _⟩ => ⟨row466, checked466⟩
  | ⟨5, _⟩ => ⟨row467, checked467⟩
  | ⟨6, _⟩ => ⟨row468, checked468⟩
  | ⟨7, _⟩ => ⟨row469, checked469⟩
  | ⟨8, _⟩ => ⟨row470, checked470⟩
  | ⟨9, _⟩ => ⟨row471, checked471⟩
  | ⟨10, _⟩ => ⟨row472, checked472⟩
  | ⟨11, _⟩ => ⟨row473, checked473⟩
  | ⟨12, _⟩ => ⟨row474, checked474⟩
  | ⟨13, _⟩ => ⟨row475, checked475⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
