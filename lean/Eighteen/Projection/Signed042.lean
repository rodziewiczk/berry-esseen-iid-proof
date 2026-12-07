module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1705013/5000000), (13333743/10000000), (14532273/10000000)⟩],
    .empty⟩

theorem checked588 : row588.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3417839/10000000), (13257333/10000000), (14558317/10000000)⟩],
    .empty⟩

theorem checked589 : row589.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(856243/2500000), (6552173/5000000), (14580269/10000000)⟩],
    .empty⟩

theorem checked590 : row590.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row591 : ProjectionRecord :=
  ⟨.defect,
    [⟨(106561/312500), (12916387/10000000), (7282487/5000000)⟩],
    .empty⟩

theorem checked591 : row591.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(426957/1250000), (6381559/5000000), (3644737/2500000)⟩],
    .empty⟩

theorem checked592 : row592.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1710307/5000000), (6304887/5000000), (7294457/5000000)⟩],
    .empty⟩

theorem checked593 : row593.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3424807/10000000), (12456383/10000000), (1824363/1250000)⟩],
    .empty⟩

theorem checked594 : row594.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3428219/10000000), (3075743/2500000), (14596951/10000000)⟩],
    .empty⟩

theorem checked595 : row595.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3430833/10000000), (12149571/10000000), (1459509/1000000)⟩],
    .empty⟩

theorem checked596 : row596.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(858159/2500000), (11996209/10000000), (14589357/10000000)⟩],
    .empty⟩

theorem checked597 : row597.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(686723/2000000), (11842913/10000000), (3644947/2500000)⟩],
    .empty⟩

theorem checked598 : row598.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3417327/10000000), (11669003/10000000), (7270779/5000000)⟩],
    .empty⟩

theorem checked599 : row599.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3416627/10000000), (11522623/10000000), (14524493/10000000)⟩],
    .empty⟩

theorem checked600 : row600.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3393627/10000000), (11376327/10000000), (14403201/10000000)⟩],
    .empty⟩

theorem checked601 : row601.check Seed.band01.val.rho (Seed.band01.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed042 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row588, checked588⟩
  | ⟨1, _⟩ => ⟨row589, checked589⟩
  | ⟨2, _⟩ => ⟨row590, checked590⟩
  | ⟨3, _⟩ => ⟨row591, checked591⟩
  | ⟨4, _⟩ => ⟨row592, checked592⟩
  | ⟨5, _⟩ => ⟨row593, checked593⟩
  | ⟨6, _⟩ => ⟨row594, checked594⟩
  | ⟨7, _⟩ => ⟨row595, checked595⟩
  | ⟨8, _⟩ => ⟨row596, checked596⟩
  | ⟨9, _⟩ => ⟨row597, checked597⟩
  | ⟨10, _⟩ => ⟨row598, checked598⟩
  | ⟨11, _⟩ => ⟨row599, checked599⟩
  | ⟨12, _⟩ => ⟨row600, checked600⟩
  | ⟨13, _⟩ => ⟨row601, checked601⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
