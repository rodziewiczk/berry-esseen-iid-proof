module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15967293/10000000), (10137439/5000000), (6980571/2000000)⟩],
    .empty⟩

theorem checked4116 : row4116.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row4117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7971799/5000000), (4947491/2500000), (17268389/5000000)⟩],
    .empty⟩

theorem checked4117 : row4117.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row4118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15895601/10000000), (9650499/5000000), (3414123/1000000)⟩],
    .empty⟩

theorem checked4118 : row4118.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row4119 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3165993/2000000), (18813911/10000000), (6744399/2000000)⟩],
    .empty⟩

theorem checked4119 : row4119.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row4120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(981917/625000), (18298377/10000000), (33255881/10000000)⟩],
    .empty⟩

theorem checked4120 : row4120.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row4121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15605349/10000000), (8905889/5000000), (3278951/1000000)⟩],
    .empty⟩

theorem checked4121 : row4121.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row4122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15448607/10000000), (8649469/5000000), (1613989/500000)⟩],
    .empty⟩

theorem checked4122 : row4122.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row4123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(153039/100000), (105167/62500), (31769887/10000000)⟩],
    .empty⟩

theorem checked4123 : row4123.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row4124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7557421/5000000), (16337731/10000000), (31222881/10000000)⟩],
    .empty⟩

theorem checked4124 : row4124.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row4125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1863467/1250000), (15849731/10000000), (30656863/10000000)⟩],
    .empty⟩

theorem checked4125 : row4125.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row4126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7342869/5000000), (3841271/2500000), (30074397/10000000)⟩],
    .empty⟩

theorem checked4126 : row4126.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row4127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14449759/10000000), (14884297/10000000), (14738243/5000000)⟩],
    .empty⟩

theorem checked4127 : row4127.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row4128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2825017/2000000), (14407879/10000000), (14363211/5000000)⟩],
    .empty⟩

theorem checked4128 : row4128.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row4129 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13480531/10000000), (13915319/10000000), (27415043/10000000)⟩],
    .empty⟩

theorem checked4129 : row4129.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed294 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4116, checked4116⟩
  | ⟨1, _⟩ => ⟨row4117, checked4117⟩
  | ⟨2, _⟩ => ⟨row4118, checked4118⟩
  | ⟨3, _⟩ => ⟨row4119, checked4119⟩
  | ⟨4, _⟩ => ⟨row4120, checked4120⟩
  | ⟨5, _⟩ => ⟨row4121, checked4121⟩
  | ⟨6, _⟩ => ⟨row4122, checked4122⟩
  | ⟨7, _⟩ => ⟨row4123, checked4123⟩
  | ⟨8, _⟩ => ⟨row4124, checked4124⟩
  | ⟨9, _⟩ => ⟨row4125, checked4125⟩
  | ⟨10, _⟩ => ⟨row4126, checked4126⟩
  | ⟨11, _⟩ => ⟨row4127, checked4127⟩
  | ⟨12, _⟩ => ⟨row4128, checked4128⟩
  | ⟨13, _⟩ => ⟨row4129, checked4129⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
