module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4116 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18674749/10000000), (20759819/10000000), (4413701/1250000)⟩],
    .empty⟩

theorem checked4116 : row4116.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row4117 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18638511/10000000), (20255629/10000000), (8731769/2500000)⟩],
    .empty⟩

theorem checked4117 : row4117.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row4118 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18573021/10000000), (19747103/10000000), (4314367/1250000)⟩],
    .empty⟩

theorem checked4118 : row4118.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row4119 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9244681/5000000), (1202663/625000), (34080959/10000000)⟩],
    .empty⟩

theorem checked4119 : row4119.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row4120 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9188971/5000000), (3747039/2000000), (2101283/625000)⟩],
    .empty⟩

theorem checked4120 : row4120.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row4121 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18209339/10000000), (568861/312500), (33117483/10000000)⟩],
    .empty⟩

theorem checked4121 : row4121.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row4122 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2256867/1250000), (110623/62500), (32614329/10000000)⟩,
     ⟨(6018059/5000000), (12470479/10000000), (161339/78125)⟩],
    .empty⟩

theorem checked4122 : row4122.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row4123 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8920699/5000000), (17171383/10000000), (6413821/2000000)⟩,
     ⟨(11928323/10000000), (12110531/10000000), (4052649/2000000)⟩],
    .empty⟩

theorem checked4123 : row4123.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row4124 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4403287/2500000), (16666223/10000000), (15754129/5000000)⟩,
     ⟨(118099/100000), (470137/400000), (19859797/10000000)⟩],
    .empty⟩

theorem checked4124 : row4124.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row4125 : ProjectionRecord :=
  ⟨.defect,
    [⟨(694531/400000), (16161799/10000000), (3866037/1250000)⟩,
     ⟨(11677091/10000000), (11396791/10000000), (4859273/2500000)⟩],
    .empty⟩

theorem checked4125 : row4125.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row4126 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17096849/10000000), (15661443/10000000), (7583147/2500000)⟩,
     ⟨(11532997/10000000), (11042863/10000000), (3799739/2000000)⟩],
    .empty⟩

theorem checked4126 : row4126.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row4127 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1050931/625000), (7582813/5000000), (14861049/5000000)⟩,
     ⟨(11378511/10000000), (5346127/5000000), (18545547/10000000)⟩],
    .empty⟩

theorem checked4127 : row4127.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row4128 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16442249/10000000), (7337411/5000000), (28976381/10000000)⟩,
     ⟨(11164501/10000000), (645983/625000), (8982171/5000000)⟩],
    .empty⟩

theorem checked4128 : row4128.check Seed.band09.val.rho (Seed.band09.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row4129 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(15678643/10000000), (2832057/2000000), (27641193/10000000)⟩],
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

end Sharp.Step15.Projection
