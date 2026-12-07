module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(131206/78125), (17975029/10000000), (4879421/1250000)⟩],
    .empty⟩

theorem checked3612 : row3612.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row3613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16710319/10000000), (1777/1000), (38684349/10000000)⟩],
    .empty⟩

theorem checked3613 : row3613.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row3614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3329413/2000000), (17535449/10000000), (38346521/10000000)⟩],
    .empty⟩

theorem checked3614 : row3614.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row3615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16553203/10000000), (17287007/10000000), (37984853/10000000)⟩],
    .empty⟩

theorem checked3615 : row3615.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row3616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2056757/1250000), (2129967/1250000), (7523553/2000000)⟩],
    .empty⟩

theorem checked3616 : row3616.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row3617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8162079/5000000), (16770433/10000000), (37227071/10000000)⟩],
    .empty⟩

theorem checked3617 : row3617.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row3618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8106983/5000000), (3304743/2000000), (18424551/5000000)⟩],
    .empty⟩

theorem checked3618 : row3618.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row3619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16100051/10000000), (8139367/5000000), (2279193/625000)⟩],
    .empty⟩

theorem checked3619 : row3619.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row3620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(998841/625000), (801729/500000), (1127513/312500)⟩],
    .empty⟩

theorem checked3620 : row3620.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row3621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(247771/156250), (15790459/10000000), (35688551/10000000)⟩],
    .empty⟩

theorem checked3621 : row3621.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row3622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15729879/10000000), (485881/312500), (35293103/10000000)⟩],
    .empty⟩

theorem checked3622 : row3622.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row3623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15573083/10000000), (15285223/10000000), (34875541/10000000)⟩],
    .empty⟩

theorem checked3623 : row3623.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row3624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7647037/5000000), (15046467/10000000), (34191149/10000000)⟩],
    .empty⟩

theorem checked3624 : row3624.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row3625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7462631/5000000), (1479621/1000000), (16673043/5000000)⟩],
    .empty⟩

theorem checked3625 : row3625.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed258 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3612, checked3612⟩
  | ⟨1, _⟩ => ⟨row3613, checked3613⟩
  | ⟨2, _⟩ => ⟨row3614, checked3614⟩
  | ⟨3, _⟩ => ⟨row3615, checked3615⟩
  | ⟨4, _⟩ => ⟨row3616, checked3616⟩
  | ⟨5, _⟩ => ⟨row3617, checked3617⟩
  | ⟨6, _⟩ => ⟨row3618, checked3618⟩
  | ⟨7, _⟩ => ⟨row3619, checked3619⟩
  | ⟨8, _⟩ => ⟨row3620, checked3620⟩
  | ⟨9, _⟩ => ⟨row3621, checked3621⟩
  | ⟨10, _⟩ => ⟨row3622, checked3622⟩
  | ⟨11, _⟩ => ⟨row3623, checked3623⟩
  | ⟨12, _⟩ => ⟨row3624, checked3624⟩
  | ⟨13, _⟩ => ⟨row3625, checked3625⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
