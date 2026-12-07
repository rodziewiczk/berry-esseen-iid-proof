module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17931329/10000000), (18094091/10000000), (7826143/2000000)⟩],
    .empty⟩

theorem checked3612 : row3612.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row3613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8920303/5000000), (17886667/10000000), (38777997/10000000)⟩],
    .empty⟩

theorem checked3613 : row3613.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row3614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8887023/5000000), (17651443/10000000), (9609971/2500000)⟩],
    .empty⟩

theorem checked3614 : row3614.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row3615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8836661/5000000), (17396717/10000000), (19038419/5000000)⟩],
    .empty⟩

theorem checked3615 : row3615.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row3616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17567001/10000000), (17147519/10000000), (94271/25000)⟩],
    .empty⟩

theorem checked3616 : row3616.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row3617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8713029/5000000), (674989/400000), (37315061/10000000)⟩],
    .empty⟩

theorem checked3617 : row3617.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row3618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17307711/10000000), (16625853/10000000), (18467789/5000000)⟩],
    .empty⟩

theorem checked3618 : row3618.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row3619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17185763/10000000), (16379017/10000000), (36552307/10000000)⟩],
    .empty⟩

theorem checked3619 : row3619.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row3620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17058857/10000000), (645321/400000), (36164401/10000000)⟩],
    .empty⟩

theorem checked3620 : row3620.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row3621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2115723/1250000), (1985853/1250000), (4471389/1250000)⟩],
    .empty⟩

theorem checked3621 : row3621.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row3622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4197369/2500000), (62571/40000), (35374473/10000000)⟩],
    .empty⟩

theorem checked3622 : row3622.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row3623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2076869/1250000), (7686141/5000000), (34950987/10000000)⟩],
    .empty⟩

theorem checked3623 : row3623.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row3624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16318661/10000000), (3026459/2000000), (6853241/2000000)⟩],
    .empty⟩

theorem checked3624 : row3624.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row3625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3981373/2500000), (2975903/2000000), (33419819/10000000)⟩],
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

end Sharp.Seventeen.Projection
