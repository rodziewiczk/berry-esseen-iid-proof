module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20763793/10000000), (18403801/10000000), (39379203/10000000)⟩],
    .empty⟩

theorem checked3612 : row3612.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row3613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4131161/2000000), (284223/156250), (39022119/10000000)⟩],
    .empty⟩

theorem checked3613 : row3613.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row3614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20581507/10000000), (8976659/5000000), (302213/78125)⟩],
    .empty⟩

theorem checked3614 : row3614.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row3615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(639483/312500), (17688821/10000000), (153267/40000)⟩],
    .empty⟩

theorem checked3615 : row3615.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row3616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20339061/10000000), (697141/400000), (37944919/10000000)⟩],
    .empty⟩

theorem checked3616 : row3616.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row3617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2521169/1250000), (685877/400000), (18772431/5000000)⟩],
    .empty⟩

theorem checked3617 : row3617.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row3618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20030213/10000000), (337851/200000), (7432297/2000000)⟩],
    .empty⟩

theorem checked3618 : row3618.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row3619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(994407/500000), (16641067/10000000), (7355011/2000000)⟩,
     ⟨(13691901/10000000), (12768301/10000000), (23373857/10000000)⟩],
    .empty⟩

theorem checked3619 : row3619.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row3620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19740439/10000000), (16390469/10000000), (36384051/10000000)⟩,
     ⟨(13646219/10000000), (6285873/5000000), (23146003/10000000)⟩],
    .empty⟩

theorem checked3620 : row3620.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row3621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19576867/10000000), (16133397/10000000), (3598251/1000000)⟩,
     ⟨(169909/125000), (1546739/1250000), (4581461/2000000)⟩],
    .empty⟩

theorem checked3621 : row3621.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row3622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9710429/5000000), (7943249/5000000), (8896071/2500000)⟩,
     ⟨(2707587/2000000), (12179737/10000000), (11334113/5000000)⟩],
    .empty⟩

theorem checked3622 : row3622.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row3623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9602931/5000000), (3120499/2000000), (7030049/2000000)⟩,
     ⟨(3367139/2500000), (5989561/5000000), (22402677/10000000)⟩],
    .empty⟩

theorem checked3623 : row3623.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row3624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3773171/2000000), (3071641/2000000), (34463523/10000000)⟩],
    .empty⟩

theorem checked3624 : row3624.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row3625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9207131/5000000), (604011/400000), (33614877/10000000)⟩],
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

end Sharp.Step15.Projection
