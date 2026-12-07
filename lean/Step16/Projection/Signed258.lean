module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3612 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19240283/10000000), (4558807/2500000), (39243857/10000000)⟩],
    .empty⟩

theorem checked3612 : row3612.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row3613 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4785423/2500000), (721/400), (1944457/500000)⟩],
    .empty⟩

theorem checked3613 : row3613.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row3614 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1907147/1000000), (2223623/1250000), (3855069/1000000)⟩],
    .empty⟩

theorem checked3614 : row3614.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row3615 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9481389/5000000), (3505447/2000000), (7637209/2000000)⟩],
    .empty⟩

theorem checked3615 : row3615.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row3616 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9424069/5000000), (17275469/10000000), (18908021/5000000)⟩],
    .empty⟩

theorem checked3616 : row3616.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row3617 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4673529/2500000), (16998617/10000000), (18709807/5000000)⟩],
    .empty⟩

theorem checked3617 : row3617.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row3618 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9283121/5000000), (837361/500000), (37038349/10000000)⟩],
    .empty⟩

theorem checked3618 : row3618.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row3619 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4608753/2500000), (16498237/10000000), (1832681/500000)⟩],
    .empty⟩

theorem checked3619 : row3619.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row3620 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1829851/1000000), (16250117/10000000), (7252857/2000000)⟩],
    .empty⟩

theorem checked3620 : row3620.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row3621 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18154067/10000000), (8000377/5000000), (35868723/10000000)⟩],
    .empty⟩

theorem checked3621 : row3621.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row3622 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18008507/10000000), (1575531/1000000), (35471301/10000000)⟩],
    .empty⟩

theorem checked3622 : row3622.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row3623 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17813017/10000000), (15476559/10000000), (8760317/2500000)⟩],
    .empty⟩

theorem checked3623 : row3623.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row3624 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2187051/1250000), (3808649/2500000), (34355591/10000000)⟩],
    .empty⟩

theorem checked3624 : row3624.check Seed.band08.val.rho (Seed.band08.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row3625 : ProjectionRecord :=
  ⟨.defect,
    [⟨(683043/400000), (7489717/5000000), (16754073/5000000)⟩],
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

end Sharp.Step16.Projection
