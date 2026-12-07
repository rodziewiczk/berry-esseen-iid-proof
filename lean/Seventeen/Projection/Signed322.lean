module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5470217/2500000), (19236253/10000000), (43373679/10000000)⟩],
    .empty⟩

theorem checked4508 : row4508.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row4509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21746179/10000000), (9481543/5000000), (10722503/2500000)⟩],
    .empty⟩

theorem checked4509 : row4509.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row4510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1349983/625000), (2332339/1250000), (42398587/10000000)⟩],
    .empty⟩

theorem checked4510 : row4510.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row4511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21414383/10000000), (18338937/10000000), (1047077/250000)⟩],
    .empty⟩

theorem checked4511 : row4511.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row4512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21254843/10000000), (3609779/2000000), (5172853/1250000)⟩],
    .empty⟩

theorem checked4512 : row4512.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row4513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21087497/10000000), (4439821/2500000), (20438743/5000000)⟩],
    .empty⟩

theorem checked4513 : row4513.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row4514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5220061/2500000), (17445911/10000000), (20173881/5000000)⟩],
    .empty⟩

theorem checked4514 : row4514.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row4515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5174029/2500000), (17156151/10000000), (39831779/10000000)⟩],
    .empty⟩

theorem checked4515 : row4515.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row4516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(20478253/10000000), (842363/500000), (39295259/10000000)⟩],
    .empty⟩

theorem checked4516 : row4516.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row4517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10140541/5000000), (16559769/10000000), (38771073/10000000)⟩],
    .empty⟩

theorem checked4517 : row4517.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row4518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2506177/1250000), (16252551/10000000), (955649/250000)⟩],
    .empty⟩

theorem checked4518 : row4518.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row4519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(495359/250000), (15948639/10000000), (18839347/5000000)⟩],
    .empty⟩

theorem checked4519 : row4519.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row4520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(967181/500000), (7832831/5000000), (4590651/1250000)⟩],
    .empty⟩

theorem checked4520 : row4520.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row4521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18763897/10000000), (7682203/5000000), (17806731/5000000)⟩],
    .empty⟩

theorem checked4521 : row4521.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed322 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4508, checked4508⟩
  | ⟨1, _⟩ => ⟨row4509, checked4509⟩
  | ⟨2, _⟩ => ⟨row4510, checked4510⟩
  | ⟨3, _⟩ => ⟨row4511, checked4511⟩
  | ⟨4, _⟩ => ⟨row4512, checked4512⟩
  | ⟨5, _⟩ => ⟨row4513, checked4513⟩
  | ⟨6, _⟩ => ⟨row4514, checked4514⟩
  | ⟨7, _⟩ => ⟨row4515, checked4515⟩
  | ⟨8, _⟩ => ⟨row4516, checked4516⟩
  | ⟨9, _⟩ => ⟨row4517, checked4517⟩
  | ⟨10, _⟩ => ⟨row4518, checked4518⟩
  | ⟨11, _⟩ => ⟨row4519, checked4519⟩
  | ⟨12, _⟩ => ⟨row4520, checked4520⟩
  | ⟨13, _⟩ => ⟨row4521, checked4521⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
