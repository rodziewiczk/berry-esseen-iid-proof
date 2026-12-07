module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5124169/2500000), (764189/400000), (43271001/10000000)⟩],
    .empty⟩

theorem checked4508 : row4508.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row4509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5092671/2500000), (18833879/10000000), (42788801/10000000)⟩],
    .empty⟩

theorem checked4509 : row4509.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row4510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5058533/2500000), (18533299/10000000), (10574787/2500000)⟩],
    .empty⟩

theorem checked4510 : row4510.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row4511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10031327/5000000), (4555237/2500000), (41786463/10000000)⟩],
    .empty⟩

theorem checked4511 : row4511.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row4512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19913207/10000000), (17933029/10000000), (8257511/2000000)⟩],
    .empty⟩

theorem checked4512 : row4512.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row4513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9878201/5000000), (220569/125000), (2548971/625000)⟩],
    .empty⟩

theorem checked4513 : row4513.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row4514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9782077/5000000), (4333969/2500000), (40256461/10000000)⟩],
    .empty⟩

theorem checked4514 : row4514.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row4515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1211997/625000), (17048501/10000000), (19871003/5000000)⟩],
    .empty⟩

theorem checked4515 : row4515.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row4516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(767567/400000), (1674287/1000000), (19603871/5000000)⟩],
    .empty⟩

theorem checked4516 : row4516.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row4517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4751161/2500000), (3291537/2000000), (9671251/2500000)⟩],
    .empty⟩

theorem checked4517 : row4517.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row4518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18789179/10000000), (646157/400000), (38142301/10000000)⟩],
    .empty⟩

theorem checked4518 : row4518.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row4519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9285051/5000000), (49541/31250), (7519431/2000000)⟩],
    .empty⟩

theorem checked4519 : row4519.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row4520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18127411/10000000), (15572319/10000000), (18322251/5000000)⟩],
    .empty⟩

theorem checked4520 : row4520.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row4521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17583463/10000000), (1527433/1000000), (17767187/5000000)⟩],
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

end Sharp.Eighteen.Projection
