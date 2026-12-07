module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5868311/2500000), (19391557/10000000), (347961/80000)⟩],
    .empty⟩

theorem checked4508 : row4508.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row4509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(933141/400000), (19115709/10000000), (21504877/5000000)⟩],
    .empty⟩

theorem checked4509 : row4509.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row4510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23170553/10000000), (940407/500000), (42516257/10000000)⟩],
    .empty⟩

theorem checked4510 : row4510.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row4511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2296889/1000000), (9239237/5000000), (20998731/5000000)⟩],
    .empty⟩

theorem checked4511 : row4511.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row4512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5699437/2500000), (18185977/10000000), (41495643/10000000)⟩],
    .empty⟩

theorem checked4512 : row4512.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row4513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2827287/1250000), (17893937/10000000), (40988779/10000000)⟩],
    .empty⟩

theorem checked4513 : row4513.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row4514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22393459/10000000), (17576237/10000000), (1264249/312500)⟩],
    .empty⟩

theorem checked4514 : row4514.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row4515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22195539/10000000), (17283691/10000000), (19969097/5000000)⟩],
    .empty⟩

theorem checked4515 : row4515.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row4516 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10980069/5000000), (16971039/10000000), (19699533/5000000)⟩],
    .empty⟩

theorem checked4516 : row4516.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row4517 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10874189/5000000), (4170213/2500000), (19436591/5000000)⟩],
    .empty⟩

theorem checked4517 : row4517.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row4518 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21497809/10000000), (4092403/2500000), (19162629/5000000)⟩],
    .empty⟩

theorem checked4518 : row4518.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row4519 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21244223/10000000), (8031057/5000000), (18887771/5000000)⟩],
    .empty⟩

theorem checked4519 : row4519.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row4520 : ProjectionRecord :=
  ⟨.defect,
    [⟨(829661/400000), (7888293/5000000), (36821083/10000000)⟩],
    .empty⟩

theorem checked4520 : row4520.check Seed.band10.val.rho (Seed.band10.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row4521 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10060423/5000000), (618861/400000), (7141493/2000000)⟩],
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

end Sharp.Step16.Projection
