module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8691403/10000000), (9441471/5000000), (22096331/10000000)⟩],
    .empty⟩

theorem checked3304 : row3304.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row3305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(880447/1000000), (18478513/10000000), (11101621/5000000)⟩],
    .empty⟩

theorem checked3305 : row3305.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row3306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4451719/5000000), (562511/312500), (5566907/2500000)⟩],
    .empty⟩

theorem checked3306 : row3306.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row3307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1123411/1250000), (4379531/2500000), (11145507/5000000)⟩],
    .empty⟩

theorem checked3307 : row3307.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row3308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9055221/10000000), (17032577/10000000), (22274949/10000000)⟩],
    .empty⟩

theorem checked3308 : row3308.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row3309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2276659/2500000), (3308891/2000000), (11110493/5000000)⟩],
    .empty⟩

theorem checked3309 : row3309.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row3310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9109289/10000000), (16025001/10000000), (5526263/2500000)⟩],
    .empty⟩

theorem checked3310 : row3310.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row3311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1140823/1250000), (7766979/5000000), (21980163/10000000)⟩],
    .empty⟩

theorem checked3311 : row3311.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row3312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4546371/5000000), (7505557/5000000), (4359021/2000000)⟩],
    .empty⟩

theorem checked3312 : row3312.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row3313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4522121/5000000), (14501851/10000000), (21580539/10000000)⟩],
    .empty⟩

theorem checked3313 : row3313.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row3314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4488437/5000000), (13999093/10000000), (1066717/500000)⟩],
    .empty⟩

theorem checked3314 : row3314.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row3315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8914473/10000000), (3381421/2500000), (21077017/10000000)⟩],
    .empty⟩

theorem checked3315 : row3315.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row3316 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8920961/10000000), (6598237/5000000), (21055063/10000000)⟩],
    .empty⟩

theorem checked3316 : row3316.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row3317 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8784681/10000000), (3220163/2500000), (10383031/5000000)⟩],
    .empty⟩

theorem checked3317 : row3317.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed236 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3304, checked3304⟩
  | ⟨1, _⟩ => ⟨row3305, checked3305⟩
  | ⟨2, _⟩ => ⟨row3306, checked3306⟩
  | ⟨3, _⟩ => ⟨row3307, checked3307⟩
  | ⟨4, _⟩ => ⟨row3308, checked3308⟩
  | ⟨5, _⟩ => ⟨row3309, checked3309⟩
  | ⟨6, _⟩ => ⟨row3310, checked3310⟩
  | ⟨7, _⟩ => ⟨row3311, checked3311⟩
  | ⟨8, _⟩ => ⟨row3312, checked3312⟩
  | ⟨9, _⟩ => ⟨row3313, checked3313⟩
  | ⟨10, _⟩ => ⟨row3314, checked3314⟩
  | ⟨11, _⟩ => ⟨row3315, checked3315⟩
  | ⟨12, _⟩ => ⟨row3316, checked3316⟩
  | ⟨13, _⟩ => ⟨row3317, checked3317⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
