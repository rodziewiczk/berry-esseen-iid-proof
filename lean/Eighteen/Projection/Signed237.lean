module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3318 : ProjectionRecord :=
  ⟨.defect,
    [⟨(421371/625000), (4588251/2500000), (20288877/10000000)⟩],
    .empty⟩

theorem checked3318 : row3318.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row3319 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6847279/10000000), (8991873/5000000), (4091291/2000000)⟩],
    .empty⟩

theorem checked3319 : row3319.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row3320 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6941661/10000000), (875543/500000), (20579777/10000000)⟩],
    .empty⟩

theorem checked3320 : row3320.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row3321 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7048701/10000000), (426489/250000), (10342359/5000000)⟩],
    .empty⟩

theorem checked3321 : row3321.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row3322 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7117917/10000000), (518031/312500), (20723337/10000000)⟩],
    .empty⟩

theorem checked3322 : row3322.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row3323 : ProjectionRecord :=
  ⟨.defect,
    [⟨(224167/312500), (16090803/10000000), (20722009/10000000)⟩],
    .empty⟩

theorem checked3323 : row3323.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row3324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1437931/2000000), (15574959/10000000), (10329333/5000000)⟩],
    .empty⟩

theorem checked3324 : row3324.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row3325 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7216009/10000000), (15083893/10000000), (1286387/625000)⟩],
    .empty⟩

theorem checked3325 : row3325.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row3326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1440319/2000000), (1456351/1000000), (10223061/5000000)⟩],
    .empty⟩

theorem checked3326 : row3326.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row3327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7197949/10000000), (14088637/10000000), (20300371/10000000)⟩],
    .empty⟩

theorem checked3327 : row3327.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row3328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(56172/78125), (2728439/2000000), (5036903/2500000)⟩],
    .empty⟩

theorem checked3328 : row3328.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row3329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7231147/10000000), (13346719/10000000), (20250017/10000000)⟩],
    .empty⟩

theorem checked3329 : row3329.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row3330 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7259151/10000000), (13039469/10000000), (2031761/1000000)⟩],
    .empty⟩

theorem checked3330 : row3330.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row3331 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3585177/5000000), (12720337/10000000), (10045951/5000000)⟩],
    .empty⟩

theorem checked3331 : row3331.check Seed.band07.val.rho (Seed.band07.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed237 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3318, checked3318⟩
  | ⟨1, _⟩ => ⟨row3319, checked3319⟩
  | ⟨2, _⟩ => ⟨row3320, checked3320⟩
  | ⟨3, _⟩ => ⟨row3321, checked3321⟩
  | ⟨4, _⟩ => ⟨row3322, checked3322⟩
  | ⟨5, _⟩ => ⟨row3323, checked3323⟩
  | ⟨6, _⟩ => ⟨row3324, checked3324⟩
  | ⟨7, _⟩ => ⟨row3325, checked3325⟩
  | ⟨8, _⟩ => ⟨row3326, checked3326⟩
  | ⟨9, _⟩ => ⟨row3327, checked3327⟩
  | ⟨10, _⟩ => ⟨row3328, checked3328⟩
  | ⟨11, _⟩ => ⟨row3329, checked3329⟩
  | ⟨12, _⟩ => ⟨row3330, checked3330⟩
  | ⟨13, _⟩ => ⟨row3331, checked3331⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
