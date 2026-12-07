module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3150 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1126827/625000), (17122631/10000000), (38275683/10000000)⟩],
    .empty⟩

theorem checked3150 : row3150.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row3151 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17949513/10000000), (17033709/10000000), (1188231/312500)⟩],
    .empty⟩

theorem checked3151 : row3151.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row3152 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17870877/10000000), (4215051/2500000), (37770827/10000000)⟩],
    .empty⟩

theorem checked3152 : row3152.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row3153 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17818369/10000000), (16710583/10000000), (18767369/5000000)⟩],
    .empty⟩

theorem checked3153 : row3153.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row3154 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4429077/2500000), (3304641/2000000), (9316157/2500000)⟩],
    .empty⟩

theorem checked3154 : row3154.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row3155 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17630821/10000000), (8175943/5000000), (18502339/5000000)⟩],
    .empty⟩

theorem checked3155 : row3155.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row3156 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17569887/10000000), (16202943/10000000), (183801/50000)⟩],
    .empty⟩

theorem checked3156 : row3156.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row3157 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17479201/10000000), (16032419/10000000), (7299011/2000000)⟩],
    .empty⟩

theorem checked3157 : row3157.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row3158 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17367057/10000000), (3961779/2500000), (1131713/312500)⟩],
    .empty⟩

theorem checked3158 : row3158.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row3159 : ProjectionRecord :=
  ⟨.defect,
    [⟨(345433/200000), (3135553/2000000), (17972459/5000000)⟩],
    .empty⟩

theorem checked3159 : row3159.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row3160 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17156203/10000000), (774739/500000), (35660919/10000000)⟩],
    .empty⟩

theorem checked3160 : row3160.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row3161 : ProjectionRecord :=
  ⟨.defect,
    [⟨(427059/250000), (15347503/10000000), (35403839/10000000)⟩],
    .empty⟩

theorem checked3161 : row3161.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row3162 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1052181/625000), (7589901/5000000), (4357911/1250000)⟩],
    .empty⟩

theorem checked3162 : row3162.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row3163 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4144973/2500000), (15012763/10000000), (34307311/10000000)⟩],
    .empty⟩

theorem checked3163 : row3163.check Seed.band07.val.rho (Seed.band07.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed225 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3150, checked3150⟩
  | ⟨1, _⟩ => ⟨row3151, checked3151⟩
  | ⟨2, _⟩ => ⟨row3152, checked3152⟩
  | ⟨3, _⟩ => ⟨row3153, checked3153⟩
  | ⟨4, _⟩ => ⟨row3154, checked3154⟩
  | ⟨5, _⟩ => ⟨row3155, checked3155⟩
  | ⟨6, _⟩ => ⟨row3156, checked3156⟩
  | ⟨7, _⟩ => ⟨row3157, checked3157⟩
  | ⟨8, _⟩ => ⟨row3158, checked3158⟩
  | ⟨9, _⟩ => ⟨row3159, checked3159⟩
  | ⟨10, _⟩ => ⟨row3160, checked3160⟩
  | ⟨11, _⟩ => ⟨row3161, checked3161⟩
  | ⟨12, _⟩ => ⟨row3162, checked3162⟩
  | ⟨13, _⟩ => ⟨row3163, checked3163⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
