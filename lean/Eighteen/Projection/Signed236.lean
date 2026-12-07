module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7451387/10000000), (18593179/10000000), (10912329/5000000)⟩],
    .empty⟩

theorem checked3304 : row3304.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row3305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7551527/10000000), (18190211/10000000), (10967981/5000000)⟩],
    .empty⟩

theorem checked3305 : row3305.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row3306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7639139/10000000), (17713069/10000000), (22004447/10000000)⟩],
    .empty⟩

theorem checked3306 : row3306.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row3307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7713333/10000000), (17231801/10000000), (22031647/10000000)⟩],
    .empty⟩

theorem checked3307 : row3307.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row3308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7773409/10000000), (16747167/10000000), (22019123/10000000)⟩],
    .empty⟩

theorem checked3308 : row3308.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row3309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7818843/10000000), (16259923/10000000), (10984219/5000000)⟩],
    .empty⟩

theorem checked3309 : row3309.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row3310 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7824501/10000000), (1968051/1250000), (2185833/1000000)⟩],
    .empty⟩

theorem checked3310 : row3310.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row3311 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1959929/2500000), (15254207/10000000), (21736199/10000000)⟩],
    .empty⟩

theorem checked3311 : row3311.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row3312 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1953457/2500000), (14738317/10000000), (21557099/10000000)⟩],
    .empty⟩

theorem checked3312 : row3312.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row3313 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7774143/10000000), (7120287/5000000), (10673753/5000000)⟩],
    .empty⟩

theorem checked3313 : row3313.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row3314 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3859237/5000000), (13742387/10000000), (10553329/5000000)⟩],
    .empty⟩

theorem checked3314 : row3314.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row3315 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3833139/5000000), (13272991/10000000), (2606727/1250000)⟩],
    .empty⟩

theorem checked3315 : row3315.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row3316 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7674887/10000000), (6473279/5000000), (10417579/5000000)⟩],
    .empty⟩

theorem checked3316 : row3316.check Seed.band07.val.rho (Seed.band07.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row3317 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7558619/10000000), (6317371/5000000), (10274387/5000000)⟩],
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

end Sharp.Eighteen.Projection
