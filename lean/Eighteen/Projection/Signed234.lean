module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4438937/5000000), (3752873/2000000), (12406133/5000000)⟩],
    .empty⟩

theorem checked3276 : row3276.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row3277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4465387/5000000), (18320431/10000000), (24777881/10000000)⟩],
    .empty⟩

theorem checked3277 : row3277.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row3278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8993923/10000000), (17861341/10000000), (24728249/10000000)⟩],
    .empty⟩

theorem checked3278 : row3278.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row3279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(452097/500000), (4349803/2500000), (12320839/5000000)⟩],
    .empty⟩

theorem checked3279 : row3279.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row3280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(904979/1000000), (16908877/10000000), (382777/156250)⟩],
    .empty⟩

theorem checked3280 : row3280.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row3281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1133361/1250000), (4110693/2500000), (2434231/1000000)⟩],
    .empty⟩

theorem checked3281 : row3281.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row3282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9042639/10000000), (15948793/10000000), (24132071/10000000)⟩],
    .empty⟩

theorem checked3282 : row3282.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row3283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9004399/10000000), (15456019/10000000), (2389267/1000000)⟩],
    .empty⟩

theorem checked3283 : row3283.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row3284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1790003/2000000), (14974019/10000000), (5905857/2500000)⟩],
    .empty⟩

theorem checked3284 : row3284.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row3285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8882013/10000000), (14500419/10000000), (23327621/10000000)⟩],
    .empty⟩

theorem checked3285 : row3285.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row3286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8799667/10000000), (561123/400000), (23005583/10000000)⟩],
    .empty⟩

theorem checked3286 : row3286.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row3287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1735813/2000000), (3383291/2500000), (22637643/10000000)⟩],
    .empty⟩

theorem checked3287 : row3287.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row3288 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13384/15625), (6530757/5000000), (22263713/10000000)⟩],
    .empty⟩

theorem checked3288 : row3288.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row3289 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8260923/10000000), (12577179/10000000), (21462191/10000000)⟩],
    .empty⟩

theorem checked3289 : row3289.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed234 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3276, checked3276⟩
  | ⟨1, _⟩ => ⟨row3277, checked3277⟩
  | ⟨2, _⟩ => ⟨row3278, checked3278⟩
  | ⟨3, _⟩ => ⟨row3279, checked3279⟩
  | ⟨4, _⟩ => ⟨row3280, checked3280⟩
  | ⟨5, _⟩ => ⟨row3281, checked3281⟩
  | ⟨6, _⟩ => ⟨row3282, checked3282⟩
  | ⟨7, _⟩ => ⟨row3283, checked3283⟩
  | ⟨8, _⟩ => ⟨row3284, checked3284⟩
  | ⟨9, _⟩ => ⟨row3285, checked3285⟩
  | ⟨10, _⟩ => ⟨row3286, checked3286⟩
  | ⟨11, _⟩ => ⟨row3287, checked3287⟩
  | ⟨12, _⟩ => ⟨row3288, checked3288⟩
  | ⟨13, _⟩ => ⟨row3289, checked3289⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
