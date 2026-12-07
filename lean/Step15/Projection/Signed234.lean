module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3276 : ProjectionRecord :=
  ⟨.defect,
    [⟨(563259/500000), (4844249/2500000), (12671599/5000000)⟩],
    .empty⟩

theorem checked3276 : row3276.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row3277 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11356189/10000000), (9469821/5000000), (25315737/10000000)⟩],
    .empty⟩

theorem checked3277 : row3277.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row3278 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5714689/5000000), (9232091/5000000), (40401/16000)⟩],
    .empty⟩

theorem checked3278 : row3278.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row3279 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2861839/2500000), (17955683/10000000), (25122559/10000000)⟩],
    .empty⟩

theorem checked3279 : row3279.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row3280 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11483681/10000000), (8738473/5000000), (24987279/10000000)⟩],
    .empty⟩

theorem checked3280 : row3280.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row3281 : ProjectionRecord :=
  ⟨.defect,
    [⟨(358271/312500), (424169/250000), (309911/125000)⟩],
    .empty⟩

theorem checked3281 : row3281.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row3282 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11424109/10000000), (3290823/2000000), (12282737/5000000)⟩],
    .empty⟩

theorem checked3282 : row3282.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row3283 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11368419/10000000), (127559/80000), (24310939/10000000)⟩],
    .empty⟩

theorem checked3283 : row3283.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row3284 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2822957/2500000), (617383/400000), (12013167/5000000)⟩],
    .empty⟩

theorem checked3284 : row3284.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row3285 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11200471/10000000), (14940839/10000000), (5929259/2500000)⟩],
    .empty⟩

theorem checked3285 : row3285.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row3286 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11091937/10000000), (2890939/2000000), (5845569/2500000)⟩,
     ⟨(7013843/10000000), (1127537/1250000), (1740457/1250000)⟩],
    .empty⟩

theorem checked3286 : row3286.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row3287 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5478183/5000000), (13962611/10000000), (11508001/5000000)⟩,
     ⟨(1385537/2000000), (8710203/10000000), (13656139/10000000)⟩],
    .empty⟩

theorem checked3287 : row3287.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row3288 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1076341/1000000), (13439999/10000000), (22597731/10000000)⟩],
    .empty⟩

theorem checked3288 : row3288.check Seed.band07.val.rho (Seed.band07.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row3289 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(259629/250000), (12939989/10000000), (5448021/2500000)⟩],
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

end Sharp.Step15.Projection
