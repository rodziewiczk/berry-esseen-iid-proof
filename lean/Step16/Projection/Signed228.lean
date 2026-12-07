module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3120781/2000000), (4622151/2500000), (34255859/10000000)⟩],
    .empty⟩

theorem checked3192 : row3192.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row3193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1943421/1250000), (18180183/10000000), (1060851/312500)⟩],
    .empty⟩

theorem checked3193 : row3193.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row3194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3095731/2000000), (356731/200000), (16812191/5000000)⟩],
    .empty⟩

theorem checked3194 : row3194.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row3195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15402567/10000000), (17495749/10000000), (33291021/10000000)⟩],
    .empty⟩

theorem checked3195 : row3195.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row3196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(612597/400000), (4288533/2500000), (4118073/1250000)⟩],
    .empty⟩

theorem checked3196 : row3196.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row3197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15220151/10000000), (16815491/10000000), (16294219/5000000)⟩],
    .empty⟩

theorem checked3197 : row3197.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row3198 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7558201/5000000), (16481767/10000000), (4027699/1250000)⟩],
    .empty⟩

theorem checked3198 : row3198.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row3199 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7486027/5000000), (1008239/625000), (15911307/5000000)⟩],
    .empty⟩

theorem checked3199 : row3199.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row3200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14834473/10000000), (7897897/5000000), (1256971/400000)⟩],
    .empty⟩

theorem checked3200 : row3200.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row3201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2941579/2000000), (1547697/1000000), (15514821/5000000)⟩],
    .empty⟩

theorem checked3201 : row3201.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row3202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14573503/10000000), (3031947/2000000), (6125199/2000000)⟩],
    .empty⟩

theorem checked3202 : row3202.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row3203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14386001/10000000), (14807091/10000000), (1207301/400000)⟩],
    .empty⟩

theorem checked3203 : row3203.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row3204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14138197/10000000), (14479413/10000000), (29596401/10000000)⟩],
    .empty⟩

theorem checked3204 : row3204.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row3205 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6852919/5000000), (14147373/10000000), (28666753/10000000)⟩],
    .empty⟩

theorem checked3205 : row3205.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed228 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3192, checked3192⟩
  | ⟨1, _⟩ => ⟨row3193, checked3193⟩
  | ⟨2, _⟩ => ⟨row3194, checked3194⟩
  | ⟨3, _⟩ => ⟨row3195, checked3195⟩
  | ⟨4, _⟩ => ⟨row3196, checked3196⟩
  | ⟨5, _⟩ => ⟨row3197, checked3197⟩
  | ⟨6, _⟩ => ⟨row3198, checked3198⟩
  | ⟨7, _⟩ => ⟨row3199, checked3199⟩
  | ⟨8, _⟩ => ⟨row3200, checked3200⟩
  | ⟨9, _⟩ => ⟨row3201, checked3201⟩
  | ⟨10, _⟩ => ⟨row3202, checked3202⟩
  | ⟨11, _⟩ => ⟨row3203, checked3203⟩
  | ⟨12, _⟩ => ⟨row3204, checked3204⟩
  | ⟨13, _⟩ => ⟨row3205, checked3205⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
