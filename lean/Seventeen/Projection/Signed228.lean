module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(580703/400000), (229277/125000), (85339/25000)⟩],
    .empty⟩

theorem checked3192 : row3192.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row3193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7232971/5000000), (721451/400000), (16914509/5000000)⟩],
    .empty⟩

theorem checked3193 : row3193.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row3194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(112526/78125), (8847783/5000000), (2094281/625000)⟩],
    .empty⟩

theorem checked3194 : row3194.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row3195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14333297/10000000), (8678617/5000000), (6635411/2000000)⟩],
    .empty⟩

theorem checked3195 : row3195.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row3196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(356321/250000), (17018461/10000000), (32832801/10000000)⟩],
    .empty⟩

theorem checked3196 : row3196.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row3197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(885327/625000), (3336449/2000000), (253738/78125)⟩],
    .empty⟩

theorem checked3197 : row3197.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row3198 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14069187/10000000), (654231/400000), (256907/80000)⟩],
    .empty⟩

theorem checked3198 : row3198.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row3199 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13937221/10000000), (16009933/10000000), (31717667/10000000)⟩],
    .empty⟩

theorem checked3199 : row3199.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row3200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13815457/10000000), (15681439/10000000), (156627/50000)⟩],
    .empty⟩

theorem checked3200 : row3200.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row3201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13697869/10000000), (3841197/2500000), (15466163/5000000)⟩],
    .empty⟩

theorem checked3201 : row3201.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row3202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13572939/10000000), (940607/625000), (30530199/10000000)⟩],
    .empty⟩

theorem checked3202 : row3202.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row3203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13400359/10000000), (229703/156250), (15044881/5000000)⟩],
    .empty⟩

theorem checked3203 : row3203.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row3204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6584741/5000000), (7187959/5000000), (5901053/2000000)⟩],
    .empty⟩

theorem checked3204 : row3204.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row3205 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1595771/1250000), (7023637/5000000), (2857741/1000000)⟩],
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

end Sharp.Seventeen.Projection
