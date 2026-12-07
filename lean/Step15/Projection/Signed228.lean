module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1054973/625000), (9334033/5000000), (17205409/5000000)⟩],
    .empty⟩

theorem checked3192 : row3192.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row3193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16822767/10000000), (18352271/10000000), (6821969/2000000)⟩],
    .empty⟩

theorem checked3193 : row3193.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row3194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8376303/5000000), (281333/156250), (33794741/10000000)⟩],
    .empty⟩

theorem checked3194 : row3194.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row3195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8337783/5000000), (3532353/2000000), (33470067/10000000)⟩],
    .empty⟩

theorem checked3195 : row3195.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row3196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8292911/5000000), (2164617/1250000), (16566191/5000000)⟩],
    .empty⟩

theorem checked3196 : row3196.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row3197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16489363/10000000), (8487811/5000000), (8196461/2500000)⟩],
    .empty⟩

theorem checked3197 : row3197.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row3198 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16383547/10000000), (1663567/1000000), (1297161/400000)⟩],
    .empty⟩

theorem checked3198 : row3198.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row3199 : ProjectionRecord :=
  ⟨.defect,
    [⟨(81291/50000), (1629933/1000000), (32055693/10000000)⟩],
    .empty⟩

theorem checked3199 : row3199.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row3200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8041293/5000000), (1593489/1000000), (15823259/5000000)⟩],
    .empty⟩

theorem checked3200 : row3200.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row3201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15952983/10000000), (156137/100000), (6252617/2000000)⟩,
     ⟨(2184063/2000000), (2822477/2500000), (9697313/5000000)⟩],
    .empty⟩

theorem checked3201 : row3201.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row3202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7907573/5000000), (15294123/10000000), (30870957/10000000)⟩,
     ⟨(2716979/2500000), (11059187/10000000), (9587843/5000000)⟩],
    .empty⟩

theorem checked3202 : row3202.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row3203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15648259/10000000), (14960327/10000000), (30457081/10000000)⟩,
     ⟨(337759/312500), (338379/312500), (9470497/5000000)⟩],
    .empty⟩

theorem checked3203 : row3203.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row3204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15364571/10000000), (7303327/5000000), (7469027/2500000)⟩,
     ⟨(2671813/2500000), (10582917/10000000), (3711937/2000000)⟩],
    .empty⟩

theorem checked3204 : row3204.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row3205 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(14936189/10000000), (7146643/5000000), (14491019/5000000)⟩],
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

end Sharp.Step15.Projection
