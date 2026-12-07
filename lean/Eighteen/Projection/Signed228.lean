module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6788687/5000000), (18218579/10000000), (6806849/2000000)⟩],
    .empty⟩

theorem checked3192 : row3192.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row3193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(338247/250000), (17914887/10000000), (16864711/5000000)⟩],
    .empty⟩

theorem checked3193 : row3193.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row3194 : ProjectionRecord :=
  ⟨.defect,
    [⟨(842023/625000), (8788339/5000000), (33410879/10000000)⟩],
    .empty⟩

theorem checked3194 : row3194.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row3195 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5363/4000), (17240483/10000000), (33081091/10000000)⟩],
    .empty⟩

theorem checked3195 : row3195.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row3196 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13333117/10000000), (845207/500000), (32738693/10000000)⟩],
    .empty⟩

theorem checked3196 : row3196.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row3197 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13251659/10000000), (16570233/10000000), (16192957/5000000)⟩],
    .empty⟩

theorem checked3197 : row3197.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row3198 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6581119/5000000), (1015609/625000), (1601117/500000)⟩],
    .empty⟩

theorem checked3198 : row3198.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row3199 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3260179/2500000), (1590743/1000000), (15814717/5000000)⟩],
    .empty⟩

theorem checked3199 : row3199.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row3200 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2586471/2000000), (15585843/10000000), (31242721/10000000)⟩],
    .empty⟩

theorem checked3200 : row3200.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row3201 : ProjectionRecord :=
  ⟨.defect,
    [⟨(100176/78125), (15271051/10000000), (30850979/10000000)⟩],
    .empty⟩

theorem checked3201 : row3201.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row3202 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6352623/5000000), (14957331/10000000), (30449739/10000000)⟩],
    .empty⟩

theorem checked3202 : row3202.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row3203 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3136481/2500000), (7306249/5000000), (30012333/10000000)⟩],
    .empty⟩

theorem checked3203 : row3203.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row3204 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1232979/1000000), (1786211/1250000), (29429263/10000000)⟩],
    .empty⟩

theorem checked3204 : row3204.check Seed.band07.val.rho (Seed.band07.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row3205 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2987943/2500000), (3490987/2500000), (5700591/2000000)⟩],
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

end Sharp.Eighteen.Projection
