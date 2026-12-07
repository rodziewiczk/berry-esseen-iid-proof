module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14301951/10000000), (4451623/2500000), (7081649/2000000)⟩],
    .empty⟩

theorem checked3178 : row3178.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row3179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14245277/10000000), (1756721/1000000), (8776497/2500000)⟩],
    .empty⟩

theorem checked3179 : row3179.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row3180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14180889/10000000), (1080009/625000), (1087311/312500)⟩],
    .empty⟩

theorem checked3180 : row3180.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row3181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14111153/10000000), (16994791/10000000), (34474193/10000000)⟩],
    .empty⟩

theorem checked3181 : row3181.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row3182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7017551/5000000), (1671267/1000000), (6829231/2000000)⟩],
    .empty⟩

theorem checked3182 : row3182.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row3183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1395189/1000000), (3287703/2000000), (33809369/10000000)⟩],
    .empty⟩

theorem checked3183 : row3183.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row3184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(21662/15625), (4041493/2500000), (33465677/10000000)⟩],
    .empty⟩

theorem checked3184 : row3184.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row3185 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13765697/10000000), (3972633/2500000), (8277889/2500000)⟩],
    .empty⟩

theorem checked3185 : row3185.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row3186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6833899/5000000), (15621337/10000000), (32754737/10000000)⟩],
    .empty⟩

theorem checked3186 : row3186.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row3187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13563899/10000000), (3838159/2500000), (32390667/10000000)⟩],
    .empty⟩

theorem checked3187 : row3187.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row3188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13439953/10000000), (7535703/5000000), (8002173/2500000)⟩],
    .empty⟩

theorem checked3188 : row3188.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row3189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6663111/5000000), (14805543/10000000), (1977009/625000)⟩],
    .empty⟩

theorem checked3189 : row3189.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row3190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2615621/2000000), (1813627/1250000), (31023401/10000000)⟩],
    .empty⟩

theorem checked3190 : row3190.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row3191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(127529/100000), (3561539/2500000), (30202029/10000000)⟩],
    .empty⟩

theorem checked3191 : row3191.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed227 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3178, checked3178⟩
  | ⟨1, _⟩ => ⟨row3179, checked3179⟩
  | ⟨2, _⟩ => ⟨row3180, checked3180⟩
  | ⟨3, _⟩ => ⟨row3181, checked3181⟩
  | ⟨4, _⟩ => ⟨row3182, checked3182⟩
  | ⟨5, _⟩ => ⟨row3183, checked3183⟩
  | ⟨6, _⟩ => ⟨row3184, checked3184⟩
  | ⟨7, _⟩ => ⟨row3185, checked3185⟩
  | ⟨8, _⟩ => ⟨row3186, checked3186⟩
  | ⟨9, _⟩ => ⟨row3187, checked3187⟩
  | ⟨10, _⟩ => ⟨row3188, checked3188⟩
  | ⟨11, _⟩ => ⟨row3189, checked3189⟩
  | ⟨12, _⟩ => ⟨row3190, checked3190⟩
  | ⟨13, _⟩ => ⟨row3191, checked3191⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
