module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8883167/5000000), (18291731/10000000), (17907281/5000000)⟩],
    .empty⟩

theorem checked3178 : row3178.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row3179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17690247/10000000), (1127487/625000), (7100317/2000000)⟩],
    .empty⟩

theorem checked3179 : row3179.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row3180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17641999/10000000), (8885007/5000000), (17601407/5000000)⟩],
    .empty⟩

theorem checked3180 : row3180.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row3181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3509439/2000000), (17469921/10000000), (4358867/1250000)⟩],
    .empty⟩

theorem checked3181 : row3181.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row3182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2180971/1250000), (17173187/10000000), (17266477/5000000)⟩],
    .empty⟩

theorem checked3182 : row3182.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row3183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17341019/10000000), (8438803/5000000), (34187323/10000000)⟩],
    .empty⟩

theorem checked3183 : row3183.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row3184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17216709/10000000), (2072799/1250000), (8456933/2500000)⟩],
    .empty⟩

theorem checked3184 : row3184.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row3185 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17044031/10000000), (4065123/2500000), (16717443/5000000)⟩],
    .empty⟩

theorem checked3185 : row3185.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row3186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8459593/5000000), (1997669/1250000), (8267429/2500000)⟩],
    .empty⟩

theorem checked3186 : row3186.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row3187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4196961/2500000), (7851727/5000000), (1307919/400000)⟩],
    .empty⟩

theorem checked3187 : row3187.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row3188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8314551/5000000), (192637/125000), (32306599/10000000)⟩,
     ⟨(722243/625000), (11400971/10000000), (5055807/2500000)⟩],
    .empty⟩

theorem checked3188 : row3188.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row3189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16485457/10000000), (15135893/10000000), (15961247/5000000)⟩,
     ⟨(575073/500000), (11198589/10000000), (20000991/10000000)⟩],
    .empty⟩

theorem checked3189 : row3189.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row3190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16177567/10000000), (7412493/5000000), (978507/312500)⟩],
    .empty⟩

theorem checked3190 : row3190.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row3191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1972049/1250000), (1819179/1250000), (7620233/2500000)⟩],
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

end Sharp.Step15.Projection
