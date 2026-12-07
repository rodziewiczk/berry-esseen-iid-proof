module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3820503/2500000), (17925193/10000000), (35504981/10000000)⟩],
    .empty⟩

theorem checked3178 : row3178.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row3179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(608827/400000), (707353/400000), (17600571/5000000)⟩],
    .empty⟩

theorem checked3179 : row3179.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row3180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15150827/10000000), (17394383/10000000), (17443657/5000000)⟩],
    .empty⟩

theorem checked3180 : row3180.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row3181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15075663/10000000), (17106987/10000000), (34566053/10000000)⟩],
    .empty⟩

theorem checked3181 : row3181.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row3182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3748453/2500000), (1051271/625000), (684731/200000)⟩],
    .empty⟩

theorem checked3182 : row3182.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row3183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14904057/10000000), (8271171/5000000), (4237263/1250000)⟩],
    .empty⟩

theorem checked3183 : row3183.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row3184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14809329/10000000), (3253581/2000000), (6710603/2000000)⟩],
    .empty⟩

theorem checked3184 : row3184.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row3185 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7349293/5000000), (15985649/10000000), (33193441/10000000)⟩],
    .empty⟩

theorem checked3185 : row3185.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row3186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14593669/10000000), (1964333/1250000), (2052209/625000)⟩],
    .empty⟩

theorem checked3186 : row3186.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row3187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3620739/2500000), (15444681/10000000), (3247043/1000000)⟩],
    .empty⟩

theorem checked3187 : row3187.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row3188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7174663/5000000), (3790197/2500000), (32086461/10000000)⟩],
    .empty⟩

theorem checked3188 : row3188.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row3189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14227633/10000000), (744659/500000), (7927179/2500000)⟩],
    .empty⟩

theorem checked3189 : row3189.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row3190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(436297/312500), (7296677/5000000), (6219537/2000000)⟩],
    .empty⟩

theorem checked3190 : row3190.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row3191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3403903/2500000), (1791099/1250000), (30275689/10000000)⟩],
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

end Sharp.Seventeen.Projection
