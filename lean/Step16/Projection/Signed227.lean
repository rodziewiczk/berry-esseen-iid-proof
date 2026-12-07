module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3178 : ProjectionRecord :=
  ⟨.defect,
    [⟨(131301/80000), (18066003/10000000), (35619853/10000000)⟩],
    .empty⟩

theorem checked3178 : row3178.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row3179 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16345797/10000000), (1113889/625000), (1412567/400000)⟩],
    .empty⟩

theorem checked3179 : row3179.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row3180 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1016841/625000), (17529997/10000000), (34998237/10000000)⟩],
    .empty⟩

theorem checked3180 : row3180.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row3181 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8093971/5000000), (17240241/10000000), (1083601/312500)⟩],
    .empty⟩

theorem checked3181 : row3181.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row3182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16099323/10000000), (4237813/2500000), (34344027/10000000)⟩],
    .empty⟩

theorem checked3182 : row3182.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row3183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16000921/10000000), (3333001/2000000), (6800597/2000000)⟩],
    .empty⟩

theorem checked3183 : row3183.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row3184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15899557/10000000), (16389153/10000000), (33656917/10000000)⟩],
    .empty⟩

theorem checked3184 : row3184.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row3185 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15773727/10000000), (8049729/5000000), (33291381/10000000)⟩],
    .empty⟩

theorem checked3185 : row3185.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row3186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15660659/10000000), (7913191/5000000), (4116473/1250000)⟩],
    .empty⟩

theorem checked3186 : row3186.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row3187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15541431/10000000), (3888581/2500000), (6513081/2000000)⟩],
    .empty⟩

theorem checked3187 : row3187.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row3188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3079437/2000000), (15267931/10000000), (3217961/1000000)⟩],
    .empty⟩

theorem checked3188 : row3188.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row3189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15266279/10000000), (14998281/10000000), (31800461/10000000)⟩],
    .empty⟩

theorem checked3189 : row3189.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row3190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14979273/10000000), (7347319/5000000), (3898349/1250000)⟩],
    .empty⟩

theorem checked3190 : row3190.check Seed.band07.val.rho (Seed.band07.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row3191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14609809/10000000), (14428083/10000000), (30364079/10000000)⟩],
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

end Sharp.Step16.Projection
