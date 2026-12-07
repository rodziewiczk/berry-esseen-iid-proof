module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3136 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1746471/1000000), (1023711/625000), (39315923/10000000)⟩],
    .empty⟩

theorem checked3136 : row3136.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row3137 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17408017/10000000), (4083223/2500000), (39144843/10000000)⟩],
    .empty⟩

theorem checked3137 : row3137.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row3138 : ProjectionRecord :=
  ⟨.defect,
    [⟨(694969/400000), (25477/15625), (609213/156250)⟩],
    .empty⟩

theorem checked3138 : row3138.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row3139 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17315683/10000000), (506237/312500), (19408309/5000000)⟩],
    .empty⟩

theorem checked3139 : row3139.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row3140 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17279847/10000000), (16112127/10000000), (38659329/10000000)⟩],
    .empty⟩

theorem checked3140 : row3140.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row3141 : ProjectionRecord :=
  ⟨.defect,
    [⟨(860109/500000), (249839/156250), (19236109/5000000)⟩],
    .empty⟩

theorem checked3141 : row3141.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row3142 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17164351/10000000), (15902413/10000000), (19156463/5000000)⟩],
    .empty⟩

theorem checked3142 : row3142.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row3143 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3420451/2000000), (631811/400000), (3813623/1000000)⟩],
    .empty⟩

theorem checked3143 : row3143.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row3144 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4265621/2500000), (15708153/10000000), (9493747/2500000)⟩],
    .empty⟩

theorem checked3144 : row3144.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row3145 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8491317/5000000), (15587753/10000000), (37785227/10000000)⟩],
    .empty⟩

theorem checked3145 : row3145.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row3146 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2116053/1250000), (15500847/10000000), (37598209/10000000)⟩],
    .empty⟩

theorem checked3146 : row3146.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row3147 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16780573/10000000), (15394599/10000000), (37260603/10000000)⟩],
    .empty⟩

theorem checked3147 : row3147.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row3148 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8327207/5000000), (7653949/5000000), (18468407/5000000)⟩],
    .empty⟩

theorem checked3148 : row3148.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row3149 : ProjectionRecord :=
  ⟨.defect,
    [⟨(825217/500000), (3800529/2500000), (36594377/10000000)⟩],
    .empty⟩

theorem checked3149 : row3149.check Seed.band07.val.rho (Seed.band07.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed224 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3136, checked3136⟩
  | ⟨1, _⟩ => ⟨row3137, checked3137⟩
  | ⟨2, _⟩ => ⟨row3138, checked3138⟩
  | ⟨3, _⟩ => ⟨row3139, checked3139⟩
  | ⟨4, _⟩ => ⟨row3140, checked3140⟩
  | ⟨5, _⟩ => ⟨row3141, checked3141⟩
  | ⟨6, _⟩ => ⟨row3142, checked3142⟩
  | ⟨7, _⟩ => ⟨row3143, checked3143⟩
  | ⟨8, _⟩ => ⟨row3144, checked3144⟩
  | ⟨9, _⟩ => ⟨row3145, checked3145⟩
  | ⟨10, _⟩ => ⟨row3146, checked3146⟩
  | ⟨11, _⟩ => ⟨row3147, checked3147⟩
  | ⟨12, _⟩ => ⟨row3148, checked3148⟩
  | ⟨13, _⟩ => ⟨row3149, checked3149⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
