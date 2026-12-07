module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9631671/10000000), (18836333/10000000), (1054571/400000)⟩],
    .empty⟩

theorem checked3262 : row3262.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row3263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9690061/10000000), (3683859/2000000), (26279339/10000000)⟩],
    .empty⟩

theorem checked3263 : row3263.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row3264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9708101/10000000), (560699/312500), (26136817/10000000)⟩],
    .empty⟩

theorem checked3264 : row3264.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row3265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9735579/10000000), (17489403/10000000), (6495679/2500000)⟩],
    .empty⟩

theorem checked3265 : row3265.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row3266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(607669/625000), (17009439/10000000), (12887379/5000000)⟩],
    .empty⟩

theorem checked3266 : row3266.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row3267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1211659/1250000), (16527669/10000000), (127677/50000)⟩],
    .empty⟩

theorem checked3267 : row3267.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row3268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9649927/10000000), (16047223/10000000), (25268189/10000000)⟩],
    .empty⟩

theorem checked3268 : row3268.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row3269 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9590569/10000000), (7783123/5000000), (24972453/10000000)⟩],
    .empty⟩

theorem checked3269 : row3269.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row3270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9517763/10000000), (7551379/5000000), (2465141/1000000)⟩],
    .empty⟩

theorem checked3270 : row3270.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row3271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1886163/2000000), (585707/400000), (12152689/5000000)⟩],
    .empty⟩

theorem checked3271 : row3271.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row3272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9305837/10000000), (1416019/1000000), (23914971/10000000)⟩],
    .empty⟩

theorem checked3272 : row3272.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row3273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2297099/2500000), (3425101/2500000), (183746/78125)⟩],
    .empty⟩

theorem checked3273 : row3273.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row3274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2260669/2500000), (1653479/1250000), (23089229/10000000)⟩],
    .empty⟩

theorem checked3274 : row3274.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row3275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4340171/5000000), (12744617/10000000), (5542711/2500000)⟩],
    .empty⟩

theorem checked3275 : row3275.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed233 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3262, checked3262⟩
  | ⟨1, _⟩ => ⟨row3263, checked3263⟩
  | ⟨2, _⟩ => ⟨row3264, checked3264⟩
  | ⟨3, _⟩ => ⟨row3265, checked3265⟩
  | ⟨4, _⟩ => ⟨row3266, checked3266⟩
  | ⟨5, _⟩ => ⟨row3267, checked3267⟩
  | ⟨6, _⟩ => ⟨row3268, checked3268⟩
  | ⟨7, _⟩ => ⟨row3269, checked3269⟩
  | ⟨8, _⟩ => ⟨row3270, checked3270⟩
  | ⟨9, _⟩ => ⟨row3271, checked3271⟩
  | ⟨10, _⟩ => ⟨row3272, checked3272⟩
  | ⟨11, _⟩ => ⟨row3273, checked3273⟩
  | ⟨12, _⟩ => ⟨row3274, checked3274⟩
  | ⟨13, _⟩ => ⟨row3275, checked3275⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
