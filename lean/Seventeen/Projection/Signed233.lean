module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5167959/5000000), (18967411/10000000), (2647967/1000000)⟩],
    .empty⟩

theorem checked3262 : row3262.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row3263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10398023/10000000), (18549621/10000000), (3299167/1250000)⟩],
    .empty⟩

theorem checked3263 : row3263.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row3264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10415653/10000000), (18070547/10000000), (5249643/2000000)⟩],
    .empty⟩

theorem checked3264 : row3264.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row3265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2088999/2000000), (17616913/10000000), (26092921/10000000)⟩],
    .empty⟩

theorem checked3265 : row3265.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row3266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5214933/5000000), (3426969/2000000), (12941297/5000000)⟩],
    .empty⟩

theorem checked3266 : row3266.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row3267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(519841/500000), (8325321/5000000), (12820343/5000000)⟩],
    .empty⟩

theorem checked3267 : row3267.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row3268 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5174701/5000000), (1616813/1000000), (25371331/10000000)⟩],
    .empty⟩

theorem checked3268 : row3268.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row3269 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1285583/1250000), (3921193/2500000), (12536639/5000000)⟩],
    .empty⟩

theorem checked3269 : row3269.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row3270 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2551503/2500000), (15214951/10000000), (4950057/2000000)⟩],
    .empty⟩

theorem checked3270 : row3270.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row3271 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10112363/10000000), (14752877/10000000), (2440239/1000000)⟩],
    .empty⟩

theorem checked3271 : row3271.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row3272 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4988249/5000000), (3566703/2500000), (30011/12500)⟩],
    .empty⟩

theorem checked3272 : row3272.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row3273 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4922431/5000000), (1724977/1250000), (472143/200000)⟩],
    .empty⟩

theorem checked3273 : row3273.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row3274 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1937617/2000000), (13324621/10000000), (4634941/2000000)⟩],
    .empty⟩

theorem checked3274 : row3274.check Seed.band07.val.rho (Seed.band07.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row3275 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4649967/5000000), (12837351/10000000), (22253777/10000000)⟩],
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

end Sharp.Seventeen.Projection
