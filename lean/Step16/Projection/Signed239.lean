module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3218711/5000000), (3562027/2000000), (17415503/10000000)⟩],
    .empty⟩

theorem checked3346 : row3346.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row3347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3258907/5000000), (17866653/10000000), (2212337/1250000)⟩],
    .empty⟩

theorem checked3347 : row3347.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row3348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6563819/10000000), (8713511/5000000), (17939483/10000000)⟩],
    .empty⟩

theorem checked3348 : row3348.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row3349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6661479/10000000), (8474573/5000000), (3621059/2000000)⟩],
    .empty⟩

theorem checked3349 : row3349.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row3350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6779353/10000000), (16496357/10000000), (18258309/10000000)⟩],
    .empty⟩

theorem checked3350 : row3350.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row3351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(274143/400000), (3201747/2000000), (18341311/10000000)⟩],
    .empty⟩

theorem checked3351 : row3351.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row3352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8643/12500), (7758697/5000000), (18384863/10000000)⟩],
    .empty⟩

theorem checked3352 : row3352.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row3353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(43507/62500), (1878601/1250000), (4597607/2500000)⟩],
    .empty⟩

theorem checked3353 : row3353.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row3354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7071193/10000000), (7340099/5000000), (4631407/2500000)⟩],
    .empty⟩

theorem checked3354 : row3354.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row3355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3581537/5000000), (287837/200000), (18751253/10000000)⟩],
    .empty⟩

theorem checked3355 : row3355.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row3356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11363/15625), (14117389/10000000), (9483933/5000000)⟩],
    .empty⟩

theorem checked3356 : row3356.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row3357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(916719/1250000), (13802603/10000000), (1911927/1000000)⟩],
    .empty⟩

theorem checked3357 : row3357.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row3358 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(741301/1000000), (6754197/5000000), (3852449/2000000)⟩],
    .empty⟩

theorem checked3358 : row3358.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row3359 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3619791/5000000), (1646389/1250000), (2356417/1250000)⟩],
    .empty⟩

theorem checked3359 : row3359.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed239 : SignedCertificate Seed.band07.val.rho
    (Seed.band07.val.signs[15]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3346, checked3346⟩
  | ⟨1, _⟩ => ⟨row3347, checked3347⟩
  | ⟨2, _⟩ => ⟨row3348, checked3348⟩
  | ⟨3, _⟩ => ⟨row3349, checked3349⟩
  | ⟨4, _⟩ => ⟨row3350, checked3350⟩
  | ⟨5, _⟩ => ⟨row3351, checked3351⟩
  | ⟨6, _⟩ => ⟨row3352, checked3352⟩
  | ⟨7, _⟩ => ⟨row3353, checked3353⟩
  | ⟨8, _⟩ => ⟨row3354, checked3354⟩
  | ⟨9, _⟩ => ⟨row3355, checked3355⟩
  | ⟨10, _⟩ => ⟨row3356, checked3356⟩
  | ⟨11, _⟩ => ⟨row3357, checked3357⟩
  | ⟨12, _⟩ => ⟨row3358, checked3358⟩
  | ⟨13, _⟩ => ⟨row3359, checked3359⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
