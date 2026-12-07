module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2956699/5000000), (17657113/10000000), (4315257/2500000)⟩],
    .empty⟩

theorem checked3346 : row3346.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row3347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5986977/10000000), (3542813/2000000), (8772739/5000000)⟩],
    .empty⟩

theorem checked3347 : row3347.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row3348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3015123/5000000), (3454509/2000000), (17786961/10000000)⟩],
    .empty⟩

theorem checked3348 : row3348.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row3349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6122081/10000000), (16794817/10000000), (4488849/2500000)⟩],
    .empty⟩

theorem checked3349 : row3349.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row3350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1246197/2000000), (2042559/1250000), (18109257/10000000)⟩],
    .empty⟩

theorem checked3350 : row3350.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row3351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(393799/625000), (7926449/5000000), (3638911/2000000)⟩],
    .empty⟩

theorem checked3351 : row3351.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row3352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6357993/10000000), (7680781/5000000), (1824023/1000000)⟩],
    .empty⟩

theorem checked3352 : row3352.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row3353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1600487/2500000), (14872963/10000000), (4561937/2500000)⟩],
    .empty⟩

theorem checked3353 : row3353.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row3354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3252577/5000000), (2904847/2000000), (9192297/5000000)⟩],
    .empty⟩

theorem checked3354 : row3354.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row3355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(412077/625000), (222449/156250), (18612769/10000000)⟩],
    .empty⟩

theorem checked3355 : row3355.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row3356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(167393/250000), (13963877/10000000), (4707569/2500000)⟩],
    .empty⟩

theorem checked3356 : row3356.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row3357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6755629/10000000), (3413429/2500000), (9492171/5000000)⟩],
    .empty⟩

theorem checked3357 : row3357.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row3358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(170749/250000), (13358869/10000000), (9563981/5000000)⟩],
    .empty⟩

theorem checked3358 : row3358.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row3359 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(266751/400000), (2604517/2000000), (292457/156250)⟩],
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

end Sharp.Seventeen.Projection
