module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3346 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1106007/2000000), (8838259/5000000), (4308431/2500000)⟩],
    .empty⟩

theorem checked3346 : row3346.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 0 := by decide +kernel

def row3347 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6909/12500), (17481257/10000000), (17524411/10000000)⟩],
    .empty⟩

theorem checked3347 : row3347.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 1 := by decide +kernel

def row3348 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5604777/10000000), (3405359/2000000), (443549/250000)⟩],
    .empty⟩

theorem checked3348 : row3348.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 2 := by decide +kernel

def row3349 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2858987/5000000), (2074027/1250000), (1794229/1000000)⟩],
    .empty⟩

theorem checked3349 : row3349.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 3 := by decide +kernel

def row3350 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3623/6250), (8061907/5000000), (564793/312500)⟩],
    .empty⟩

theorem checked3350 : row3350.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 4 := by decide +kernel

def row3351 : ProjectionRecord :=
  ⟨.defect,
    [⟨(589029/1000000), (7839317/5000000), (2273743/1250000)⟩],
    .empty⟩

theorem checked3351 : row3351.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 5 := by decide +kernel

def row3352 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5945891/10000000), (379993/250000), (569969/312500)⟩],
    .empty⟩

theorem checked3352 : row3352.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 6 := by decide +kernel

def row3353 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5988777/10000000), (230039/156250), (18249361/10000000)⟩],
    .empty⟩

theorem checked3353 : row3353.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 7 := by decide +kernel

def row3354 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6087129/10000000), (719173/500000), (4597181/2500000)⟩],
    .empty⟩

theorem checked3354 : row3354.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 8 := by decide +kernel

def row3355 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6171451/10000000), (1410389/1000000), (9309827/5000000)⟩],
    .empty⟩

theorem checked3355 : row3355.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 9 := by decide +kernel

def row3356 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3134517/5000000), (13843081/10000000), (94197/50000)⟩],
    .empty⟩

theorem checked3356 : row3356.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 10 := by decide +kernel

def row3357 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1582253/2500000), (2708473/2000000), (9498943/5000000)⟩],
    .empty⟩

theorem checked3357 : row3357.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 11 := by decide +kernel

def row3358 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6399581/10000000), (2650713/2000000), (19142777/10000000)⟩],
    .empty⟩

theorem checked3358 : row3358.check Seed.band07.val.rho (Seed.band07.val.signs[15]'(by decide +kernel)) 12 := by decide +kernel

def row3359 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1576387/2500000), (12922777/10000000), (3778277/2000000)⟩],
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

end Sharp.Eighteen.Projection
