module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2430359/5000000), (128901/78125), (14536413/10000000)⟩],
    .empty⟩

theorem checked2464 : row2464.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2425813/5000000), (8166321/5000000), (14775969/10000000)⟩],
    .empty⟩

theorem checked2465 : row2465.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4791139/10000000), (7994161/5000000), (7494103/5000000)⟩],
    .empty⟩

theorem checked2466 : row2466.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1176433/2500000), (15612733/10000000), (189323/125000)⟩],
    .empty⟩

theorem checked2467 : row2467.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1154647/2500000), (15233041/10000000), (15277087/10000000)⟩],
    .empty⟩

theorem checked2468 : row2468.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4695291/10000000), (14895767/10000000), (3856891/2500000)⟩],
    .empty⟩

theorem checked2469 : row2469.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(118549/250000), (2905319/2000000), (15516277/10000000)⟩],
    .empty⟩

theorem checked2470 : row2470.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1208877/2500000), (2860259/2000000), (787153/500000)⟩],
    .empty⟩

theorem checked2471 : row2471.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1232383/2500000), (14112033/10000000), (8002173/5000000)⟩],
    .empty⟩

theorem checked2472 : row2472.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5017719/10000000), (2782129/2000000), (3248453/2000000)⟩],
    .empty⟩

theorem checked2473 : row2473.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(254977/500000), (13697601/10000000), (3291291/2000000)⟩],
    .empty⟩

theorem checked2474 : row2474.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5174533/10000000), (105261/78125), (8323309/5000000)⟩],
    .empty⟩

theorem checked2475 : row2475.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2476 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1300791/2500000), (6595677/5000000), (8385077/5000000)⟩],
    .empty⟩

theorem checked2476 : row2476.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2477 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5217273/10000000), (3237481/2500000), (16769661/10000000)⟩],
    .empty⟩

theorem checked2477 : row2477.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed176 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2464, checked2464⟩
  | ⟨1, _⟩ => ⟨row2465, checked2465⟩
  | ⟨2, _⟩ => ⟨row2466, checked2466⟩
  | ⟨3, _⟩ => ⟨row2467, checked2467⟩
  | ⟨4, _⟩ => ⟨row2468, checked2468⟩
  | ⟨5, _⟩ => ⟨row2469, checked2469⟩
  | ⟨6, _⟩ => ⟨row2470, checked2470⟩
  | ⟨7, _⟩ => ⟨row2471, checked2471⟩
  | ⟨8, _⟩ => ⟨row2472, checked2472⟩
  | ⟨9, _⟩ => ⟨row2473, checked2473⟩
  | ⟨10, _⟩ => ⟨row2474, checked2474⟩
  | ⟨11, _⟩ => ⟨row2475, checked2475⟩
  | ⟨12, _⟩ => ⟨row2476, checked2476⟩
  | ⟨13, _⟩ => ⟨row2477, checked2477⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
