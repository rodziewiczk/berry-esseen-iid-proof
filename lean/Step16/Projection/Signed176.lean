module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5286393/10000000), (16634539/10000000), (14678771/10000000)⟩],
    .empty⟩

theorem checked2464 : row2464.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5278439/10000000), (8234383/5000000), (14917869/10000000)⟩],
    .empty⟩

theorem checked2465 : row2465.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5215771/10000000), (322521/200000), (15129707/10000000)⟩],
    .empty⟩

theorem checked2466 : row2466.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1024967/2000000), (15750509/10000000), (1528539/1000000)⟩],
    .empty⟩

theorem checked2467 : row2467.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1258007/2500000), (1921363/1250000), (15414781/10000000)⟩],
    .empty⟩

theorem checked2468 : row2468.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2557353/5000000), (15035881/10000000), (3891403/2500000)⟩],
    .empty⟩

theorem checked2469 : row2469.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5164341/10000000), (1833347/1250000), (15652601/10000000)⟩],
    .empty⟩

theorem checked2470 : row2470.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(263203/500000), (7220901/5000000), (3969497/2500000)⟩],
    .empty⟩

theorem checked2471 : row2471.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(268213/500000), (14253167/10000000), (1613821/1000000)⟩],
    .empty⟩

theorem checked2472 : row2472.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5458243/10000000), (219569/156250), (16375151/10000000)⟩],
    .empty⟩

theorem checked2473 : row2473.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(693181/1250000), (6920009/5000000), (518389/312500)⟩],
    .empty⟩

theorem checked2474 : row2474.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(281269/500000), (1702059/1250000), (16777803/10000000)⟩,
     ⟨(626201/2000000), (6885027/10000000), (899027/1000000)⟩],
    .empty⟩

theorem checked2475 : row2475.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2476 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5653541/10000000), (533317/400000), (3379717/2000000)⟩],
    .empty⟩

theorem checked2476 : row2476.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2477 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2834329/5000000), (6544261/5000000), (4224497/2500000)⟩],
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

end Sharp.Step16.Projection
