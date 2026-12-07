module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(562633/1250000), (8193121/5000000), (450539/312500)⟩],
    .empty⟩

theorem checked2464 : row2464.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row2465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4491197/10000000), (16218749/10000000), (14657157/10000000)⟩],
    .empty⟩

theorem checked2465 : row2465.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row2466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1108219/2500000), (7936517/5000000), (7434851/5000000)⟩],
    .empty⟩

theorem checked2466 : row2466.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row2467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1088091/2500000), (3874349/2500000), (1502899/1000000)⟩],
    .empty⟩

theorem checked2467 : row2467.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row2468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4270231/10000000), (15117623/10000000), (3790453/2500000)⟩],
    .empty⟩

theorem checked2468 : row2468.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row2469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2170893/5000000), (14778337/10000000), (15311897/10000000)⟩],
    .empty⟩

theorem checked2469 : row2469.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row2470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4385823/10000000), (14409099/10000000), (15402073/10000000)⟩],
    .empty⟩

theorem checked2470 : row2470.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row2471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2236961/5000000), (7091753/5000000), (15630033/10000000)⟩],
    .empty⟩

theorem checked2471 : row2471.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row2472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(570311/1250000), (6996851/5000000), (7946109/5000000)⟩],
    .empty⟩

theorem checked2472 : row2472.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row2473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(290347/625000), (13791761/10000000), (16130963/10000000)⟩],
    .empty⟩

theorem checked2473 : row2473.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row2474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4722617/10000000), (6789079/5000000), (16345907/10000000)⟩],
    .empty⟩

theorem checked2474 : row2474.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row2475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(958649/2000000), (13353407/10000000), (16536753/10000000)⟩],
    .empty⟩

theorem checked2475 : row2475.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row2476 : ProjectionRecord :=
  ⟨.defect,
    [⟨(37672/78125), (13072707/10000000), (3332541/2000000)⟩],
    .empty⟩

theorem checked2476 : row2476.check Seed.band05.val.rho (Seed.band05.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row2477 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4835241/10000000), (6417697/5000000), (2082787/1250000)⟩],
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

end Sharp.Eighteen.Projection
