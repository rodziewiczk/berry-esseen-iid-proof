module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5133533/10000000), (1709537/1000000), (13490363/10000000)⟩],
    .empty⟩

theorem checked2492 : row2492.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5139983/10000000), (1061753/625000), (3436819/2500000)⟩],
    .empty⟩

theorem checked2493 : row2493.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2548423/5000000), (16683821/10000000), (13999419/10000000)⟩],
    .empty⟩

theorem checked2494 : row2494.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5039477/10000000), (1636389/1000000), (1421161/1000000)⟩],
    .empty⟩

theorem checked2495 : row2495.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5028687/10000000), (126241/78125), (3627441/2500000)⟩],
    .empty⟩

theorem checked2496 : row2496.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5007073/10000000), (8010823/5000000), (3714157/2500000)⟩],
    .empty⟩

theorem checked2497 : row2497.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1003407/2000000), (15911167/10000000), (15225497/10000000)⟩],
    .empty⟩

theorem checked2498 : row2498.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2494393/5000000), (15747553/10000000), (15533329/10000000)⟩],
    .empty⟩

theorem checked2499 : row2499.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2503347/5000000), (389279/250000), (15820873/10000000)⟩],
    .empty⟩

theorem checked2500 : row2500.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5114671/10000000), (15406149/10000000), (8055453/5000000)⟩,
     ⟨(3301673/10000000), (8132867/10000000), (9407301/10000000)⟩],
    .empty⟩

theorem checked2501 : row2501.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5197423/10000000), (7602687/5000000), (16356061/10000000)⟩,
     ⟨(3328517/10000000), (1595273/2000000), (941517/1000000)⟩],
    .empty⟩

theorem checked2502 : row2502.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5275069/10000000), (14992967/10000000), (16579473/10000000)⟩,
     ⟨(1675987/5000000), (7816483/10000000), (9408771/10000000)⟩],
    .empty⟩

theorem checked2503 : row2503.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2504 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1069429/2000000), (1846171/1250000), (16780787/10000000)⟩,
     ⟨(1685971/5000000), (1913399/2500000), (469387/500000)⟩],
    .empty⟩

theorem checked2504 : row2504.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2505 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(538423/1000000), (14535051/10000000), (16861643/10000000)⟩],
    .empty⟩

theorem checked2505 : row2505.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed178 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2492, checked2492⟩
  | ⟨1, _⟩ => ⟨row2493, checked2493⟩
  | ⟨2, _⟩ => ⟨row2494, checked2494⟩
  | ⟨3, _⟩ => ⟨row2495, checked2495⟩
  | ⟨4, _⟩ => ⟨row2496, checked2496⟩
  | ⟨5, _⟩ => ⟨row2497, checked2497⟩
  | ⟨6, _⟩ => ⟨row2498, checked2498⟩
  | ⟨7, _⟩ => ⟨row2499, checked2499⟩
  | ⟨8, _⟩ => ⟨row2500, checked2500⟩
  | ⟨9, _⟩ => ⟨row2501, checked2501⟩
  | ⟨10, _⟩ => ⟨row2502, checked2502⟩
  | ⟨11, _⟩ => ⟨row2503, checked2503⟩
  | ⟨12, _⟩ => ⟨row2504, checked2504⟩
  | ⟨13, _⟩ => ⟨row2505, checked2505⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
