module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10717399/10000000), (17310719/10000000), (1699371/625000)⟩],
    .empty⟩

theorem checked2324 : row2324.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row2325 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10709197/10000000), (17026877/10000000), (13524349/5000000)⟩],
    .empty⟩

theorem checked2325 : row2325.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row2326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10720081/10000000), (3344697/2000000), (26914937/10000000)⟩],
    .empty⟩

theorem checked2326 : row2326.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row2327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5339723/5000000), (3275309/2000000), (26730397/10000000)⟩],
    .empty⟩

theorem checked2327 : row2327.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row2328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1334433/1250000), (16073651/10000000), (3321073/1250000)⟩],
    .empty⟩

theorem checked2328 : row2328.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row2329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1063807/1000000), (3149099/2000000), (5274401/2000000)⟩],
    .empty⟩

theorem checked2329 : row2329.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row2330 : ProjectionRecord :=
  ⟨.defect,
    [⟨(264841/250000), (240911/156250), (1046513/400000)⟩],
    .empty⟩

theorem checked2330 : row2330.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row2331 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5262909/5000000), (7538019/5000000), (12964033/5000000)⟩],
    .empty⟩

theorem checked2331 : row2331.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row2332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5246473/5000000), (2957353/2000000), (12857757/5000000)⟩],
    .empty⟩

theorem checked2332 : row2332.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row2333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10427813/10000000), (3618809/2500000), (25470777/10000000)⟩],
    .empty⟩

theorem checked2333 : row2333.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row2334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10340991/10000000), (3537679/2500000), (196897/78125)⟩],
    .empty⟩

theorem checked2334 : row2334.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row2335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5131461/5000000), (553677/400000), (24936503/10000000)⟩],
    .empty⟩

theorem checked2335 : row2335.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row2336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10178643/10000000), (845921/625000), (493199/200000)⟩],
    .empty⟩

theorem checked2336 : row2336.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row2337 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9903843/10000000), (1652039/1250000), (1498259/625000)⟩],
    .empty⟩

theorem checked2337 : row2337.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed166 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2324, checked2324⟩
  | ⟨1, _⟩ => ⟨row2325, checked2325⟩
  | ⟨2, _⟩ => ⟨row2326, checked2326⟩
  | ⟨3, _⟩ => ⟨row2327, checked2327⟩
  | ⟨4, _⟩ => ⟨row2328, checked2328⟩
  | ⟨5, _⟩ => ⟨row2329, checked2329⟩
  | ⟨6, _⟩ => ⟨row2330, checked2330⟩
  | ⟨7, _⟩ => ⟨row2331, checked2331⟩
  | ⟨8, _⟩ => ⟨row2332, checked2332⟩
  | ⟨9, _⟩ => ⟨row2333, checked2333⟩
  | ⟨10, _⟩ => ⟨row2334, checked2334⟩
  | ⟨11, _⟩ => ⟨row2335, checked2335⟩
  | ⟨12, _⟩ => ⟨row2336, checked2336⟩
  | ⟨13, _⟩ => ⟨row2337, checked2337⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
