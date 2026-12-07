module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2492 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3312643/5000000), (1761161/1000000), (6992253/5000000)⟩],
    .empty⟩

theorem checked2492 : row2492.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2493 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6650757/10000000), (8752287/5000000), (14254797/10000000)⟩],
    .empty⟩

theorem checked2493 : row2493.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2494 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6583399/10000000), (17177083/10000000), (14483377/10000000)⟩],
    .empty⟩

theorem checked2494 : row2494.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2495 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6485291/10000000), (16822477/10000000), (3664927/2500000)⟩],
    .empty⟩

theorem checked2495 : row2495.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2496 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6474241/10000000), (16611571/10000000), (3738021/2500000)⟩],
    .empty⟩

theorem checked2496 : row2496.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2497 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1623761/2500000), (16512599/10000000), (3067611/2000000)⟩,
     ⟨(1945179/5000000), (227507/250000), (2280297/2500000)⟩],
    .empty⟩

theorem checked2497 : row2497.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2498 : ProjectionRecord :=
  ⟨.defect,
    [⟨(807719/1250000), (1022177/625000), (7828647/5000000)⟩,
     ⟨(795231/2000000), (446613/500000), (73503/78125)⟩],
    .empty⟩

theorem checked2498 : row2498.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2499 : ProjectionRecord :=
  ⟨.defect,
    [⟨(160621/250000), (16184501/10000000), (7978583/5000000)⟩,
     ⟨(50617/125000), (87599/100000), (4785743/5000000)⟩],
    .empty⟩

theorem checked2499 : row2499.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2500 : ProjectionRecord :=
  ⟨.defect,
    [⟨(64659/100000), (16030221/10000000), (16265177/10000000)⟩,
     ⟨(4126331/10000000), (8596619/10000000), (9746537/10000000)⟩],
    .empty⟩

theorem checked2500 : row2500.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2501 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6570119/10000000), (3958961/2500000), (8262159/5000000)⟩,
     ⟨(4187593/10000000), (8439639/10000000), (2464487/2500000)⟩],
    .empty⟩

theorem checked2501 : row2501.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2502 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6668781/10000000), (15629943/10000000), (16762499/10000000)⟩,
     ⟨(4225957/10000000), (2069729/2500000), (4940817/5000000)⟩],
    .empty⟩

theorem checked2502 : row2502.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2503 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3380639/5000000), (7706457/5000000), (16979321/10000000)⟩,
     ⟨(170411/400000), (8114791/10000000), (1978321/2000000)⟩],
    .empty⟩

theorem checked2503 : row2503.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2504 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1711767/2500000), (3037037/2000000), (17174441/10000000)⟩,
     ⟨(268149/625000), (3973813/5000000), (9887513/10000000)⟩],
    .empty⟩

theorem checked2504 : row2504.check Seed.band05.val.rho (Seed.band05.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2505 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3446309/5000000), (14947213/10000000), (17255889/10000000)⟩,
     ⟨(4259731/10000000), (7773043/10000000), (9657203/10000000)⟩],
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

end Sharp.Step15.Projection
