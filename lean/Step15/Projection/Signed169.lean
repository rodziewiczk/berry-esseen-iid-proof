module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1884081/2000000), (8791451/5000000), (23396013/10000000)⟩],
    .empty⟩

theorem checked2366 : row2366.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row2367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4734423/5000000), (4319879/2500000), (2920857/1250000)⟩],
    .empty⟩

theorem checked2367 : row2367.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row2368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(95077/100000), (8459477/5000000), (5828679/2500000)⟩],
    .empty⟩

theorem checked2368 : row2368.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row2369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(118827/125000), (8264273/5000000), (11607557/5000000)⟩],
    .empty⟩

theorem checked2369 : row2369.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row2370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(381013/400000), (2020813/1250000), (1155973/500000)⟩],
    .empty⟩

theorem checked2370 : row2370.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row2371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1896877/2000000), (3151369/2000000), (4592453/2000000)⟩],
    .empty⟩

theorem checked2371 : row2371.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row2372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9483553/10000000), (3078911/2000000), (11413037/5000000)⟩],
    .empty⟩

theorem checked2372 : row2372.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row2373 : ProjectionRecord :=
  ⟨.defect,
    [⟨(590169/625000), (15004213/10000000), (2830793/1250000)⟩],
    .empty⟩

theorem checked2373 : row2373.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row2374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4696117/5000000), (7307377/5000000), (22448409/10000000)⟩],
    .empty⟩

theorem checked2374 : row2374.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row2375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(291057/312500), (444297/312500), (11109069/5000000)⟩],
    .empty⟩

theorem checked2375 : row2375.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row2376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9244507/10000000), (3461231/2500000), (21985731/10000000)⟩,
     ⟨(1513783/2500000), (4345467/5000000), (1631933/1250000)⟩],
    .empty⟩

theorem checked2376 : row2376.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row2377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4597473/5000000), (13500033/10000000), (21760049/10000000)⟩,
     ⟨(1502303/2500000), (8460643/10000000), (12896633/10000000)⟩],
    .empty⟩

theorem checked2377 : row2377.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row2378 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4530797/5000000), (13088531/10000000), (21458907/10000000)⟩],
    .empty⟩

theorem checked2378 : row2378.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row2379 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4413829/5000000), (12720901/10000000), (521609/250000)⟩],
    .empty⟩

theorem checked2379 : row2379.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed169 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2366, checked2366⟩
  | ⟨1, _⟩ => ⟨row2367, checked2367⟩
  | ⟨2, _⟩ => ⟨row2368, checked2368⟩
  | ⟨3, _⟩ => ⟨row2369, checked2369⟩
  | ⟨4, _⟩ => ⟨row2370, checked2370⟩
  | ⟨5, _⟩ => ⟨row2371, checked2371⟩
  | ⟨6, _⟩ => ⟨row2372, checked2372⟩
  | ⟨7, _⟩ => ⟨row2373, checked2373⟩
  | ⟨8, _⟩ => ⟨row2374, checked2374⟩
  | ⟨9, _⟩ => ⟨row2375, checked2375⟩
  | ⟨10, _⟩ => ⟨row2376, checked2376⟩
  | ⟨11, _⟩ => ⟨row2377, checked2377⟩
  | ⟨12, _⟩ => ⟨row2378, checked2378⟩
  | ⟨13, _⟩ => ⟨row2379, checked2379⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
