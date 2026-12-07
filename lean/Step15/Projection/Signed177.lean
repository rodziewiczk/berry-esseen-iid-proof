module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2478 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3128859/5000000), (8654807/5000000), (2892143/2000000)⟩],
    .empty⟩

theorem checked2478 : row2478.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2479 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3127319/5000000), (17155141/10000000), (1838043/1250000)⟩],
    .empty⟩

theorem checked2479 : row2479.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2480 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6155893/10000000), (8392477/5000000), (14892527/10000000)⟩],
    .empty⟩

theorem checked2480 : row2480.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2481 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1521207/2500000), (16439659/10000000), (7543107/5000000)⟩],
    .empty⟩

theorem checked2481 : row2481.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2482 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5981767/10000000), (3212423/2000000), (15225123/10000000)⟩],
    .empty⟩

theorem checked2482 : row2482.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2483 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1191971/2000000), (15770801/10000000), (15419441/10000000)⟩],
    .empty⟩

theorem checked2483 : row2483.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2484 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2970913/5000000), (780297/500000), (983127/625000)⟩],
    .empty⟩

theorem checked2484 : row2484.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2485 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1513789/2500000), (15428483/10000000), (16019781/10000000)⟩],
    .empty⟩

theorem checked2485 : row2485.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2486 : ProjectionRecord :=
  ⟨.defect,
    [⟨(770421/1250000), (3047757/2000000), (3257627/2000000)⟩,
     ⟨(3719513/10000000), (4028783/5000000), (9430623/10000000)⟩],
    .empty⟩

theorem checked2486 : row2486.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2487 : ProjectionRecord :=
  ⟨.defect,
    [⟨(39161/62500), (7518617/5000000), (4133653/2500000)⟩,
     ⟨(3767957/10000000), (7898079/10000000), (474909/500000)⟩],
    .empty⟩

theorem checked2487 : row2487.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2488 : ProjectionRecord :=
  ⟨.defect,
    [⟨(63617/100000), (2964849/2000000), (41897/25000)⟩,
     ⟨(951037/2500000), (7735161/10000000), (95189/100000)⟩],
    .empty⟩

theorem checked2488 : row2488.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2489 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6450621/10000000), (7300133/5000000), (530011/312500)⟩,
     ⟨(3836117/10000000), (1513839/2000000), (9525057/10000000)⟩],
    .empty⟩

theorem checked2489 : row2489.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2490 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3266013/5000000), (14365777/10000000), (17138979/10000000)⟩,
     ⟨(1931853/5000000), (3700293/5000000), (9516313/10000000)⟩],
    .empty⟩

theorem checked2490 : row2490.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2491 : ProjectionRecord :=
  ⟨.defect,
    [⟨(410279/625000), (882581/625000), (3436539/2000000)⟩,
     ⟨(1925623/5000000), (7224181/10000000), (2339261/2500000)⟩],
    .empty⟩

theorem checked2491 : row2491.check Seed.band05.val.rho (Seed.band05.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed177 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2478, checked2478⟩
  | ⟨1, _⟩ => ⟨row2479, checked2479⟩
  | ⟨2, _⟩ => ⟨row2480, checked2480⟩
  | ⟨3, _⟩ => ⟨row2481, checked2481⟩
  | ⟨4, _⟩ => ⟨row2482, checked2482⟩
  | ⟨5, _⟩ => ⟨row2483, checked2483⟩
  | ⟨6, _⟩ => ⟨row2484, checked2484⟩
  | ⟨7, _⟩ => ⟨row2485, checked2485⟩
  | ⟨8, _⟩ => ⟨row2486, checked2486⟩
  | ⟨9, _⟩ => ⟨row2487, checked2487⟩
  | ⟨10, _⟩ => ⟨row2488, checked2488⟩
  | ⟨11, _⟩ => ⟨row2489, checked2489⟩
  | ⟨12, _⟩ => ⟨row2490, checked2490⟩
  | ⟨13, _⟩ => ⟨row2491, checked2491⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
