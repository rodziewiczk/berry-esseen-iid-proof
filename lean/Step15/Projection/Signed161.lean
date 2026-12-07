module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7574759/5000000), (16126233/10000000), (3343723/1000000)⟩],
    .empty⟩

theorem checked2254 : row2254.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row2255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1512801/1000000), (16090233/10000000), (16649321/5000000)⟩],
    .empty⟩

theorem checked2255 : row2255.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row2256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3776169/2500000), (7993493/5000000), (33157629/10000000)⟩],
    .empty⟩

theorem checked2256 : row2256.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row2257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7516779/5000000), (15829021/10000000), (8245391/2500000)⟩],
    .empty⟩

theorem checked2257 : row2257.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row2258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15006633/10000000), (15710141/10000000), (2052243/625000)⟩],
    .empty⟩

theorem checked2258 : row2258.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row2259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14949317/10000000), (3891817/2500000), (6533523/2000000)⟩],
    .empty⟩

theorem checked2259 : row2259.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row2260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14918883/10000000), (193109/125000), (32517421/10000000)⟩],
    .empty⟩

theorem checked2260 : row2260.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row2261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14858379/10000000), (7653261/5000000), (8086237/2500000)⟩],
    .empty⟩

theorem checked2261 : row2261.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row2262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7412263/5000000), (7594177/5000000), (16095199/5000000)⟩],
    .empty⟩

theorem checked2262 : row2262.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row2263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3686301/2500000), (15033711/10000000), (32002761/10000000)⟩],
    .empty⟩

theorem checked2263 : row2263.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row2264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14708027/10000000), (2983201/2000000), (31844027/10000000)⟩],
    .empty⟩

theorem checked2264 : row2264.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row2265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14637229/10000000), (7387653/5000000), (7913849/2500000)⟩],
    .empty⟩

theorem checked2265 : row2265.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row2266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1812293/1250000), (7329037/5000000), (31298803/10000000)⟩],
    .empty⟩

theorem checked2266 : row2266.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row2267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(71581/50000), (14506221/10000000), (30909341/10000000)⟩],
    .empty⟩

theorem checked2267 : row2267.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed161 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2254, checked2254⟩
  | ⟨1, _⟩ => ⟨row2255, checked2255⟩
  | ⟨2, _⟩ => ⟨row2256, checked2256⟩
  | ⟨3, _⟩ => ⟨row2257, checked2257⟩
  | ⟨4, _⟩ => ⟨row2258, checked2258⟩
  | ⟨5, _⟩ => ⟨row2259, checked2259⟩
  | ⟨6, _⟩ => ⟨row2260, checked2260⟩
  | ⟨7, _⟩ => ⟨row2261, checked2261⟩
  | ⟨8, _⟩ => ⟨row2262, checked2262⟩
  | ⟨9, _⟩ => ⟨row2263, checked2263⟩
  | ⟨10, _⟩ => ⟨row2264, checked2264⟩
  | ⟨11, _⟩ => ⟨row2265, checked2265⟩
  | ⟨12, _⟩ => ⟨row2266, checked2266⟩
  | ⟨13, _⟩ => ⟨row2267, checked2267⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
