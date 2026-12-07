module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2254 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13087683/10000000), (1588027/1000000), (33226897/10000000)⟩],
    .empty⟩

theorem checked2254 : row2254.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row2255 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2613679/2000000), (1584633/1000000), (16544373/5000000)⟩],
    .empty⟩

theorem checked2255 : row2255.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row2256 : ProjectionRecord :=
  ⟨.defect,
    [⟨(815469/625000), (1968403/1250000), (16474079/5000000)⟩],
    .empty⟩

theorem checked2256 : row2256.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row2257 : ProjectionRecord :=
  ⟨.defect,
    [⟨(811843/625000), (15594351/10000000), (32776283/10000000)⟩],
    .empty⟩

theorem checked2257 : row2257.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row2258 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2593089/2000000), (15476207/10000000), (8157751/2500000)⟩],
    .empty⟩

theorem checked2258 : row2258.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row2259 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12918033/10000000), (958567/625000), (16232857/5000000)⟩],
    .empty⟩

theorem checked2259 : row2259.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row2260 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12890913/10000000), (760963/500000), (8078973/2500000)⟩],
    .empty⟩

theorem checked2260 : row2260.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row2261 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12840667/10000000), (15080759/10000000), (4018293/1250000)⟩],
    .empty⟩

theorem checked2261 : row2261.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row2262 : ProjectionRecord :=
  ⟨.defect,
    [⟨(256211/200000), (116901/78125), (31992143/10000000)⟩],
    .empty⟩

theorem checked2262 : row2262.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row2263 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6372641/5000000), (1481371/1000000), (3976071/1250000)⟩],
    .empty⟩

theorem checked2263 : row2263.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row2264 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3178063/2500000), (7348369/5000000), (31650159/10000000)⟩],
    .empty⟩

theorem checked2264 : row2264.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row2265 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12652897/10000000), (14559657/10000000), (31464321/10000000)⟩],
    .empty⟩

theorem checked2265 : row2265.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row2266 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12530399/10000000), (14443161/10000000), (7776861/2500000)⟩],
    .empty⟩

theorem checked2266 : row2266.check Seed.band05.val.rho (Seed.band05.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row2267 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12374669/10000000), (7148149/5000000), (7680351/2500000)⟩],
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

end Sharp.Seventeen.Projection
