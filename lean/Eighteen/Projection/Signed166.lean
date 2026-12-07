module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1859037/2000000), (8531669/5000000), (13485311/5000000)⟩],
    .empty⟩

theorem checked2324 : row2324.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row2325 : ProjectionRecord :=
  ⟨.defect,
    [⟨(232177/250000), (3357599/2000000), (26824289/10000000)⟩],
    .empty⟩

theorem checked2325 : row2325.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row2326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9292763/10000000), (16485593/10000000), (3335293/1250000)⟩],
    .empty⟩

theorem checked2326 : row2326.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row2327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9256583/10000000), (126122/78125), (6623143/2500000)⟩],
    .empty⟩

theorem checked2327 : row2327.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row2328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(924867/1000000), (7920847/5000000), (26321591/10000000)⟩],
    .empty⟩

theorem checked2328 : row2328.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row2329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1842757/2000000), (15517363/10000000), (26117833/10000000)⟩],
    .empty⟩

theorem checked2329 : row2329.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row2330 : ProjectionRecord :=
  ⟨.defect,
    [⟨(573279/625000), (3038791/2000000), (25900997/10000000)⟩],
    .empty⟩

theorem checked2330 : row2330.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row2331 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9111457/10000000), (371607/250000), (1282957/500000)⟩],
    .empty⟩

theorem checked2331 : row2331.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row2332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9057591/10000000), (7277731/5000000), (25417493/10000000)⟩],
    .empty⟩

theorem checked2332 : row2332.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row2333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1797103/2000000), (14234631/10000000), (1572053/625000)⟩],
    .empty⟩

theorem checked2333 : row2333.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row2334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8939007/10000000), (13949021/10000000), (12452957/5000000)⟩],
    .empty⟩

theorem checked2334 : row2334.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row2335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(884801/1000000), (136231/100000), (384567/156250)⟩],
    .empty⟩

theorem checked2335 : row2335.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row2336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8758091/10000000), (13307859/10000000), (4862261/2000000)⟩],
    .empty⟩

theorem checked2336 : row2336.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row2337 : ProjectionRecord :=
  ⟨.defect,
    [⟨(170479/200000), (1625767/1250000), (23618473/10000000)⟩],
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

end Sharp.Eighteen.Projection
