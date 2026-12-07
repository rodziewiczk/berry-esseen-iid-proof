module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2324 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4975761/5000000), (2146739/1250000), (13533001/5000000)⟩],
    .empty⟩

theorem checked2324 : row2324.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row2325 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2485419/2500000), (3379331/2000000), (2691781/1000000)⟩],
    .empty⟩

theorem checked2325 : row2325.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row2326 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9947857/10000000), (8296873/5000000), (26775229/10000000)⟩],
    .empty⟩

theorem checked2326 : row2326.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row2327 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2476919/2500000), (8124697/5000000), (415363/156250)⟩],
    .empty⟩

theorem checked2327 : row2327.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row2328 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9899439/10000000), (7973481/5000000), (3301461/1250000)⟩],
    .empty⟩

theorem checked2328 : row2328.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row2329 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2465307/2500000), (15620797/10000000), (26206263/10000000)⟩],
    .empty⟩

theorem checked2329 : row2329.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row2330 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1963241/2000000), (955973/625000), (2598781/1000000)⟩],
    .empty⟩

theorem checked2330 : row2330.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row2331 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9749699/10000000), (299193/200000), (12871943/5000000)⟩],
    .empty⟩

theorem checked2331 : row2331.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row2332 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2422849/2500000), (2929821/2000000), (25500717/10000000)⟩],
    .empty⟩

theorem checked2332 : row2332.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row2333 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9613143/10000000), (3581491/2500000), (12617033/5000000)⟩],
    .empty⟩

theorem checked2333 : row2333.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row2334 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2390987/2500000), (14039841/10000000), (195209/78125)⟩],
    .empty⟩

theorem checked2334 : row2334.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row2335 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9465009/10000000), (13711021/10000000), (2469067/1000000)⟩],
    .empty⟩

theorem checked2335 : row2335.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row2336 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4683917/5000000), (6696731/5000000), (12193891/5000000)⟩],
    .empty⟩

theorem checked2336 : row2336.check Seed.band05.val.rho (Seed.band05.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row2337 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2279593/2500000), (13090047/10000000), (5923553/2500000)⟩],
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

end Sharp.Seventeen.Projection
