module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2436 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2559473/5000000), (130516/78125), (4176161/2500000)⟩],
    .empty⟩

theorem checked2436 : row2436.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row2437 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5162599/10000000), (257003/156250), (16860759/10000000)⟩],
    .empty⟩

theorem checked2437 : row2437.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row2438 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2629899/5000000), (322101/200000), (17033021/10000000)⟩],
    .empty⟩

theorem checked2438 : row2438.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row2439 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2655943/5000000), (7856519/5000000), (4283067/2500000)⟩],
    .empty⟩

theorem checked2439 : row2439.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row2440 : ProjectionRecord :=
  ⟨.defect,
    [⟨(267869/500000), (61273/40000), (17204179/10000000)⟩],
    .empty⟩

theorem checked2440 : row2440.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row2441 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5395763/10000000), (14921113/10000000), (17249349/10000000)⟩],
    .empty⟩

theorem checked2441 : row2441.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row2442 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5426609/10000000), (14522059/10000000), (269819/156250)⟩],
    .empty⟩

theorem checked2442 : row2442.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row2443 : ProjectionRecord :=
  ⟨.defect,
    [⟨(217983/400000), (7060761/5000000), (17262047/10000000)⟩],
    .empty⟩

theorem checked2443 : row2443.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row2444 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1092879/2000000), (13719943/10000000), (2153867/1250000)⟩],
    .empty⟩

theorem checked2444 : row2444.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row2445 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2727959/5000000), (6655189/5000000), (17160731/10000000)⟩],
    .empty⟩

theorem checked2445 : row2445.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row2446 : ProjectionRecord :=
  ⟨.defect,
    [⟨(345421/625000), (2620341/2000000), (1082949/625000)⟩],
    .empty⟩

theorem checked2446 : row2446.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row2447 : ProjectionRecord :=
  ⟨.defect,
    [⟨(695899/1250000), (12859293/10000000), (4361931/2500000)⟩],
    .empty⟩

theorem checked2447 : row2447.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2811221/5000000), (1263407/1000000), (17567901/10000000)⟩],
    .empty⟩

theorem checked2448 : row2448.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2449 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2792357/5000000), (12373991/10000000), (4364443/2500000)⟩],
    .empty⟩

theorem checked2449 : row2449.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed174 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2436, checked2436⟩
  | ⟨1, _⟩ => ⟨row2437, checked2437⟩
  | ⟨2, _⟩ => ⟨row2438, checked2438⟩
  | ⟨3, _⟩ => ⟨row2439, checked2439⟩
  | ⟨4, _⟩ => ⟨row2440, checked2440⟩
  | ⟨5, _⟩ => ⟨row2441, checked2441⟩
  | ⟨6, _⟩ => ⟨row2442, checked2442⟩
  | ⟨7, _⟩ => ⟨row2443, checked2443⟩
  | ⟨8, _⟩ => ⟨row2444, checked2444⟩
  | ⟨9, _⟩ => ⟨row2445, checked2445⟩
  | ⟨10, _⟩ => ⟨row2446, checked2446⟩
  | ⟨11, _⟩ => ⟨row2447, checked2447⟩
  | ⟨12, _⟩ => ⟨row2448, checked2448⟩
  | ⟨13, _⟩ => ⟨row2449, checked2449⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
