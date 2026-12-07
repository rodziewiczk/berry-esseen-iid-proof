module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2436 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1185371/2500000), (8294843/5000000), (16588279/10000000)⟩],
    .empty⟩

theorem checked2436 : row2436.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row2437 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4783757/10000000), (16332293/10000000), (16746053/10000000)⟩],
    .empty⟩

theorem checked2437 : row2437.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row2438 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4873607/10000000), (7993647/5000000), (8458997/5000000)⟩],
    .empty⟩

theorem checked2438 : row2438.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row2439 : ProjectionRecord :=
  ⟨.defect,
    [⟨(492277/1000000), (15595331/10000000), (2723/1600)⟩],
    .empty⟩

theorem checked2439 : row2439.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row2440 : ProjectionRecord :=
  ⟨.defect,
    [⟨(496571/1000000), (15200567/10000000), (3418417/2000000)⟩],
    .empty⟩

theorem checked2440 : row2440.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row2441 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5001943/10000000), (7401717/5000000), (17138591/10000000)⟩],
    .empty⟩

theorem checked2441 : row2441.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row2442 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2515533/5000000), (14404367/10000000), (4289727/2500000)⟩],
    .empty⟩

theorem checked2442 : row2442.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row2443 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2526379/5000000), (3500951/2500000), (3430741/2000000)⟩],
    .empty⟩

theorem checked2443 : row2443.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row2444 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5066769/10000000), (13602187/10000000), (4280919/2500000)⟩],
    .empty⟩

theorem checked2444 : row2444.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row2445 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1012113/2000000), (2639671/2000000), (17056329/10000000)⟩],
    .empty⟩

theorem checked2445 : row2445.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row2446 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5127233/10000000), (6495037/5000000), (4305831/2500000)⟩],
    .empty⟩

theorem checked2446 : row2446.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row2447 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2583283/5000000), (1593577/1250000), (3469121/2000000)⟩],
    .empty⟩

theorem checked2447 : row2447.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2448 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8154/15625), (12523023/10000000), (17466187/10000000)⟩],
    .empty⟩

theorem checked2448 : row2448.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2449 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5184167/10000000), (12263939/10000000), (8678563/5000000)⟩],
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

end Sharp.Eighteen.Projection
