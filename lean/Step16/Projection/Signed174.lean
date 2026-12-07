module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2436 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5565327/10000000), (8422541/5000000), (16843683/10000000)⟩],
    .empty⟩

theorem checked2436 : row2436.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row2437 : ProjectionRecord :=
  ⟨.defect,
    [⟨(701297/1250000), (16586673/10000000), (4249459/2500000)⟩],
    .empty⟩

theorem checked2437 : row2437.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row2438 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1429047/2500000), (3249121/2000000), (17170369/10000000)⟩],
    .empty⟩

theorem checked2438 : row2438.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row2439 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5771573/10000000), (15853529/10000000), (8633917/5000000)⟩],
    .empty⟩

theorem checked2439 : row2439.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row2440 : ProjectionRecord :=
  ⟨.defect,
    [⟨(727493/1250000), (966169/625000), (3467613/2000000)⟩],
    .empty⟩

theorem checked2440 : row2440.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row2441 : ProjectionRecord :=
  ⟨.defect,
    [⟨(23443/40000), (3012311/2000000), (8690829/5000000)⟩],
    .empty⟩

theorem checked2441 : row2441.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row2442 : ProjectionRecord :=
  ⟨.defect,
    [⟨(184173/312500), (1466251/1000000), (17399249/10000000)⟩],
    .empty⟩

theorem checked2442 : row2442.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row2443 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1183587/2000000), (7131/5000), (17391507/10000000)⟩],
    .empty⟩

theorem checked2443 : row2443.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row2444 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2966831/5000000), (693023/500000), (17359121/10000000)⟩],
    .empty⟩

theorem checked2444 : row2444.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row2445 : ProjectionRecord :=
  ⟨.defect,
    [⟨(46268/78125), (13448603/10000000), (17285631/10000000)⟩],
    .empty⟩

theorem checked2445 : row2445.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row2446 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5997823/10000000), (6617551/5000000), (8725719/5000000)⟩],
    .empty⟩

theorem checked2446 : row2446.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row2447 : ProjectionRecord :=
  ⟨.defect,
    [⟨(60393/100000), (12991593/10000000), (2196243/1250000)⟩],
    .empty⟩

theorem checked2447 : row2447.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row2448 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(19057/31250), (12766801/10000000), (8844819/5000000)⟩],
    .empty⟩

theorem checked2448 : row2448.check Seed.band05.val.rho (Seed.band05.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row2449 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3028249/5000000), (6252789/5000000), (1757827/1000000)⟩],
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

end Sharp.Step16.Projection
