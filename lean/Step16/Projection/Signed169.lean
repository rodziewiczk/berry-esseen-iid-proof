module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2366 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1733287/2000000), (17418979/10000000), (23248119/10000000)⟩],
    .empty⟩

theorem checked2366 : row2366.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row2367 : ProjectionRecord :=
  ⟨.defect,
    [⟨(544479/625000), (17116329/10000000), (5805111/2500000)⟩],
    .empty⟩

theorem checked2367 : row2367.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row2368 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2186979/2500000), (16756367/10000000), (23169701/10000000)⟩],
    .empty⟩

theorem checked2368 : row2368.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row2369 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4374231/5000000), (4092101/2500000), (5768273/2500000)⟩],
    .empty⟩

theorem checked2369 : row2369.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row2370 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2191571/2500000), (16006951/10000000), (22978661/10000000)⟩],
    .empty⟩

theorem checked2370 : row2370.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row2371 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4365347/5000000), (15600287/10000000), (11412401/5000000)⟩],
    .empty⟩

theorem checked2371 : row2371.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row2372 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8729809/10000000), (3047717/2000000), (2836209/1250000)⟩],
    .empty⟩

theorem checked2372 : row2372.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row2373 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4346767/5000000), (14850641/10000000), (11256271/5000000)⟩],
    .empty⟩

theorem checked2373 : row2373.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row2374 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4324121/5000000), (14463569/10000000), (5579277/2500000)⟩],
    .empty⟩

theorem checked2374 : row2374.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row2375 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1072199/1250000), (879687/625000), (11044917/5000000)⟩],
    .empty⟩

theorem checked2375 : row2375.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row2376 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8514639/10000000), (171309/125000), (10929873/5000000)⟩],
    .empty⟩

theorem checked2376 : row2376.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row2377 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2117051/2500000), (6680231/5000000), (2163477/1000000)⟩],
    .empty⟩

theorem checked2377 : row2377.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row2378 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8348111/10000000), (3238407/2500000), (21337939/10000000)⟩],
    .empty⟩

theorem checked2378 : row2378.check Seed.band05.val.rho (Seed.band05.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row2379 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2032789/2500000), (6294159/5000000), (2074461/1000000)⟩],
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

end Sharp.Step16.Projection
