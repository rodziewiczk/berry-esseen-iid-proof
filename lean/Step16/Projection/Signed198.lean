module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3068577/2500000), (9094741/5000000), (29303727/10000000)⟩],
    .empty⟩

theorem checked2772 : row2772.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row2773 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2451819/2000000), (8922951/5000000), (14552477/5000000)⟩],
    .empty⟩

theorem checked2773 : row2773.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row2774 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12230673/10000000), (3493361/2000000), (14443057/5000000)⟩],
    .empty⟩

theorem checked2774 : row2774.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row2775 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3056201/2500000), (17118843/10000000), (28675307/10000000)⟩],
    .empty⟩

theorem checked2775 : row2775.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row2776 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2435893/2000000), (26163/15625), (28425371/10000000)⟩],
    .empty⟩

theorem checked2776 : row2776.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row2777 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12106203/10000000), (8177113/5000000), (14072969/5000000)⟩],
    .empty⟩

theorem checked2777 : row2777.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row2778 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3010557/2500000), (15983131/10000000), (13932919/5000000)⟩],
    .empty⟩

theorem checked2778 : row2778.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row2779 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5984309/5000000), (15613671/10000000), (27571067/10000000)⟩],
    .empty⟩

theorem checked2779 : row2779.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row2780 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5933269/5000000), (3048481/2000000), (27247843/10000000)⟩],
    .empty⟩

theorem checked2780 : row2780.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row2781 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11774387/10000000), (14889573/10000000), (5385103/2000000)⟩],
    .empty⟩

theorem checked2781 : row2781.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row2782 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5814779/5000000), (14499699/10000000), (26557279/10000000)⟩],
    .empty⟩

theorem checked2782 : row2782.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row2783 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1440031/1250000), (3537707/2500000), (26209801/10000000)⟩],
    .empty⟩

theorem checked2783 : row2783.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row2784 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11376951/10000000), (13789611/10000000), (6454641/2500000)⟩],
    .empty⟩

theorem checked2784 : row2784.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row2785 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10992821/10000000), (6704939/5000000), (24952959/10000000)⟩],
    .empty⟩

theorem checked2785 : row2785.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed198 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2772, checked2772⟩
  | ⟨1, _⟩ => ⟨row2773, checked2773⟩
  | ⟨2, _⟩ => ⟨row2774, checked2774⟩
  | ⟨3, _⟩ => ⟨row2775, checked2775⟩
  | ⟨4, _⟩ => ⟨row2776, checked2776⟩
  | ⟨5, _⟩ => ⟨row2777, checked2777⟩
  | ⟨6, _⟩ => ⟨row2778, checked2778⟩
  | ⟨7, _⟩ => ⟨row2779, checked2779⟩
  | ⟨8, _⟩ => ⟨row2780, checked2780⟩
  | ⟨9, _⟩ => ⟨row2781, checked2781⟩
  | ⟨10, _⟩ => ⟨row2782, checked2782⟩
  | ⟨11, _⟩ => ⟨row2783, checked2783⟩
  | ⟨12, _⟩ => ⟨row2784, checked2784⟩
  | ⟨13, _⟩ => ⟨row2785, checked2785⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
