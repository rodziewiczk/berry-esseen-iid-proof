module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1330507/1250000), (4480299/2500000), (581513/200000)⟩],
    .empty⟩

theorem checked2772 : row2772.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row2773 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5316677/5000000), (8791101/5000000), (28881313/10000000)⟩],
    .empty⟩

theorem checked2773 : row2773.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row2774 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10612433/10000000), (8604583/5000000), (28668069/10000000)⟩],
    .empty⟩

theorem checked2774 : row2774.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row2775 : ProjectionRecord :=
  ⟨.defect,
    [⟨(42427/40000), (3372521/2000000), (5691757/2000000)⟩],
    .empty⟩

theorem checked2775 : row2775.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row2776 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2113691/2000000), (4122907/2500000), (28212143/10000000)⟩],
    .empty⟩

theorem checked2776 : row2776.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row2777 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5258657/5000000), (16117457/10000000), (6986519/2500000)⟩],
    .empty⟩

theorem checked2777 : row2777.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row2778 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10463167/10000000), (3150117/2000000), (27669593/10000000)⟩],
    .empty⟩

theorem checked2778 : row2778.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row2779 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2079987/2000000), (15393391/10000000), (27377867/10000000)⟩],
    .empty⟩

theorem checked2779 : row2779.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row2780 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10313591/10000000), (7513779/5000000), (27059297/10000000)⟩],
    .empty⟩

theorem checked2780 : row2780.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row2781 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5117217/5000000), (7339359/5000000), (106961/40000)⟩],
    .empty⟩

theorem checked2781 : row2781.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row2782 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1264071/1250000), (35741/25000), (26378359/10000000)⟩],
    .empty⟩

theorem checked2782 : row2782.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row2783 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10018161/10000000), (13951463/10000000), (1301697/500000)⟩],
    .empty⟩

theorem checked2783 : row2783.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row2784 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9894863/10000000), (54381/40000), (12823287/5000000)⟩],
    .empty⟩

theorem checked2784 : row2784.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row2785 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9560981/10000000), (661153/500000), (6196391/2500000)⟩],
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

end Sharp.Eighteen.Projection
