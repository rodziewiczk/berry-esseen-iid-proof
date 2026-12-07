module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13301907/10000000), (9181691/5000000), (14725953/5000000)⟩],
    .empty⟩

theorem checked2772 : row2772.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row2773 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6641763/5000000), (1126059/625000), (1462517/500000)⟩],
    .empty⟩

theorem checked2773 : row2773.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row2774 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3310917/2500000), (17628687/10000000), (29023513/10000000)⟩],
    .empty⟩

theorem checked2774 : row2774.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row2775 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13237749/10000000), (345597/200000), (28811753/10000000)⟩],
    .empty⟩

theorem checked2775 : row2775.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row2776 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1648573/1250000), (16903757/10000000), (28560281/10000000)⟩],
    .empty⟩

theorem checked2776 : row2776.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row2777 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13106283/10000000), (8254701/5000000), (28277117/10000000)⟩],
    .empty⟩

theorem checked2777 : row2777.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row2778 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6517963/5000000), (8067821/5000000), (27994713/10000000)⟩],
    .empty⟩

theorem checked2778 : row2778.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row2779 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2591057/2000000), (1970421/1250000), (5539543/2000000)⟩],
    .empty⟩

theorem checked2779 : row2779.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row2780 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3210869/2500000), (15383669/10000000), (684297/250000)⟩],
    .empty⟩

theorem checked2780 : row2780.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row2781 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6371519/5000000), (3005663/2000000), (5409493/2000000)⟩],
    .empty⟩

theorem checked2781 : row2781.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row2782 : ProjectionRecord :=
  ⟨.defect,
    [⟨(786457/625000), (1829219/1250000), (13337633/5000000)⟩,
     ⟨(8545033/10000000), (1249829/1250000), (16255987/10000000)⟩],
    .empty⟩

theorem checked2782 : row2782.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row2783 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1246457/1000000), (14282393/10000000), (5265169/2000000)⟩,
     ⟨(8488671/10000000), (2440559/2500000), (16048123/10000000)⟩],
    .empty⟩

theorem checked2783 : row2783.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row2784 : ProjectionRecord :=
  ⟨.defect,
    [⟨(246173/200000), (13918097/10000000), (25932223/10000000)⟩,
     ⟨(842203/1000000), (4761369/5000000), (3163559/2000000)⟩],
    .empty⟩

theorem checked2784 : row2784.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row2785 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11893163/10000000), (169171/125000), (2506381/1000000)⟩],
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

end Sharp.Step15.Projection
