module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13809529/10000000), (17730081/10000000), (16019937/5000000)⟩],
    .empty⟩

theorem checked2744 : row2744.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row2745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13769251/10000000), (4367751/2500000), (31800653/10000000)⟩],
    .empty⟩

theorem checked2745 : row2745.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row2746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2750087/2000000), (3438481/2000000), (31571983/10000000)⟩],
    .empty⟩

theorem checked2746 : row2746.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row2747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6838727/5000000), (16871383/10000000), (3129793/1000000)⟩],
    .empty⟩

theorem checked2747 : row2747.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row2748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2723301/2000000), (16568793/10000000), (31027977/10000000)⟩],
    .empty⟩

theorem checked2748 : row2748.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row2749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13548593/10000000), (16267187/10000000), (6149653/2000000)⟩],
    .empty⟩

theorem checked2749 : row2749.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row2750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3363699/2500000), (7976037/5000000), (30445129/10000000)⟩],
    .empty⟩

theorem checked2750 : row2750.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row2751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13373409/10000000), (7831989/5000000), (30146947/10000000)⟩],
    .empty⟩

theorem checked2751 : row2751.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row2752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2653553/2000000), (15361447/10000000), (5965399/2000000)⟩],
    .empty⟩

theorem checked2752 : row2752.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row2753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(526943/400000), (1507559/1000000), (3688953/1250000)⟩],
    .empty⟩

theorem checked2753 : row2753.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row2754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6536631/5000000), (14791013/10000000), (14594057/5000000)⟩],
    .empty⟩

theorem checked2754 : row2754.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row2755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12950571/10000000), (14493609/10000000), (7211189/2500000)⟩],
    .empty⟩

theorem checked2755 : row2755.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row2756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12785409/10000000), (7105993/5000000), (28398117/10000000)⟩],
    .empty⟩

theorem checked2756 : row2756.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row2757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12452359/10000000), (13918971/10000000), (13814439/5000000)⟩],
    .empty⟩

theorem checked2757 : row2757.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed196 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2744, checked2744⟩
  | ⟨1, _⟩ => ⟨row2745, checked2745⟩
  | ⟨2, _⟩ => ⟨row2746, checked2746⟩
  | ⟨3, _⟩ => ⟨row2747, checked2747⟩
  | ⟨4, _⟩ => ⟨row2748, checked2748⟩
  | ⟨5, _⟩ => ⟨row2749, checked2749⟩
  | ⟨6, _⟩ => ⟨row2750, checked2750⟩
  | ⟨7, _⟩ => ⟨row2751, checked2751⟩
  | ⟨8, _⟩ => ⟨row2752, checked2752⟩
  | ⟨9, _⟩ => ⟨row2753, checked2753⟩
  | ⟨10, _⟩ => ⟨row2754, checked2754⟩
  | ⟨11, _⟩ => ⟨row2755, checked2755⟩
  | ⟨12, _⟩ => ⟨row2756, checked2756⟩
  | ⟨13, _⟩ => ⟨row2757, checked2757⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
