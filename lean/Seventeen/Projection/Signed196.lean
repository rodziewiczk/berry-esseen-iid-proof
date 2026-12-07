module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3211603/2500000), (1759217/1000000), (15962493/5000000)⟩],
    .empty⟩

theorem checked2744 : row2744.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row2745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6404591/5000000), (1733459/1000000), (31687049/10000000)⟩],
    .empty⟩

theorem checked2745 : row2745.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row2746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6395591/5000000), (17056721/10000000), (31458967/10000000)⟩],
    .empty⟩

theorem checked2746 : row2746.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row2747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1273019/1000000), (3348781/2000000), (15595793/5000000)⟩],
    .empty⟩

theorem checked2747 : row2747.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row2748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1584291/1250000), (328871/200000), (30923421/10000000)⟩],
    .empty⟩

theorem checked2748 : row2748.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row2749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12611911/10000000), (16144159/10000000), (30645447/10000000)⟩],
    .empty⟩

theorem checked2749 : row2749.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row2750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1565719/1250000), (7918143/5000000), (30344423/10000000)⟩],
    .empty⟩

theorem checked2750 : row2750.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row2751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12450649/10000000), (15550273/10000000), (3004789/1000000)⟩],
    .empty⟩

theorem checked2751 : row2751.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row2752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1544173/1250000), (190629/125000), (29730003/10000000)⟩],
    .empty⟩

theorem checked2752 : row2752.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row2753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12266233/10000000), (3741629/2500000), (147081/50000)⟩],
    .empty⟩

theorem checked2753 : row2753.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row2754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6086661/5000000), (7341989/5000000), (29094221/10000000)⟩],
    .empty⟩

theorem checked2754 : row2754.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row2755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6030029/5000000), (2877831/2000000), (28752851/10000000)⟩],
    .empty⟩

theorem checked2755 : row2755.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row2756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5953101/5000000), (7054773/5000000), (28307503/10000000)⟩],
    .empty⟩

theorem checked2756 : row2756.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row2757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5797657/5000000), (3454781/2500000), (13769787/5000000)⟩],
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

end Sharp.Seventeen.Projection
