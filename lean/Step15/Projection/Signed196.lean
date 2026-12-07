module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2744 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14930191/10000000), (4472579/2500000), (8043413/2500000)⟩],
    .empty⟩

theorem checked2744 : row2744.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row2745 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14886501/10000000), (550927/312500), (7983267/2500000)⟩],
    .empty⟩

theorem checked2745 : row2745.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row2746 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14866807/10000000), (17350219/10000000), (6340743/2000000)⟩],
    .empty⟩

theorem checked2746 : row2746.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row2747 : ProjectionRecord :=
  ⟨.defect,
    [⟨(118279/80000), (17024969/10000000), (31426167/10000000)⟩],
    .empty⟩

theorem checked2747 : row2747.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row2748 : ProjectionRecord :=
  ⟨.defect,
    [⟨(588713/400000), (16719753/10000000), (31154103/10000000)⟩],
    .empty⟩

theorem checked2748 : row2748.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row2749 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1830419/1250000), (3283109/2000000), (30872337/10000000)⟩],
    .empty⟩

theorem checked2749 : row2749.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row2750 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14540479/10000000), (8047307/5000000), (6113349/2000000)⟩],
    .empty⟩

theorem checked2750 : row2750.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row2751 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2890327/2000000), (7900663/5000000), (6053323/2000000)⟩],
    .empty⟩

theorem checked2751 : row2751.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row2752 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7168037/5000000), (3873953/2500000), (29944267/10000000)⟩],
    .empty⟩

theorem checked2752 : row2752.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row2753 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1423357/1000000), (15207541/10000000), (5925409/2000000)⟩],
    .empty⟩

theorem checked2753 : row2753.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row2754 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3531133/2500000), (2984113/2000000), (29301727/10000000)⟩],
    .empty⟩

theorem checked2754 : row2754.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row2755 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3497683/2500000), (7310089/5000000), (2895607/1000000)⟩,
     ⟨(972567/1000000), (1306461/1250000), (8941813/5000000)⟩],
    .empty⟩

theorem checked2755 : row2755.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row2756 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2762481/2000000), (14336183/10000000), (28507913/10000000)⟩,
     ⟨(4821229/5000000), (10246713/10000000), (879949/500000)⟩],
    .empty⟩

theorem checked2756 : row2756.check Seed.band06.val.rho (Seed.band06.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row2757 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13453753/10000000), (1404017/1000000), (5547439/2000000)⟩],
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

end Sharp.Step15.Projection
