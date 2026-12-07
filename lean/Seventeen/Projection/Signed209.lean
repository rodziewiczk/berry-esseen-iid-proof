module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(91817/156250), (8874013/5000000), (3000313/2000000)⟩],
    .empty⟩

theorem checked2926 : row2926.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5873147/10000000), (703239/400000), (3820809/2500000)⟩],
    .empty⟩

theorem checked2927 : row2927.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5799783/10000000), (343967/200000), (15532437/10000000)⟩],
    .empty⟩

theorem checked2928 : row2928.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(573537/1000000), (16822761/10000000), (1576189/1000000)⟩],
    .empty⟩

theorem checked2929 : row2929.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5632341/10000000), (3280963/2000000), (15920563/10000000)⟩],
    .empty⟩

theorem checked2930 : row2930.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5576939/10000000), (16042357/10000000), (16097333/10000000)⟩],
    .empty⟩

theorem checked2931 : row2931.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(568969/1000000), (395961/250000), (16422073/10000000)⟩],
    .empty⟩

theorem checked2932 : row2932.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5810083/10000000), (488849/312500), (16746439/10000000)⟩],
    .empty⟩

theorem checked2933 : row2933.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2961883/5000000), (3086457/2000000), (17043173/10000000)⟩],
    .empty⟩

theorem checked2934 : row2934.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3028911/5000000), (15235771/10000000), (17339409/10000000)⟩],
    .empty⟩

theorem checked2935 : row2935.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6127597/10000000), (7482929/5000000), (17551377/10000000)⟩,
     ⟨(1821413/5000000), (1953541/2500000), (9750849/10000000)⟩],
    .empty⟩

theorem checked2936 : row2936.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6216289/10000000), (14711521/10000000), (17761911/10000000)⟩,
     ⟨(733479/2000000), (952927/1250000), (4864669/5000000)⟩],
    .empty⟩

theorem checked2937 : row2937.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2938 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6295359/10000000), (7221997/5000000), (17942921/10000000)⟩],
    .empty⟩

theorem checked2938 : row2938.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2939 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(6322859/10000000), (3541003/2500000), (17976849/10000000)⟩],
    .empty⟩

theorem checked2939 : row2939.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed209 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2926, checked2926⟩
  | ⟨1, _⟩ => ⟨row2927, checked2927⟩
  | ⟨2, _⟩ => ⟨row2928, checked2928⟩
  | ⟨3, _⟩ => ⟨row2929, checked2929⟩
  | ⟨4, _⟩ => ⟨row2930, checked2930⟩
  | ⟨5, _⟩ => ⟨row2931, checked2931⟩
  | ⟨6, _⟩ => ⟨row2932, checked2932⟩
  | ⟨7, _⟩ => ⟨row2933, checked2933⟩
  | ⟨8, _⟩ => ⟨row2934, checked2934⟩
  | ⟨9, _⟩ => ⟨row2935, checked2935⟩
  | ⟨10, _⟩ => ⟨row2936, checked2936⟩
  | ⟨11, _⟩ => ⟨row2937, checked2937⟩
  | ⟨12, _⟩ => ⟨row2938, checked2938⟩
  | ⟨13, _⟩ => ⟨row2939, checked2939⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
