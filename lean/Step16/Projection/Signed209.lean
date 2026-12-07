module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(798253/1250000), (8945769/5000000), (15157217/10000000)⟩],
    .empty⟩

theorem checked2926 : row2926.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6382647/10000000), (17718749/10000000), (15448731/10000000)⟩],
    .empty⟩

theorem checked2927 : row2927.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1261353/2000000), (4334473/2500000), (98177/62500)⟩],
    .empty⟩

theorem checked2928 : row2928.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6246951/10000000), (1697033/1000000), (15955041/10000000)⟩],
    .empty⟩

theorem checked2929 : row2929.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3068801/5000000), (4138177/2500000), (16123483/10000000)⟩],
    .empty⟩

theorem checked2930 : row2930.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6087079/10000000), (8095549/5000000), (2038869/1250000)⟩],
    .empty⟩

theorem checked2931 : row2931.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6224081/10000000), (15987993/10000000), (4161969/2500000)⟩],
    .empty⟩

theorem checked2932 : row2932.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(639129/1000000), (633031/400000), (17016541/10000000)⟩],
    .empty⟩

theorem checked2933 : row2933.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(814831/1250000), (3123193/2000000), (8663477/5000000)⟩],
    .empty⟩

theorem checked2934 : row2934.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1327657/2000000), (3847769/2500000), (17609881/10000000)⟩,
     ⟨(3953347/10000000), (507357/625000), (10045127/10000000)⟩],
    .empty⟩

theorem checked2935 : row2935.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6749339/10000000), (7575839/5000000), (8932391/5000000)⟩,
     ⟨(1993707/5000000), (1982861/2500000), (2009501/2000000)⟩],
    .empty⟩

theorem checked2936 : row2936.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(856381/1250000), (3724597/2500000), (1809121/1000000)⟩,
     ⟨(2007759/5000000), (7741099/10000000), (10030337/10000000)⟩],
    .empty⟩

theorem checked2937 : row2937.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1735687/2500000), (23411/16000), (18288797/10000000)⟩,
     ⟨(4037467/10000000), (7547257/10000000), (9993051/10000000)⟩],
    .empty⟩

theorem checked2938 : row2938.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2939 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1389437/2000000), (14319891/10000000), (9157007/5000000)⟩],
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

end Sharp.Step16.Projection
