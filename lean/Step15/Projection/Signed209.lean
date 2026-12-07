module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6987387/10000000), (18050319/10000000), (191581/125000)⟩],
    .empty⟩

theorem checked2926 : row2926.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1397229/2000000), (1117393/625000), (3123433/2000000)⟩],
    .empty⟩

theorem checked2927 : row2927.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(690737/1000000), (17499047/10000000), (1984497/1250000)⟩],
    .empty⟩

theorem checked2928 : row2928.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3423879/5000000), (4283683/2500000), (16123591/10000000)⟩],
    .empty⟩

theorem checked2929 : row2929.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3365411/5000000), (2089629/1250000), (8144787/5000000)⟩],
    .empty⟩

theorem checked2930 : row2930.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(667557/1000000), (16355831/10000000), (16475191/10000000)⟩],
    .empty⟩

theorem checked2931 : row2931.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(272887/400000), (4038321/2500000), (16810457/10000000)⟩],
    .empty⟩

theorem checked2932 : row2932.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7010881/10000000), (3200041/2000000), (2148233/1250000)⟩],
    .empty⟩

theorem checked2933 : row2933.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(142943/200000), (15791181/10000000), (17494877/10000000)⟩,
     ⟨(4259951/10000000), (4210619/5000000), (10172283/10000000)⟩],
    .empty⟩

theorem checked2934 : row2934.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7275159/10000000), (7783549/5000000), (17776509/10000000)⟩,
     ⟨(1079221/2500000), (8239537/10000000), (1024029/1000000)⟩],
    .empty⟩

theorem checked2935 : row2935.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(115531/156250), (15328517/10000000), (9015111/5000000)⟩,
     ⟨(4356351/10000000), (8052989/10000000), (10250141/10000000)⟩],
    .empty⟩

theorem checked2936 : row2936.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1875703/2500000), (15076049/10000000), (18255567/10000000)⟩,
     ⟨(175577/400000), (1965907/2500000), (204813/200000)⟩],
    .empty⟩

theorem checked2937 : row2937.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2938 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1520187/2000000), (14810353/10000000), (922609/500000)⟩,
     ⟨(2207937/5000000), (7670679/10000000), (638203/625000)⟩],
    .empty⟩

theorem checked2938 : row2938.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2939 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7595949/10000000), (579623/400000), (18469177/10000000)⟩,
     ⟨(4388079/10000000), (7464177/10000000), (10000129/10000000)⟩],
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

end Sharp.Step15.Projection
