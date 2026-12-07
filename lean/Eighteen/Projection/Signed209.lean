module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(671001/1250000), (17450423/10000000), (737749/500000)⟩],
    .empty⟩

theorem checked2926 : row2926.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row2927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(215409/400000), (4330629/2500000), (3765981/2500000)⟩],
    .empty⟩

theorem checked2927 : row2927.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row2928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5319919/10000000), (8476907/5000000), (15322151/10000000)⟩],
    .empty⟩

theorem checked2928 : row2928.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row2929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1312763/2500000), (4144547/2500000), (3886759/2500000)⟩],
    .empty⟩

theorem checked2929 : row2929.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row2930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5185311/10000000), (4050819/2500000), (3936477/2500000)⟩],
    .empty⟩

theorem checked2930 : row2930.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row2931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1022419/2000000), (15825321/10000000), (3976007/2500000)⟩],
    .empty⟩

theorem checked2931 : row2931.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row2932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5251857/10000000), (3131449/2000000), (3252431/2000000)⟩],
    .empty⟩

theorem checked2932 : row2932.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row2933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2683421/5000000), (15470859/10000000), (8296707/5000000)⟩],
    .empty⟩

theorem checked2933 : row2933.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row2934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1368887/2500000), (381707/250000), (16896771/10000000)⟩],
    .empty⟩

theorem checked2934 : row2934.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row2935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5577127/10000000), (7525021/5000000), (3434317/2000000)⟩],
    .empty⟩

theorem checked2935 : row2935.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row2936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5670823/10000000), (3704181/2500000), (435433/250000)⟩],
    .empty⟩

theorem checked2936 : row2936.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row2937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2877987/5000000), (22764/15625), (17633537/10000000)⟩,
     ⟨(681753/2000000), (7531679/10000000), (4797341/5000000)⟩],
    .empty⟩

theorem checked2937 : row2937.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row2938 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5832013/10000000), (3576859/2500000), (17819881/10000000)⟩],
    .empty⟩

theorem checked2938 : row2938.check Seed.band06.val.rho (Seed.band06.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row2939 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5833893/10000000), (7002963/5000000), (17827801/10000000)⟩],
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

end Sharp.Eighteen.Projection
