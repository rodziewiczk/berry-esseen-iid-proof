module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1754461/2000000), (7227993/5000000), (11972583/5000000)⟩],
    .empty⟩

theorem checked924 : row924.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row925 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8747313/10000000), (2881181/2000000), (23880479/10000000)⟩],
    .empty⟩

theorem checked925 : row925.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8746847/10000000), (717111/500000), (23837697/10000000)⟩],
    .empty⟩

theorem checked926 : row926.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1749131/2000000), (890287/625000), (5948309/2500000)⟩],
    .empty⟩

theorem checked927 : row927.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(437187/500000), (3536777/2500000), (11873557/5000000)⟩],
    .empty⟩

theorem checked928 : row928.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8706693/10000000), (1751531/1250000), (23667429/10000000)⟩],
    .empty⟩

theorem checked929 : row929.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4351667/5000000), (2783023/2000000), (11809047/5000000)⟩],
    .empty⟩

theorem checked930 : row930.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1739851/2000000), (431817/312500), (471343/200000)⟩],
    .empty⟩

theorem checked931 : row931.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8694459/10000000), (13724941/10000000), (11757307/5000000)⟩],
    .empty⟩

theorem checked932 : row932.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8688947/10000000), (3408067/2500000), (11730253/5000000)⟩],
    .empty⟩

theorem checked933 : row933.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4328971/5000000), (13513913/10000000), (2922749/1250000)⟩],
    .empty⟩

theorem checked934 : row934.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8651009/10000000), (3355387/2500000), (23324821/10000000)⟩,
     ⟨(6300429/10000000), (4593281/5000000), (1431521/1000000)⟩],
    .empty⟩

theorem checked935 : row935.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8606479/10000000), (1332933/1000000), (463321/200000)⟩,
     ⟨(1254859/2000000), (9120371/10000000), (14209613/10000000)⟩],
    .empty⟩

theorem checked936 : row936.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8553403/10000000), (2647453/2000000), (22984039/10000000)⟩,
     ⟨(6240209/10000000), (4524981/5000000), (563339/400000)⟩],
    .empty⟩

theorem checked937 : row937.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed066 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row924, checked924⟩
  | ⟨1, _⟩ => ⟨row925, checked925⟩
  | ⟨2, _⟩ => ⟨row926, checked926⟩
  | ⟨3, _⟩ => ⟨row927, checked927⟩
  | ⟨4, _⟩ => ⟨row928, checked928⟩
  | ⟨5, _⟩ => ⟨row929, checked929⟩
  | ⟨6, _⟩ => ⟨row930, checked930⟩
  | ⟨7, _⟩ => ⟨row931, checked931⟩
  | ⟨8, _⟩ => ⟨row932, checked932⟩
  | ⟨9, _⟩ => ⟨row933, checked933⟩
  | ⟨10, _⟩ => ⟨row934, checked934⟩
  | ⟨11, _⟩ => ⟨row935, checked935⟩
  | ⟨12, _⟩ => ⟨row936, checked936⟩
  | ⟨13, _⟩ => ⟨row937, checked937⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
