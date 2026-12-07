module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2025947/2500000), (3581511/2500000), (5957621/2500000)⟩],
    .empty⟩

theorem checked924 : row924.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row925 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8082041/10000000), (1427799/1000000), (23767619/10000000)⟩],
    .empty⟩

theorem checked925 : row925.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4040783/5000000), (14214549/10000000), (23725087/10000000)⟩],
    .empty⟩

theorem checked926 : row926.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2020103/2500000), (14117157/10000000), (23680873/10000000)⟩],
    .empty⟩

theorem checked927 : row927.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8078581/10000000), (14019911/10000000), (23634993/10000000)⟩],
    .empty⟩

theorem checked928 : row928.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(402321/500000), (3472001/2500000), (23557923/10000000)⟩],
    .empty⟩

theorem checked929 : row929.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4021619/5000000), (6895919/5000000), (23508817/10000000)⟩],
    .empty⟩

theorem checked930 : row930.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1004923/1250000), (6849567/5000000), (11729049/5000000)⟩],
    .empty⟩

theorem checked931 : row931.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8034859/10000000), (13606557/10000000), (2925723/1250000)⟩],
    .empty⟩

theorem checked932 : row932.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1605933/2000000), (105579/78125), (23351893/10000000)⟩],
    .empty⟩

theorem checked933 : row933.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(400113/500000), (1674707/1250000), (23275111/10000000)⟩],
    .empty⟩

theorem checked934 : row934.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7995737/10000000), (166319/125000), (23218147/10000000)⟩],
    .empty⟩

theorem checked935 : row935.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7954043/10000000), (3303383/2500000), (1441211/625000)⟩],
    .empty⟩

theorem checked936 : row936.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7904357/10000000), (131217/100000), (11438659/5000000)⟩],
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

end Sharp.Step16.Projection
