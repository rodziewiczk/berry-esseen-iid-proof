module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3522207/5000000), (1766537/1250000), (23659321/10000000)⟩],
    .empty⟩

theorem checked924 : row924.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row925 : ProjectionRecord :=
  ⟨.defect,
    [⟨(878419/1250000), (14087397/10000000), (2359927/1000000)⟩],
    .empty⟩

theorem checked925 : row925.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11243/16000), (14024329/10000000), (36808/15625)⟩],
    .empty⟩

theorem checked926 : row926.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7025797/10000000), (1740913/1250000), (23513281/10000000)⟩],
    .empty⟩

theorem checked927 : row927.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7024119/10000000), (3457607/2500000), (2346777/1000000)⟩],
    .empty⟩

theorem checked928 : row928.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6999103/10000000), (13707717/10000000), (1169743/500000)⟩],
    .empty⟩

theorem checked929 : row929.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6996229/10000000), (6807619/5000000), (2918263/1250000)⟩],
    .empty⟩

theorem checked930 : row930.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6992759/10000000), (13522883/10000000), (23295729/10000000)⟩],
    .empty⟩

theorem checked931 : row931.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row932 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1397739/2000000), (104927/78125), (11621877/5000000)⟩],
    .empty⟩

theorem checked932 : row932.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row933 : ProjectionRecord :=
  ⟨.defect,
    [⟨(174601/250000), (2667713/2000000), (4638039/2000000)⟩],
    .empty⟩

theorem checked933 : row933.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row934 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3480959/5000000), (13225059/10000000), (4623217/2000000)⟩],
    .empty⟩

theorem checked934 : row934.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row935 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3478043/5000000), (13133279/10000000), (288243/125000)⟩],
    .empty⟩

theorem checked935 : row935.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row936 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3459551/5000000), (3260413/2500000), (22900681/10000000)⟩],
    .empty⟩

theorem checked936 : row936.check Seed.band02.val.rho (Seed.band02.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row937 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3437521/5000000), (6475091/5000000), (22718563/10000000)⟩],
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

end Sharp.Eighteen.Projection
