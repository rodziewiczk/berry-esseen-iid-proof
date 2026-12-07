module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2044 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4557109/10000000), (16345079/10000000), (6350547/5000000)⟩],
    .empty⟩

theorem checked2044 : row2044.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 0 := by decide +kernel

def row2045 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4559757/10000000), (8122589/5000000), (403241/312500)⟩],
    .empty⟩

theorem checked2045 : row2045.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 1 := by decide +kernel

def row2046 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4522979/10000000), (3195437/2000000), (13107937/10000000)⟩],
    .empty⟩

theorem checked2046 : row2046.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 2 := by decide +kernel

def row2047 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4465201/10000000), (15686383/10000000), (3317597/2500000)⟩],
    .empty⟩

theorem checked2047 : row2047.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 3 := by decide +kernel

def row2048 : ProjectionRecord :=
  ⟨.defect,
    [⟨(892871/2000000), (124431/80000), (1356593/1000000)⟩],
    .empty⟩

theorem checked2048 : row2048.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 4 := by decide +kernel

def row2049 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4444991/10000000), (7713287/5000000), (3463679/2500000)⟩],
    .empty⟩

theorem checked2049 : row2049.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 5 := by decide +kernel

def row2050 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2221319/5000000), (7656557/5000000), (3538447/2500000)⟩],
    .empty⟩

theorem checked2050 : row2050.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 6 := by decide +kernel

def row2051 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1104691/2500000), (7582973/5000000), (1801609/1250000)⟩],
    .empty⟩

theorem checked2051 : row2051.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 7 := by decide +kernel

def row2052 : ProjectionRecord :=
  ⟨.defect,
    [⟨(219647/500000), (3001831/2000000), (14656529/10000000)⟩],
    .empty⟩

theorem checked2052 : row2052.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 8 := by decide +kernel

def row2053 : ProjectionRecord :=
  ⟨.defect,
    [⟨(87309/200000), (3710747/2500000), (372109/250000)⟩,
     ⟨(1435763/5000000), (1946043/2500000), (545949/625000)⟩],
    .empty⟩

theorem checked2053 : row2053.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 9 := by decide +kernel

def row2054 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4430161/10000000), (14667707/10000000), (7548007/5000000)⟩,
     ⟨(289597/1000000), (7649621/10000000), (1750983/2000000)⟩],
    .empty⟩

theorem checked2054 : row2054.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 10 := by decide +kernel

def row2055 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4491547/10000000), (2896719/2000000), (3058237/2000000)⟩,
     ⟨(364791/1250000), (469541/625000), (8764491/10000000)⟩],
    .empty⟩

theorem checked2055 : row2055.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 11 := by decide +kernel

def row2056 : ProjectionRecord :=
  ⟨.defect,
    [⟨(909861/2000000), (14290953/10000000), (7734803/5000000)⟩,
     ⟨(91829/312500), (1843383/2500000), (1752743/2000000)⟩],
    .empty⟩

theorem checked2056 : row2056.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 12 := by decide +kernel

def row2057 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4577903/10000000), (14090101/10000000), (15533983/10000000)⟩],
    .empty⟩

theorem checked2057 : row2057.check Seed.band04.val.rho (Seed.band04.val.signs[18]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed146 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[18]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2044, checked2044⟩
  | ⟨1, _⟩ => ⟨row2045, checked2045⟩
  | ⟨2, _⟩ => ⟨row2046, checked2046⟩
  | ⟨3, _⟩ => ⟨row2047, checked2047⟩
  | ⟨4, _⟩ => ⟨row2048, checked2048⟩
  | ⟨5, _⟩ => ⟨row2049, checked2049⟩
  | ⟨6, _⟩ => ⟨row2050, checked2050⟩
  | ⟨7, _⟩ => ⟨row2051, checked2051⟩
  | ⟨8, _⟩ => ⟨row2052, checked2052⟩
  | ⟨9, _⟩ => ⟨row2053, checked2053⟩
  | ⟨10, _⟩ => ⟨row2054, checked2054⟩
  | ⟨11, _⟩ => ⟨row2055, checked2055⟩
  | ⟨12, _⟩ => ⟨row2056, checked2056⟩
  | ⟨13, _⟩ => ⟨row2057, checked2057⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
