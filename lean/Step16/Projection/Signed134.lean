module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9280487/10000000), (16510667/10000000), (2506659/1000000)⟩],
    .empty⟩

theorem checked1876 : row1876.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row1877 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4627091/5000000), (4066071/2500000), (24945107/10000000)⟩],
    .empty⟩

theorem checked1877 : row1877.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row1878 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9263017/10000000), (15999719/10000000), (3106083/1250000)⟩],
    .empty⟩

theorem checked1878 : row1878.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row1879 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4620957/5000000), (3927311/2500000), (24718789/10000000)⟩],
    .empty⟩

theorem checked1879 : row1879.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row1880 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9240577/10000000), (7722779/5000000), (12300189/5000000)⟩],
    .empty⟩

theorem checked1880 : row1880.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row1881 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9209567/10000000), (3031299/2000000), (6112383/2500000)⟩],
    .empty⟩

theorem checked1881 : row1881.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row1882 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4599071/5000000), (14894109/10000000), (12155169/5000000)⟩],
    .empty⟩

theorem checked1882 : row1882.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row1883 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1828703/2000000), (145923/100000), (24127433/10000000)⟩],
    .empty⟩

theorem checked1883 : row1883.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row1884 : ProjectionRecord :=
  ⟨.defect,
    [⟨(568627/625000), (14312493/10000000), (5986847/2500000)⟩],
    .empty⟩

theorem checked1884 : row1884.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row1885 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2267959/2500000), (14062919/10000000), (11889617/5000000)⟩],
    .empty⟩

theorem checked1885 : row1885.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row1886 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9004373/10000000), (13777391/10000000), (23569937/10000000)⟩],
    .empty⟩

theorem checked1886 : row1886.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row1887 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2236251/2500000), (13505781/10000000), (4672613/2000000)⟩],
    .empty⟩

theorem checked1887 : row1887.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row1888 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8881257/10000000), (2647101/2000000), (11573913/5000000)⟩],
    .empty⟩

theorem checked1888 : row1888.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row1889 : ProjectionRecord :=
  ⟨.defect,
    [⟨(174257/200000), (519603/400000), (22634493/10000000)⟩],
    .empty⟩

theorem checked1889 : row1889.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed134 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1876, checked1876⟩
  | ⟨1, _⟩ => ⟨row1877, checked1877⟩
  | ⟨2, _⟩ => ⟨row1878, checked1878⟩
  | ⟨3, _⟩ => ⟨row1879, checked1879⟩
  | ⟨4, _⟩ => ⟨row1880, checked1880⟩
  | ⟨5, _⟩ => ⟨row1881, checked1881⟩
  | ⟨6, _⟩ => ⟨row1882, checked1882⟩
  | ⟨7, _⟩ => ⟨row1883, checked1883⟩
  | ⟨8, _⟩ => ⟨row1884, checked1884⟩
  | ⟨9, _⟩ => ⟨row1885, checked1885⟩
  | ⟨10, _⟩ => ⟨row1886, checked1886⟩
  | ⟨11, _⟩ => ⟨row1887, checked1887⟩
  | ⟨12, _⟩ => ⟨row1888, checked1888⟩
  | ⟨13, _⟩ => ⟨row1889, checked1889⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
