module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(653037/625000), (16217591/10000000), (27367721/10000000)⟩],
    .empty⟩

theorem checked1848 : row1848.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row1849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10423317/10000000), (1003247/625000), (13615249/5000000)⟩],
    .empty⟩

theorem checked1849 : row1849.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row1850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10419149/10000000), (1979987/1250000), (13553747/5000000)⟩],
    .empty⟩

theorem checked1850 : row1850.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row1851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2596663/2500000), (15602743/10000000), (13478057/5000000)⟩],
    .empty⟩

theorem checked1851 : row1851.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row1852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10375077/10000000), (1923951/1250000), (13409477/5000000)⟩],
    .empty⟩

theorem checked1852 : row1852.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row1853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10321629/10000000), (15141519/10000000), (26642241/10000000)⟩],
    .empty⟩

theorem checked1853 : row1853.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row1854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10278639/10000000), (3726661/2500000), (26471021/10000000)⟩],
    .empty⟩

theorem checked1854 : row1854.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row1855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10256223/10000000), (588119/400000), (26313973/10000000)⟩],
    .empty⟩

theorem checked1855 : row1855.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row1856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2038761/2000000), (7233213/5000000), (26119531/10000000)⟩],
    .empty⟩

theorem checked1856 : row1856.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row1857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10164397/10000000), (14266561/10000000), (12975009/5000000)⟩],
    .empty⟩

theorem checked1857 : row1857.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row1858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10107889/10000000), (7021983/5000000), (1287719/500000)⟩],
    .empty⟩

theorem checked1858 : row1858.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row1859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(78502/78125), (13822333/10000000), (25553119/10000000)⟩],
    .empty⟩

theorem checked1859 : row1859.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row1860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1990871/2000000), (3397643/2500000), (790281/312500)⟩],
    .empty⟩

theorem checked1860 : row1860.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row1861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4896867/5000000), (334841/250000), (24810537/10000000)⟩],
    .empty⟩

theorem checked1861 : row1861.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed132 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1848, checked1848⟩
  | ⟨1, _⟩ => ⟨row1849, checked1849⟩
  | ⟨2, _⟩ => ⟨row1850, checked1850⟩
  | ⟨3, _⟩ => ⟨row1851, checked1851⟩
  | ⟨4, _⟩ => ⟨row1852, checked1852⟩
  | ⟨5, _⟩ => ⟨row1853, checked1853⟩
  | ⟨6, _⟩ => ⟨row1854, checked1854⟩
  | ⟨7, _⟩ => ⟨row1855, checked1855⟩
  | ⟨8, _⟩ => ⟨row1856, checked1856⟩
  | ⟨9, _⟩ => ⟨row1857, checked1857⟩
  | ⟨10, _⟩ => ⟨row1858, checked1858⟩
  | ⟨11, _⟩ => ⟨row1859, checked1859⟩
  | ⟨12, _⟩ => ⟨row1860, checked1860⟩
  | ⟨13, _⟩ => ⟨row1861, checked1861⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
