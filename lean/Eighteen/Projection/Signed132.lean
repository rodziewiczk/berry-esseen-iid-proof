module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(283849/312500), (15994643/10000000), (27176051/10000000)⟩],
    .empty⟩

theorem checked1848 : row1848.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row1849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2265799/2500000), (3166553/2000000), (3380271/1250000)⟩],
    .empty⟩

theorem checked1849 : row1849.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row1850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9059273/10000000), (7810777/5000000), (13460003/5000000)⟩],
    .empty⟩

theorem checked1850 : row1850.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row1851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(903287/1000000), (15388063/10000000), (26771849/10000000)⟩],
    .empty⟩

theorem checked1851 : row1851.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row1852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9022387/10000000), (15177781/10000000), (26635461/10000000)⟩],
    .empty⟩

theorem checked1852 : row1852.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row1853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(56117/62500), (1866591/1250000), (826971/312500)⟩],
    .empty⟩

theorem checked1853 : row1853.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row1854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2235741/2500000), (14706979/10000000), (26294897/10000000)⟩],
    .empty⟩

theorem checked1854 : row1854.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row1855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8922887/10000000), (1813349/1250000), (13069259/5000000)⟩],
    .empty⟩

theorem checked1855 : row1855.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row1856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7097/8000), (14275069/10000000), (25948263/10000000)⟩],
    .empty⟩

theorem checked1856 : row1856.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row1857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8844989/10000000), (14076027/10000000), (25779359/10000000)⟩],
    .empty⟩

theorem checked1857 : row1857.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row1858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(274913/312500), (6928417/5000000), (25586579/10000000)⟩],
    .empty⟩

theorem checked1858 : row1858.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row1859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2186663/2500000), (6819289/5000000), (25388119/10000000)⟩],
    .empty⟩

theorem checked1859 : row1859.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row1860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8667071/10000000), (2682319/2000000), (502557/200000)⟩],
    .empty⟩

theorem checked1860 : row1860.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row1861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8524607/10000000), (2643103/2000000), (24649037/10000000)⟩],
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

end Sharp.Eighteen.Projection
