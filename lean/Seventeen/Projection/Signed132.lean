module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1214457/1250000), (1609589/1000000), (27263093/10000000)⟩],
    .empty⟩

theorem checked1848 : row1848.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row1849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1938661/2000000), (15932281/10000000), (13563839/5000000)⟩],
    .empty⟩

theorem checked1849 : row1849.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row1850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9689259/10000000), (15720683/10000000), (27005131/10000000)⟩],
    .empty⟩

theorem checked1850 : row1850.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row1851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9660103/10000000), (3097101/2000000), (5371099/2000000)⟩],
    .empty⟩

theorem checked1851 : row1851.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row1852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(96491/100000), (954677/625000), (5343751/2000000)⟩],
    .empty⟩

theorem checked1852 : row1852.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row1853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(480049/500000), (15027429/10000000), (13272177/5000000)⟩],
    .empty⟩

theorem checked1853 : row1853.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row1854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4780967/5000000), (3699073/2500000), (13187391/5000000)⟩],
    .empty⟩

theorem checked1854 : row1854.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row1855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9540751/10000000), (14595733/10000000), (26218097/10000000)⟩],
    .empty⟩

theorem checked1855 : row1855.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row1856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(296381/312500), (89761/62500), (5205179/2000000)⟩],
    .empty⟩

theorem checked1856 : row1856.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row1857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4728223/5000000), (14162339/10000000), (3232089/1250000)⟩],
    .empty⟩

theorem checked1857 : row1857.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row1858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9404677/10000000), (6970791/5000000), (1283131/500000)⟩],
    .empty⟩

theorem checked1858 : row1858.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row1859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(233749/250000), (13721773/10000000), (12731437/5000000)⟩],
    .empty⟩

theorem checked1859 : row1859.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row1860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1852759/2000000), (6746283/5000000), (25200811/10000000)⟩],
    .empty⟩

theorem checked1860 : row1860.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row1861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9112797/10000000), (6648047/5000000), (4944431/2000000)⟩],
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

end Sharp.Seventeen.Projection
