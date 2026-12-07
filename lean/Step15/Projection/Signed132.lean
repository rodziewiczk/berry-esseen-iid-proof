module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2827069/2500000), (818251/500000), (27494533/10000000)⟩],
    .empty⟩

theorem checked1848 : row1848.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row1849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2819841/2500000), (1619699/1000000), (854849/312500)⟩],
    .empty⟩

theorem checked1849 : row1849.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row1850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11275079/10000000), (3996097/2500000), (13615807/5000000)⟩],
    .empty⟩

theorem checked1850 : row1850.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row1851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1123847/1000000), (15744909/10000000), (27078167/10000000)⟩],
    .empty⟩

theorem checked1851 : row1851.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row1852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11226267/10000000), (1941653/1250000), (5388101/2000000)⟩],
    .empty⟩

theorem checked1852 : row1852.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row1853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11166361/10000000), (7640023/5000000), (3345139/1250000)⟩],
    .empty⟩

theorem checked1853 : row1853.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row1854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11118577/10000000), (7521441/5000000), (26587939/10000000)⟩],
    .empty⟩

theorem checked1854 : row1854.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row1855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(554739/500000), (1483331/1000000), (26430457/10000000)⟩],
    .empty⟩

theorem checked1855 : row1855.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row1856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5512649/5000000), (14593793/10000000), (26233419/10000000)⟩],
    .empty⟩

theorem checked1856 : row1856.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row1857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(549701/500000), (14393399/10000000), (3257939/1250000)⟩],
    .empty⟩

theorem checked1857 : row1857.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row1858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10931817/10000000), (14168637/10000000), (25866043/10000000)⟩],
    .empty⟩

theorem checked1858 : row1858.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row1859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2716573/2500000), (13944851/10000000), (12831493/5000000)⟩,
     ⟨(7660191/10000000), (1932317/2000000), (7851677/5000000)⟩],
    .empty⟩

theorem checked1859 : row1859.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row1860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1345399/1250000), (13710141/10000000), (25396473/10000000)⟩,
     ⟨(3809901/5000000), (9515451/10000000), (7775041/5000000)⟩],
    .empty⟩

theorem checked1860 : row1860.check Seed.band04.val.rho (Seed.band04.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row1861 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2647909/2500000), (13512663/10000000), (24918271/10000000)⟩],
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

end Sharp.Step15.Projection
