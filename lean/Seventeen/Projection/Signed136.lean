module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(749121/1000000), (3282721/2000000), (22540739/10000000)⟩],
    .empty⟩

theorem checked1904 : row1904.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7519373/10000000), (8088853/5000000), (175867/78125)⟩],
    .empty⟩

theorem checked1905 : row1905.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(375329/500000), (3960021/2500000), (11214879/5000000)⟩],
    .empty⟩

theorem checked1906 : row1906.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7523829/10000000), (15543443/10000000), (22369571/10000000)⟩],
    .empty⟩

theorem checked1907 : row1907.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3767761/5000000), (7623341/5000000), (174177/78125)⟩],
    .empty⟩

theorem checked1908 : row1908.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7519801/10000000), (14924731/10000000), (11091881/5000000)⟩],
    .empty⟩

theorem checked1909 : row1909.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7520293/10000000), (2925659/2000000), (88323/40000)⟩],
    .empty⟩

theorem checked1910 : row1910.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1873391/2500000), (572291/400000), (21942961/10000000)⟩],
    .empty⟩

theorem checked1911 : row1911.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7449191/10000000), (13976873/10000000), (1089019/500000)⟩],
    .empty⟩

theorem checked1912 : row1912.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1858241/2500000), (1711721/1250000), (21638261/10000000)⟩],
    .empty⟩

theorem checked1913 : row1913.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1478009/2000000), (6693859/5000000), (21463099/10000000)⟩],
    .empty⟩

theorem checked1914 : row1914.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(733087/1000000), (2614081/2000000), (5316373/2500000)⟩],
    .empty⟩

theorem checked1915 : row1915.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3649227/5000000), (12789799/10000000), (21087613/10000000)⟩],
    .empty⟩

theorem checked1916 : row1916.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7141203/10000000), (12487187/10000000), (20603009/10000000)⟩],
    .empty⟩

theorem checked1917 : row1917.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed136 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1904, checked1904⟩
  | ⟨1, _⟩ => ⟨row1905, checked1905⟩
  | ⟨2, _⟩ => ⟨row1906, checked1906⟩
  | ⟨3, _⟩ => ⟨row1907, checked1907⟩
  | ⟨4, _⟩ => ⟨row1908, checked1908⟩
  | ⟨5, _⟩ => ⟨row1909, checked1909⟩
  | ⟨6, _⟩ => ⟨row1910, checked1910⟩
  | ⟨7, _⟩ => ⟨row1911, checked1911⟩
  | ⟨8, _⟩ => ⟨row1912, checked1912⟩
  | ⟨9, _⟩ => ⟨row1913, checked1913⟩
  | ⟨10, _⟩ => ⟨row1914, checked1914⟩
  | ⟨11, _⟩ => ⟨row1915, checked1915⟩
  | ⟨12, _⟩ => ⟨row1916, checked1916⟩
  | ⟨13, _⟩ => ⟨row1917, checked1917⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
