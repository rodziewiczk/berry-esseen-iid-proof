module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3492113/5000000), (8152829/5000000), (11221899/5000000)⟩],
    .empty⟩

theorem checked1904 : row1904.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7010737/10000000), (1004387/625000), (2241483/1000000)⟩],
    .empty⟩

theorem checked1905 : row1905.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1400093/2000000), (7867467/5000000), (11168093/5000000)⟩],
    .empty⟩

theorem checked1906 : row1906.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7016679/10000000), (192983/125000), (5569177/2500000)⟩],
    .empty⟩

theorem checked1907 : row1907.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1756913/2500000), (1514223/1000000), (22202469/10000000)⟩],
    .empty⟩

theorem checked1908 : row1908.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1753497/2500000), (14821967/10000000), (5523351/2500000)⟩],
    .empty⟩

theorem checked1909 : row1909.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7014399/10000000), (1452589/1000000), (5497749/2500000)⟩],
    .empty⟩

theorem checked1910 : row1910.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6990341/10000000), (284131/200000), (21854941/10000000)⟩],
    .empty⟩

theorem checked1911 : row1911.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(868783/1250000), (13882441/10000000), (21694651/10000000)⟩],
    .empty⟩

theorem checked1912 : row1912.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6934917/10000000), (6799851/5000000), (21553033/10000000)⟩],
    .empty⟩

theorem checked1913 : row1913.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6895569/10000000), (13295271/10000000), (21379469/10000000)⟩],
    .empty⟩

theorem checked1914 : row1914.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(855191/1250000), (2596053/2000000), (21184039/10000000)⟩],
    .empty⟩

theorem checked1915 : row1915.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6810927/10000000), (12700053/10000000), (21006571/10000000)⟩],
    .empty⟩

theorem checked1916 : row1916.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3331889/5000000), (1549883/1250000), (20522951/10000000)⟩],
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

end Sharp.Eighteen.Projection
