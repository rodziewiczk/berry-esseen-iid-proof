module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8106003/10000000), (16619729/10000000), (22717459/10000000)⟩],
    .empty⟩

theorem checked1904 : row1904.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8134421/10000000), (409383/250000), (22681251/10000000)⟩],
    .empty⟩

theorem checked1905 : row1905.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4078537/5000000), (2008907/1250000), (11314879/5000000)⟩],
    .empty⟩

theorem checked1906 : row1906.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1626731/2000000), (314479/200000), (2815717/1250000)⟩],
    .empty⟩

theorem checked1907 : row1907.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(101807/125000), (7710169/5000000), (22445161/10000000)⟩],
    .empty⟩

theorem checked1908 : row1908.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8124683/10000000), (15090383/10000000), (22327497/10000000)⟩],
    .empty⟩

theorem checked1909 : row1909.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8123709/10000000), (3696959/2500000), (5554833/2500000)⟩],
    .empty⟩

theorem checked1910 : row1910.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2023047/2500000), (14459539/10000000), (11037647/5000000)⟩],
    .empty⟩

theorem checked1911 : row1911.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(504961/625000), (7079351/5000000), (219411/100000)⟩],
    .empty⟩

theorem checked1912 : row1912.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1002811/1250000), (3456941/2500000), (21759539/10000000)⟩],
    .empty⟩

theorem checked1913 : row1913.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7973883/10000000), (13515673/10000000), (21578879/10000000)⟩],
    .empty⟩

theorem checked1914 : row1914.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7907239/10000000), (13191877/10000000), (427507/200000)⟩],
    .empty⟩

theorem checked1915 : row1915.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7871469/10000000), (12907221/10000000), (10596869/5000000)⟩],
    .empty⟩

theorem checked1916 : row1916.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1917 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1925741/2500000), (6299703/5000000), (10354673/5000000)⟩],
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

end Sharp.Step16.Projection
