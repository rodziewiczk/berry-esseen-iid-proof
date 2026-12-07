module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(235049/312500), (16579009/10000000), (2150721/1000000)⟩],
    .empty⟩

theorem checked1918 : row1918.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3777039/5000000), (2041439/1250000), (21493307/10000000)⟩],
    .empty⟩

theorem checked1919 : row1919.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3790267/5000000), (4004041/2500000), (10730983/5000000)⟩],
    .empty⟩

theorem checked1920 : row1920.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3780291/5000000), (15656619/10000000), (21374937/10000000)⟩],
    .empty⟩

theorem checked1921 : row1921.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(473411/625000), (15340877/10000000), (10655193/5000000)⟩],
    .empty⟩

theorem checked1922 : row1922.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3778689/5000000), (14998071/10000000), (530153/250000)⟩],
    .empty⟩

theorem checked1923 : row1923.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7558647/10000000), (2936537/2000000), (422201/200000)⟩],
    .empty⟩

theorem checked1924 : row1924.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1925 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1505783/2000000), (2868173/2000000), (10487809/5000000)⟩],
    .empty⟩

theorem checked1925 : row1925.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7517423/10000000), (3506653/2500000), (4169963/2000000)⟩],
    .empty⟩

theorem checked1926 : row1926.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7461381/10000000), (13679209/10000000), (10336977/5000000)⟩],
    .empty⟩

theorem checked1927 : row1927.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3706573/5000000), (1669179/1250000), (20497633/10000000)⟩],
    .empty⟩

theorem checked1928 : row1928.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(46143/62500), (3263507/2500000), (20330583/10000000)⟩],
    .empty⟩

theorem checked1929 : row1929.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(456879/625000), (6358631/5000000), (5029143/2500000)⟩],
    .empty⟩

theorem checked1930 : row1930.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3574769/5000000), (12395277/10000000), (1964723/1000000)⟩],
    .empty⟩

theorem checked1931 : row1931.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed137 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1918, checked1918⟩
  | ⟨1, _⟩ => ⟨row1919, checked1919⟩
  | ⟨2, _⟩ => ⟨row1920, checked1920⟩
  | ⟨3, _⟩ => ⟨row1921, checked1921⟩
  | ⟨4, _⟩ => ⟨row1922, checked1922⟩
  | ⟨5, _⟩ => ⟨row1923, checked1923⟩
  | ⟨6, _⟩ => ⟨row1924, checked1924⟩
  | ⟨7, _⟩ => ⟨row1925, checked1925⟩
  | ⟨8, _⟩ => ⟨row1926, checked1926⟩
  | ⟨9, _⟩ => ⟨row1927, checked1927⟩
  | ⟨10, _⟩ => ⟨row1928, checked1928⟩
  | ⟨11, _⟩ => ⟨row1929, checked1929⟩
  | ⟨12, _⟩ => ⟨row1930, checked1930⟩
  | ⟨13, _⟩ => ⟨row1931, checked1931⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
