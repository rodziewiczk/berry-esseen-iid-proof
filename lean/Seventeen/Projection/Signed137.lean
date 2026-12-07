module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1741049/2500000), (16448287/10000000), (427759/200000)⟩],
    .empty⟩

theorem checked1918 : row1918.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(437169/625000), (16201287/10000000), (2137509/1000000)⟩],
    .empty⟩

theorem checked1919 : row1919.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7019519/10000000), (15886301/10000000), (21344741/10000000)⟩],
    .empty⟩

theorem checked1920 : row1920.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3501491/5000000), (970587/625000), (21260737/10000000)⟩],
    .empty⟩

theorem checked1921 : row1921.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1403217/2000000), (1901751/1250000), (21197063/10000000)⟩],
    .empty⟩

theorem checked1922 : row1922.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3500703/5000000), (23797/16000), (21095039/10000000)⟩],
    .empty⟩

theorem checked1923 : row1923.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1400511/2000000), (14558103/10000000), (10499873/5000000)⟩],
    .empty⟩

theorem checked1924 : row1924.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1925 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1744021/2500000), (2843639/2000000), (20867429/10000000)⟩],
    .empty⟩

theorem checked1925 : row1925.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6965247/10000000), (43451/31250), (5185577/2500000)⟩],
    .empty⟩

theorem checked1926 : row1926.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3457391/5000000), (6782157/5000000), (20569109/10000000)⟩],
    .empty⟩

theorem checked1927 : row1927.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(858863/1250000), (1655049/1250000), (20394723/10000000)⟩],
    .empty⟩

theorem checked1928 : row1928.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6842443/10000000), (6470697/5000000), (20228219/10000000)⟩],
    .empty⟩

theorem checked1929 : row1929.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6776217/10000000), (6303621/5000000), (800669/400000)⟩],
    .empty⟩

theorem checked1930 : row1930.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3313427/5000000), (98297/80000), (3909713/2000000)⟩],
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

end Sharp.Seventeen.Projection
