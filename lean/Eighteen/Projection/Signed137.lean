module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1621853/2500000), (8169627/5000000), (10644271/5000000)⟩],
    .empty⟩

theorem checked1918 : row1918.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(130323/200000), (16092673/10000000), (21276559/10000000)⟩],
    .empty⟩

theorem checked1919 : row1919.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6539517/10000000), (7888997/5000000), (21247043/10000000)⟩],
    .empty⟩

theorem checked1920 : row1920.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6525729/10000000), (15423407/10000000), (21165667/10000000)⟩],
    .empty⟩

theorem checked1921 : row1921.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(102157/156250), (15108327/10000000), (21102733/10000000)⟩],
    .empty⟩

theorem checked1922 : row1922.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6525381/10000000), (7384547/5000000), (2625327/1250000)⟩],
    .empty⟩

theorem checked1923 : row1923.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1631607/2500000), (7227191/5000000), (20907977/10000000)⟩],
    .empty⟩

theorem checked1924 : row1924.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1925 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6502629/10000000), (3529029/2500000), (20777461/10000000)⟩],
    .empty⟩

theorem checked1925 : row1925.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6492377/10000000), (107854/78125), (5163229/2500000)⟩],
    .empty⟩

theorem checked1926 : row1926.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(402911/625000), (168361/125000), (10241019/5000000)⟩],
    .empty⟩

theorem checked1927 : row1927.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6406341/10000000), (1643319/1250000), (203093/100000)⟩],
    .empty⟩

theorem checked1928 : row1928.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3189741/5000000), (401497/312500), (10071631/5000000)⟩],
    .empty⟩

theorem checked1929 : row1929.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3159407/5000000), (3129013/2500000), (4983491/2500000)⟩],
    .empty⟩

theorem checked1930 : row1930.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1931 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3089561/5000000), (12197539/10000000), (9733413/5000000)⟩],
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

end Sharp.Eighteen.Projection
