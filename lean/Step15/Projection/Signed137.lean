module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1918 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1636997/2000000), (16741667/10000000), (5415087/2500000)⟩],
    .empty⟩

theorem checked1918 : row1918.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row1919 : ProjectionRecord :=
  ⟨.defect,
    [⟨(328921/400000), (16489069/10000000), (169171/78125)⟩],
    .empty⟩

theorem checked1919 : row1919.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row1920 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4127431/5000000), (808671/500000), (10815243/5000000)⟩],
    .empty⟩

theorem checked1920 : row1920.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row1921 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1646873/2000000), (15811013/10000000), (21549531/10000000)⟩],
    .empty⟩

theorem checked1921 : row1921.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row1922 : ProjectionRecord :=
  ⟨.defect,
    [⟨(66027/80000), (7747503/5000000), (21493873/10000000)⟩],
    .empty⟩

theorem checked1922 : row1922.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row1923 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8265827/10000000), (7589539/5000000), (21422587/10000000)⟩],
    .empty⟩

theorem checked1923 : row1923.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row1924 : ProjectionRecord :=
  ⟨.defect,
    [⟨(51519/62500), (14834501/10000000), (21310991/10000000)⟩],
    .empty⟩

theorem checked1924 : row1924.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row1925 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8242237/10000000), (14519339/10000000), (5302477/2500000)⟩],
    .empty⟩

theorem checked1925 : row1925.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row1926 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8206441/10000000), (3544043/2500000), (21069837/10000000)⟩],
    .empty⟩

theorem checked1926 : row1926.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row1927 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8148581/10000000), (13820233/10000000), (20902631/10000000)⟩],
    .empty⟩

theorem checked1927 : row1927.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row1928 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4063973/5000000), (13519669/10000000), (4152021/2000000)⟩,
     ⟨(5351551/10000000), (4186233/5000000), (12300941/10000000)⟩],
    .empty⟩

theorem checked1928 : row1928.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row1929 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8073007/10000000), (2638581/2000000), (2058049/1000000)⟩,
     ⟨(5317777/10000000), (8174307/10000000), (2436067/2000000)⟩],
    .empty⟩

theorem checked1929 : row1929.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row1930 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7997553/10000000), (12853431/10000000), (10188063/5000000)⟩,
     ⟨(5279903/10000000), (1594793/2000000), (48201/40000)⟩],
    .empty⟩

theorem checked1930 : row1930.check Seed.band04.val.rho (Seed.band04.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row1931 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(489401/625000), (783097/625000), (9961759/5000000)⟩],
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

end Sharp.Step15.Projection
