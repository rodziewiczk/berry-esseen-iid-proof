module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1904 : ProjectionRecord :=
  ⟨.defect,
    [⟨(550419/625000), (16776109/10000000), (22858101/10000000)⟩],
    .empty⟩

theorem checked1904 : row1904.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row1905 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2209289/2500000), (2066387/1250000), (713149/312500)⟩],
    .empty⟩

theorem checked1905 : row1905.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row1906 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8861449/10000000), (16226547/10000000), (22768203/10000000)⟩],
    .empty⟩

theorem checked1906 : row1906.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row1907 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8833519/10000000), (1984523/1250000), (22660821/10000000)⟩],
    .empty⟩

theorem checked1907 : row1907.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row1908 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8845261/10000000), (15572089/10000000), (22579291/10000000)⟩],
    .empty⟩

theorem checked1908 : row1908.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row1909 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1764407/2000000), (3047967/2000000), (11229547/5000000)⟩],
    .empty⟩

theorem checked1909 : row1909.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row1910 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4410539/5000000), (3734199/2500000), (11175039/5000000)⟩],
    .empty⟩

theorem checked1910 : row1910.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row1911 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8785427/10000000), (14606211/10000000), (22203639/10000000)⟩],
    .empty⟩

theorem checked1911 : row1911.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row1912 : ProjectionRecord :=
  ⟨.defect,
    [⟨(877181/1000000), (447027/312500), (5517173/2500000)⟩],
    .empty⟩

theorem checked1912 : row1912.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row1913 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4354067/5000000), (55861/40000), (10942073/5000000)⟩],
    .empty⟩

theorem checked1913 : row1913.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row1914 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8654253/10000000), (6825473/5000000), (10850637/5000000)⟩,
     ⟨(5804167/10000000), (1733499/2000000), (12969541/10000000)⟩],
    .empty⟩

theorem checked1914 : row1914.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row1915 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8580157/10000000), (6662071/5000000), (1343429/625000)⟩,
     ⟨(1441907/2500000), (8473611/10000000), (12838341/10000000)⟩],
    .empty⟩

theorem checked1915 : row1915.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row1916 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8541977/10000000), (2607789/2000000), (5328171/2500000)⟩,
     ⟨(358503/625000), (8284969/10000000), (12724741/10000000)⟩],
    .empty⟩

theorem checked1916 : row1916.check Seed.band04.val.rho (Seed.band04.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row1917 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4179963/5000000), (12728907/10000000), (20826957/10000000)⟩],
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

end Sharp.Step15.Projection
