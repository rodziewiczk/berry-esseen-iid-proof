module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1890 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1883363/2000000), (8351157/5000000), (24000727/10000000)⟩],
    .empty⟩

theorem checked1890 : row1890.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row1891 : ProjectionRecord :=
  ⟨.defect,
    [⟨(944061/1000000), (659131/400000), (2992499/1250000)⟩],
    .empty⟩

theorem checked1891 : row1891.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row1892 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9412529/10000000), (16149469/10000000), (11913207/5000000)⟩],
    .empty⟩

theorem checked1892 : row1892.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row1893 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9424483/10000000), (19833/12500), (23739251/10000000)⟩],
    .empty⟩

theorem checked1893 : row1893.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row1894 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9401847/10000000), (622209/400000), (4723009/2000000)⟩],
    .empty⟩

theorem checked1894 : row1894.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row1895 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1880373/2000000), (3054557/2000000), (11751389/5000000)⟩],
    .empty⟩

theorem checked1895 : row1895.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1170947/1250000), (374071/250000), (11677309/5000000)⟩],
    .empty⟩

theorem checked1896 : row1896.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9355711/10000000), (1835197/1250000), (23218637/10000000)⟩],
    .empty⟩

theorem checked1897 : row1897.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9294171/10000000), (14357877/10000000), (921389/400000)⟩],
    .empty⟩

theorem checked1898 : row1898.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1848561/2000000), (7029727/5000000), (2856659/1250000)⟩],
    .empty⟩

theorem checked1899 : row1899.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4606753/5000000), (13791589/10000000), (22684321/10000000)⟩,
     ⟨(3126091/5000000), (4475053/5000000), (13619879/10000000)⟩],
    .empty⟩

theorem checked1900 : row1900.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4568323/5000000), (6742449/5000000), (22470201/10000000)⟩,
     ⟨(777727/1250000), (8767073/10000000), (3376363/2500000)⟩],
    .empty⟩

theorem checked1901 : row1901.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(906889/1000000), (13193169/10000000), (22258243/10000000)⟩,
     ⟨(6190407/10000000), (8586649/10000000), (1338739/1000000)⟩],
    .empty⟩

theorem checked1902 : row1902.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1903 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8873201/10000000), (6451449/5000000), (21743563/10000000)⟩],
    .empty⟩

theorem checked1903 : row1903.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed135 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1890, checked1890⟩
  | ⟨1, _⟩ => ⟨row1891, checked1891⟩
  | ⟨2, _⟩ => ⟨row1892, checked1892⟩
  | ⟨3, _⟩ => ⟨row1893, checked1893⟩
  | ⟨4, _⟩ => ⟨row1894, checked1894⟩
  | ⟨5, _⟩ => ⟨row1895, checked1895⟩
  | ⟨6, _⟩ => ⟨row1896, checked1896⟩
  | ⟨7, _⟩ => ⟨row1897, checked1897⟩
  | ⟨8, _⟩ => ⟨row1898, checked1898⟩
  | ⟨9, _⟩ => ⟨row1899, checked1899⟩
  | ⟨10, _⟩ => ⟨row1900, checked1900⟩
  | ⟨11, _⟩ => ⟨row1901, checked1901⟩
  | ⟨12, _⟩ => ⟨row1902, checked1902⟩
  | ⟨13, _⟩ => ⟨row1903, checked1903⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
