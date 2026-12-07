module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1890 : ProjectionRecord :=
  ⟨.defect,
    [⟨(751009/1000000), (3262491/2000000), (4731011/2000000)⟩],
    .empty⟩

theorem checked1890 : row1890.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row1891 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3764793/5000000), (8045009/5000000), (11798413/5000000)⟩],
    .empty⟩

theorem checked1891 : row1891.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row1892 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7512513/10000000), (15769407/10000000), (23491767/10000000)⟩],
    .empty⟩

theorem checked1892 : row1892.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row1893 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3761091/5000000), (15487687/10000000), (182866/78125)⟩],
    .empty⟩

theorem checked1893 : row1893.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row1894 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7507541/10000000), (94891/62500), (4657787/2000000)⟩],
    .empty⟩

theorem checked1894 : row1894.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row1895 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1501463/2000000), (931343/625000), (23178681/10000000)⟩],
    .empty⟩

theorem checked1895 : row1895.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7482967/10000000), (912347/625000), (23036511/10000000)⟩],
    .empty⟩

theorem checked1896 : row1896.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7472901/10000000), (3579423/2500000), (2290233/1000000)⟩],
    .empty⟩

theorem checked1897 : row1897.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3714011/5000000), (3503217/2500000), (11363037/5000000)⟩],
    .empty⟩

theorem checked1898 : row1898.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3694721/5000000), (3430893/2500000), (2255017/1000000)⟩],
    .empty⟩

theorem checked1899 : row1899.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3682479/5000000), (6728561/5000000), (4476543/2000000)⟩],
    .empty⟩

theorem checked1900 : row1900.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3653683/5000000), (1644801/1250000), (22175903/10000000)⟩],
    .empty⟩

theorem checked1901 : row1901.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1813787/2500000), (12872423/10000000), (21969109/10000000)⟩],
    .empty⟩

theorem checked1902 : row1902.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3548469/5000000), (12587883/10000000), (21457667/10000000)⟩],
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

end Sharp.Eighteen.Projection
