module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1890 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8049039/10000000), (8209637/5000000), (23749693/10000000)⟩],
    .empty⟩

theorem checked1890 : row1890.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row1891 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1008723/1250000), (16196393/10000000), (23690773/10000000)⟩],
    .empty⟩

theorem checked1891 : row1891.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row1892 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8049799/10000000), (7936701/5000000), (2947909/1250000)⟩],
    .empty⟩

theorem checked1892 : row1892.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row1893 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4030063/5000000), (7795653/5000000), (5874433/2500000)⟩],
    .empty⟩

theorem checked1893 : row1893.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row1894 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8043387/10000000), (1528447/1000000), (23378057/10000000)⟩],
    .empty⟩

theorem checked1894 : row1894.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row1895 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4021611/5000000), (1875377/1250000), (11633623/5000000)⟩],
    .empty⟩

theorem checked1895 : row1895.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1603241/2000000), (7348691/5000000), (23123397/10000000)⟩],
    .empty⟩

theorem checked1896 : row1896.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8005601/10000000), (1802141/1250000), (22988717/10000000)⟩],
    .empty⟩

theorem checked1897 : row1897.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7956151/10000000), (14106049/10000000), (22810259/10000000)⟩],
    .empty⟩

theorem checked1898 : row1898.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3957033/5000000), (1726891/1250000), (28291/12500)⟩],
    .empty⟩

theorem checked1899 : row1899.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7888163/10000000), (13548279/10000000), (702029/312500)⟩],
    .empty⟩

theorem checked1900 : row1900.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3912619/5000000), (13247253/10000000), (5564003/2500000)⟩],
    .empty⟩

theorem checked1901 : row1901.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3884353/5000000), (12959647/10000000), (2204777/1000000)⟩],
    .empty⟩

theorem checked1902 : row1902.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3799879/5000000), (12673491/10000000), (5383851/2500000)⟩],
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

end Sharp.Seventeen.Projection
