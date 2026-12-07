module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1890 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8676639/10000000), (8273707/5000000), (23863283/10000000)⟩],
    .empty⟩

theorem checked1890 : row1890.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row1891 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2174701/2500000), (8162003/5000000), (11901769/5000000)⟩],
    .empty⟩

theorem checked1891 : row1891.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row1892 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4337611/5000000), (15998307/10000000), (2961653/1250000)⟩],
    .empty⟩

theorem checked1892 : row1892.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row1893 : ProjectionRecord :=
  ⟨.defect,
    [⟨(271447/312500), (15715767/10000000), (23606947/10000000)⟩],
    .empty⟩

theorem checked1893 : row1893.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row1894 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2166739/2500000), (3081387/2000000), (23485197/10000000)⟩],
    .empty⟩

theorem checked1894 : row1894.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row1895 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8666869/10000000), (15125031/10000000), (23373723/10000000)⟩],
    .empty⟩

theorem checked1895 : row1895.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row1896 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8636599/10000000), (14817413/10000000), (232279/100000)⟩],
    .empty⟩

theorem checked1896 : row1896.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row1897 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4312699/5000000), (14536697/10000000), (5773157/2500000)⟩],
    .empty⟩

theorem checked1897 : row1897.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row1898 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4285241/5000000), (3554571/2500000), (22911641/10000000)⟩],
    .empty⟩

theorem checked1898 : row1898.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row1899 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4262101/5000000), (1740683/1250000), (355193/156250)⟩],
    .empty⟩

theorem checked1899 : row1899.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row1900 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1699341/2000000), (13658149/10000000), (22563987/10000000)⟩],
    .empty⟩

theorem checked1900 : row1900.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row1901 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2106863/2500000), (6677243/5000000), (22352657/10000000)⟩],
    .empty⟩

theorem checked1901 : row1901.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row1902 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4182907/5000000), (1633123/1250000), (2767839/1250000)⟩],
    .empty⟩

theorem checked1902 : row1902.check Seed.band04.val.rho (Seed.band04.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row1903 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1636901/2000000), (1597117/1250000), (21629277/10000000)⟩],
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

end Sharp.Step16.Projection
