module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8044773/10000000), (16278179/10000000), (2486301/1000000)⟩],
    .empty⟩

theorem checked1876 : row1876.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row1877 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4012627/5000000), (16037031/10000000), (24746589/10000000)⟩],
    .empty⟩

theorem checked1877 : row1877.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row1878 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8032899/10000000), (15773317/10000000), (3081421/1250000)⟩],
    .empty⟩

theorem checked1878 : row1878.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row1879 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8016669/10000000), (1548657/1000000), (981007/400000)⟩],
    .empty⟩

theorem checked1879 : row1879.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row1880 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8015301/10000000), (7611873/5000000), (6101967/2500000)⟩],
    .empty⟩

theorem checked1880 : row1880.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row1881 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7990263/10000000), (14938383/10000000), (24260541/10000000)⟩],
    .empty⟩

theorem checked1881 : row1881.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row1882 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3989981/5000000), (7338439/5000000), (3015293/1250000)⟩],
    .empty⟩

theorem checked1882 : row1882.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row1883 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3967651/5000000), (224743/156250), (23944043/10000000)⟩],
    .empty⟩

theorem checked1883 : row1883.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row1884 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7897393/10000000), (7056157/5000000), (23767281/10000000)⟩],
    .empty⟩

theorem checked1884 : row1884.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row1885 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3937011/5000000), (1386361/1000000), (737499/312500)⟩],
    .empty⟩

theorem checked1885 : row1885.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row1886 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7817977/10000000), (1358301/1000000), (1462193/625000)⟩],
    .empty⟩

theorem checked1886 : row1886.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row1887 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3883863/5000000), (6657449/5000000), (2319129/1000000)⟩],
    .empty⟩

theorem checked1887 : row1887.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row1888 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7713577/10000000), (2609621/2000000), (11489527/5000000)⟩],
    .empty⟩

theorem checked1888 : row1888.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row1889 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7564299/10000000), (1600451/1250000), (4493063/2000000)⟩],
    .empty⟩

theorem checked1889 : row1889.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed134 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1876, checked1876⟩
  | ⟨1, _⟩ => ⟨row1877, checked1877⟩
  | ⟨2, _⟩ => ⟨row1878, checked1878⟩
  | ⟨3, _⟩ => ⟨row1879, checked1879⟩
  | ⟨4, _⟩ => ⟨row1880, checked1880⟩
  | ⟨5, _⟩ => ⟨row1881, checked1881⟩
  | ⟨6, _⟩ => ⟨row1882, checked1882⟩
  | ⟨7, _⟩ => ⟨row1883, checked1883⟩
  | ⟨8, _⟩ => ⟨row1884, checked1884⟩
  | ⟨9, _⟩ => ⟨row1885, checked1885⟩
  | ⟨10, _⟩ => ⟨row1886, checked1886⟩
  | ⟨11, _⟩ => ⟨row1887, checked1887⟩
  | ⟨12, _⟩ => ⟨row1888, checked1888⟩
  | ⟨13, _⟩ => ⟨row1889, checked1889⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
