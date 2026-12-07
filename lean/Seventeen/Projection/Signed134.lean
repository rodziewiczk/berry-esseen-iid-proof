module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(43081/50000), (16383859/10000000), (3119441/1250000)⟩],
    .empty⟩

theorem checked1876 : row1876.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row1877 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8593637/10000000), (8070133/5000000), (12418377/5000000)⟩],
    .empty⟩

theorem checked1877 : row1877.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row1878 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1720367/2000000), (7938081/5000000), (1546311/625000)⟩],
    .empty⟩

theorem checked1878 : row1878.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row1879 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8583429/10000000), (15587697/10000000), (6153273/2500000)⟩],
    .empty⟩

theorem checked1879 : row1879.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row1880 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8582069/10000000), (3831119/2500000), (24495281/10000000)⟩],
    .empty⟩

theorem checked1880 : row1880.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row1881 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4277169/5000000), (469919/312500), (12173169/5000000)⟩],
    .empty⟩

theorem checked1881 : row1881.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row1882 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4271751/5000000), (7387749/5000000), (4841537/2000000)⟩],
    .empty⟩

theorem checked1882 : row1882.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row1883 : ProjectionRecord :=
  ⟨.defect,
    [⟨(265447/312500), (3619101/2500000), (12013621/5000000)⟩],
    .empty⟩

theorem checked1883 : row1883.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row1884 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8452947/10000000), (14203087/10000000), (5962243/2500000)⟩],
    .empty⟩

theorem checked1884 : row1884.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row1885 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8428243/10000000), (13953983/10000000), (11840637/5000000)⟩],
    .empty⟩

theorem checked1885 : row1885.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row1886 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8366979/10000000), (13671083/10000000), (11737169/5000000)⟩],
    .empty⟩

theorem checked1886 : row1886.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row1887 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1662511/2000000), (167517/125000), (2908641/1250000)⟩],
    .empty⟩

theorem checked1887 : row1887.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row1888 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4127003/5000000), (13132963/10000000), (23055513/10000000)⟩],
    .empty⟩

theorem checked1888 : row1888.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row1889 : ProjectionRecord :=
  ⟨.defect,
    [⟨(404787/500000), (2577607/2000000), (176109/78125)⟩],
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

end Sharp.Seventeen.Projection
