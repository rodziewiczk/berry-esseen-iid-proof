module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1876 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2515609/2500000), (8332003/5000000), (25201009/10000000)⟩],
    .empty⟩

theorem checked1876 : row1876.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row1877 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10031469/10000000), (3282883/2000000), (1253819/500000)⟩],
    .empty⟩

theorem checked1877 : row1877.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row1878 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10041047/10000000), (161493/100000), (24979139/10000000)⟩],
    .empty⟩

theorem checked1878 : row1878.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row1879 : ProjectionRecord :=
  ⟨.defect,
    [⟨(125207/125000), (3171293/2000000), (24846907/10000000)⟩],
    .empty⟩

theorem checked1879 : row1879.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row1880 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5007633/5000000), (15592223/10000000), (772743/312500)⟩],
    .empty⟩

theorem checked1880 : row1880.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row1881 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9980213/10000000), (956301/625000), (6143669/2500000)⟩],
    .empty⟩

theorem checked1881 : row1881.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row1882 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9968133/10000000), (3007573/2000000), (12217417/5000000)⟩],
    .empty⟩

theorem checked1882 : row1882.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row1883 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9906929/10000000), (14732941/10000000), (24249079/10000000)⟩],
    .empty⟩

theorem checked1883 : row1883.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row1884 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9856443/10000000), (7222691/5000000), (12033467/5000000)⟩],
    .empty⟩

theorem checked1884 : row1884.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row1885 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4914281/5000000), (3548813/2500000), (23898237/10000000)⟩],
    .empty⟩

theorem checked1885 : row1885.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row1886 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4876823/5000000), (13906703/10000000), (23686207/10000000)⟩,
     ⟨(1344431/2000000), (9236889/10000000), (14327931/10000000)⟩],
    .empty⟩

theorem checked1886 : row1886.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row1887 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1211043/1250000), (13632873/10000000), (2934671/1250000)⟩,
     ⟨(836773/1250000), (9066589/10000000), (14215461/10000000)⟩],
    .empty⟩

theorem checked1887 : row1887.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row1888 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4809189/5000000), (2672077/2000000), (23260211/10000000)⟩,
     ⟨(1332679/2000000), (278017/312500), (14095843/10000000)⟩],
    .empty⟩

theorem checked1888 : row1888.check Seed.band04.val.rho (Seed.band04.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row1889 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9438439/10000000), (13114361/10000000), (4549433/2000000)⟩],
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

end Sharp.Step15.Projection
