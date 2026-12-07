module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2323939/2000000), (1969987/1250000), (29609667/10000000)⟩],
    .empty⟩

theorem checked1820 : row1820.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row1821 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11571069/10000000), (15670847/10000000), (29461541/10000000)⟩],
    .empty⟩

theorem checked1821 : row1821.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row1822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11558633/10000000), (62099/40000), (14670933/5000000)⟩],
    .empty⟩

theorem checked1822 : row1822.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row1823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5760019/5000000), (1919297/1250000), (5839717/2000000)⟩],
    .empty⟩

theorem checked1823 : row1823.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row1824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11503597/10000000), (15208897/10000000), (14536013/5000000)⟩],
    .empty⟩

theorem checked1824 : row1824.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row1825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11448703/10000000), (15033603/10000000), (2891181/1000000)⟩],
    .empty⟩

theorem checked1825 : row1825.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row1826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11428339/10000000), (14894507/10000000), (7194661/2500000)⟩],
    .empty⟩

theorem checked1826 : row1826.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row1827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11382357/10000000), (14732677/10000000), (28622619/10000000)⟩],
    .empty⟩

theorem checked1827 : row1827.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row1828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5679079/5000000), (7297077/5000000), (14241537/5000000)⟩],
    .empty⟩

theorem checked1828 : row1828.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row1829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1413577/1250000), (1443323/1000000), (28321027/10000000)⟩],
    .empty⟩

theorem checked1829 : row1829.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row1830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11280683/10000000), (14295353/10000000), (14087673/5000000)⟩],
    .empty⟩

theorem checked1830 : row1830.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row1831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11216359/10000000), (14124483/10000000), (13999081/5000000)⟩],
    .empty⟩

theorem checked1831 : row1831.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row1832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1391409/1250000), (1748419/1250000), (6930483/2500000)⟩],
    .empty⟩

theorem checked1832 : row1832.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row1833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10984843/10000000), (13828459/10000000), (27337021/10000000)⟩],
    .empty⟩

theorem checked1833 : row1833.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed130 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[2]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1820, checked1820⟩
  | ⟨1, _⟩ => ⟨row1821, checked1821⟩
  | ⟨2, _⟩ => ⟨row1822, checked1822⟩
  | ⟨3, _⟩ => ⟨row1823, checked1823⟩
  | ⟨4, _⟩ => ⟨row1824, checked1824⟩
  | ⟨5, _⟩ => ⟨row1825, checked1825⟩
  | ⟨6, _⟩ => ⟨row1826, checked1826⟩
  | ⟨7, _⟩ => ⟨row1827, checked1827⟩
  | ⟨8, _⟩ => ⟨row1828, checked1828⟩
  | ⟨9, _⟩ => ⟨row1829, checked1829⟩
  | ⟨10, _⟩ => ⟨row1830, checked1830⟩
  | ⟨11, _⟩ => ⟨row1831, checked1831⟩
  | ⟨12, _⟩ => ⟨row1832, checked1832⟩
  | ⟨13, _⟩ => ⟨row1833, checked1833⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
