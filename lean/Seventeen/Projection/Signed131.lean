module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10259721/10000000), (15871697/10000000), (28378971/10000000)⟩],
    .empty⟩

theorem checked1834 : row1834.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row1835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1279077/1250000), (3150281/2000000), (1765043/625000)⟩],
    .empty⟩

theorem checked1835 : row1835.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row1836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10224393/10000000), (15572693/10000000), (3514581/1250000)⟩],
    .empty⟩

theorem checked1836 : row1836.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row1837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10179769/10000000), (7678627/5000000), (5591367/2000000)⟩],
    .empty⟩

theorem checked1837 : row1837.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row1838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(508307/500000), (15179253/10000000), (5564467/2000000)⟩],
    .empty⟩

theorem checked1838 : row1838.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row1839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10128631/10000000), (14980091/10000000), (27663643/10000000)⟩],
    .empty⟩

theorem checked1839 : row1839.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row1840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1263713/1250000), (14809933/10000000), (5503821/2000000)⟩],
    .empty⟩

theorem checked1840 : row1840.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row1841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5028053/5000000), (14606473/10000000), (13670469/5000000)⟩],
    .empty⟩

theorem checked1841 : row1841.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row1842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10032013/10000000), (7218519/5000000), (6796707/2500000)⟩],
    .empty⟩

theorem checked1842 : row1842.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row1843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9984569/10000000), (1424623/1000000), (27009449/10000000)⟩],
    .empty⟩

theorem checked1843 : row1843.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row1844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(993483/1000000), (7028057/5000000), (6706937/2500000)⟩],
    .empty⟩

theorem checked1844 : row1844.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row1845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2475817/2500000), (1736001/1250000), (833127/312500)⟩],
    .empty⟩

theorem checked1845 : row1845.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row1846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9804543/10000000), (6844437/5000000), (26374179/10000000)⟩],
    .empty⟩

theorem checked1846 : row1846.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row1847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1929767/2000000), (6750409/5000000), (25927817/10000000)⟩],
    .empty⟩

theorem checked1847 : row1847.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed131 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[3]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1834, checked1834⟩
  | ⟨1, _⟩ => ⟨row1835, checked1835⟩
  | ⟨2, _⟩ => ⟨row1836, checked1836⟩
  | ⟨3, _⟩ => ⟨row1837, checked1837⟩
  | ⟨4, _⟩ => ⟨row1838, checked1838⟩
  | ⟨5, _⟩ => ⟨row1839, checked1839⟩
  | ⟨6, _⟩ => ⟨row1840, checked1840⟩
  | ⟨7, _⟩ => ⟨row1841, checked1841⟩
  | ⟨8, _⟩ => ⟨row1842, checked1842⟩
  | ⟨9, _⟩ => ⟨row1843, checked1843⟩
  | ⟨10, _⟩ => ⟨row1844, checked1844⟩
  | ⟨11, _⟩ => ⟨row1845, checked1845⟩
  | ⟨12, _⟩ => ⟨row1846, checked1846⟩
  | ⟨13, _⟩ => ⟨row1847, checked1847⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
