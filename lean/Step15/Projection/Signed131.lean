module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2384733/2000000), (16134017/10000000), (28603203/10000000)⟩],
    .empty⟩

theorem checked1834 : row1834.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row1835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11889399/10000000), (4002367/2500000), (5692253/2000000)⟩],
    .empty⟩

theorem checked1835 : row1835.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row1836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11880369/10000000), (7914911/5000000), (7084107/2500000)⟩],
    .empty⟩

theorem checked1836 : row1836.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row1837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2956113/2500000), (3121737/2000000), (7042941/2500000)⟩],
    .empty⟩

theorem checked1837 : row1837.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row1838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11809269/10000000), (61719/40000), (28036533/10000000)⟩],
    .empty⟩

theorem checked1838 : row1838.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row1839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5881623/5000000), (1522473/1000000), (6968599/2500000)⟩],
    .empty⟩

theorem checked1839 : row1839.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row1840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11742029/10000000), (15046607/10000000), (27729183/10000000)⟩],
    .empty⟩

theorem checked1840 : row1840.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row1841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11675933/10000000), (14836697/10000000), (3443291/1250000)⟩],
    .empty⟩

theorem checked1841 : row1841.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row1842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2912207/2500000), (7333189/5000000), (27391599/10000000)⟩],
    .empty⟩

theorem checked1842 : row1842.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row1843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11591567/10000000), (3617917/2500000), (340137/125000)⟩],
    .empty⟩

theorem checked1843 : row1843.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row1844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1153173/1000000), (7138841/5000000), (27026059/10000000)⟩],
    .empty⟩

theorem checked1844 : row1844.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row1845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11496109/10000000), (14108677/10000000), (2685783/1000000)⟩],
    .empty⟩

theorem checked1845 : row1845.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row1846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5689373/5000000), (13904159/10000000), (13283881/5000000)⟩],
    .empty⟩

theorem checked1846 : row1846.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row1847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11198413/10000000), (1371229/1000000), (26119187/10000000)⟩],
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

end Sharp.Step15.Projection
