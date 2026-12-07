module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5513083/5000000), (15990263/10000000), (7120077/2500000)⟩],
    .empty⟩

theorem checked1834 : row1834.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row1835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(687241/625000), (7934009/5000000), (221409/78125)⟩],
    .empty⟩

theorem checked1835 : row1835.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row1836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2197449/2000000), (196111/125000), (28215951/10000000)⟩],
    .empty⟩

theorem checked1836 : row1836.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row1837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2734381/2500000), (1933849/1250000), (28053891/10000000)⟩],
    .empty⟩

theorem checked1837 : row1837.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row1838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10923157/10000000), (3058473/2000000), (27919059/10000000)⟩],
    .empty⟩

theorem checked1838 : row1838.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row1839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10881807/10000000), (15089589/10000000), (27758791/10000000)⟩],
    .empty⟩

theorem checked1839 : row1839.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row1840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(54309/50000), (7458149/5000000), (13806973/5000000)⟩],
    .empty⟩

theorem checked1840 : row1840.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row1841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10802541/10000000), (14710309/10000000), (27433607/10000000)⟩],
    .empty⟩

theorem checked1841 : row1841.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row1842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10777029/10000000), (1454047/1000000), (1704951/625000)⟩],
    .empty⟩

theorem checked1842 : row1842.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row1843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10725133/10000000), (14347873/10000000), (5420069/2000000)⟩],
    .empty⟩

theorem checked1843 : row1843.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row1844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1067081/1000000), (14155983/10000000), (26917181/10000000)⟩],
    .empty⟩

theorem checked1844 : row1844.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row1845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(531867/500000), (6993733/5000000), (417957/156250)⟩],
    .empty⟩

theorem checked1845 : row1845.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row1846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5265041/5000000), (2757167/2000000), (13230711/5000000)⟩],
    .empty⟩

theorem checked1846 : row1846.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row1847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10362993/10000000), (13596033/10000000), (13007021/5000000)⟩],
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

end Sharp.Step16.Projection
