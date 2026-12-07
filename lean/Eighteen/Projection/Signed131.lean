module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9597337/10000000), (3943283/2500000), (14147353/5000000)⟩],
    .empty⟩

theorem checked1834 : row1834.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 0 := by decide +kernel

def row1835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4786433/5000000), (1956813/1250000), (28157841/10000000)⟩],
    .empty⟩

theorem checked1835 : row1835.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 1 := by decide +kernel

def row1836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1913/2000), (15476153/10000000), (3504263/1250000)⟩],
    .empty⟩

theorem checked1836 : row1836.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 2 := by decide +kernel

def row1837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4762313/5000000), (15263029/10000000), (5575249/2000000)⟩],
    .empty⟩

theorem checked1837 : row1837.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 3 := by decide +kernel

def row1838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(594479/625000), (15085389/10000000), (3467753/1250000)⟩],
    .empty⟩

theorem checked1838 : row1838.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 4 := by decide +kernel

def row1839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9477353/10000000), (14891557/10000000), (27584667/10000000)⟩],
    .empty⟩

theorem checked1839 : row1839.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 5 := by decide +kernel

def row1840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4729699/5000000), (14721739/10000000), (6860097/2500000)⟩],
    .empty⟩

theorem checked1840 : row1840.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 6 := by decide +kernel

def row1841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9410549/10000000), (7260243/5000000), (6816027/2500000)⟩],
    .empty⟩

theorem checked1841 : row1841.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 7 := by decide +kernel

def row1842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(375509/400000), (14351393/10000000), (6777559/2500000)⟩],
    .empty⟩

theorem checked1842 : row1842.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 8 := by decide +kernel

def row1843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9344023/10000000), (14162107/10000000), (673353/250000)⟩],
    .empty⟩

theorem checked1843 : row1843.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 9 := by decide +kernel

def row1844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1859629/2000000), (27947/20000), (26753661/10000000)⟩],
    .empty⟩

theorem checked1844 : row1844.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 10 := by decide +kernel

def row1845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9268287/10000000), (6902871/5000000), (26586187/10000000)⟩],
    .empty⟩

theorem checked1845 : row1845.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 11 := by decide +kernel

def row1846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9176853/10000000), (6804391/5000000), (26301993/10000000)⟩],
    .empty⟩

theorem checked1846 : row1846.check Seed.band04.val.rho (Seed.band04.val.signs[3]'(by decide +kernel)) 12 := by decide +kernel

def row1847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2257757/2500000), (13422209/10000000), (12928251/5000000)⟩],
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

end Sharp.Eighteen.Projection
