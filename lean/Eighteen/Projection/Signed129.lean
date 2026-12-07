module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10608803/10000000), (761163/500000), (30481893/10000000)⟩],
    .empty⟩

theorem checked1806 : row1806.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row1807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(52991/50000), (7597841/5000000), (15191141/5000000)⟩],
    .empty⟩

theorem checked1807 : row1807.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row1808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2639523/2500000), (3774471/2500000), (15127057/5000000)⟩],
    .empty⟩

theorem checked1808 : row1808.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row1809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(84363/80000), (7497703/5000000), (15075269/5000000)⟩],
    .empty⟩

theorem checked1809 : row1809.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row1810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5265807/5000000), (14893033/10000000), (15022501/5000000)⟩],
    .empty⟩

theorem checked1810 : row1810.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row1811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5249161/5000000), (14770497/10000000), (1496017/500000)⟩],
    .empty⟩

theorem checked1811 : row1811.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row1812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4193/4000), (36671/25000), (7452749/2500000)⟩],
    .empty⟩

theorem checked1812 : row1812.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row1813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5232831/5000000), (14566433/10000000), (29699779/10000000)⟩],
    .empty⟩

theorem checked1813 : row1813.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row1814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5214747/5000000), (1444461/1000000), (5913947/2000000)⟩],
    .empty⟩

theorem checked1814 : row1814.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row1815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10410657/10000000), (1792871/1250000), (29454879/10000000)⟩],
    .empty⟩

theorem checked1815 : row1815.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row1816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10364011/10000000), (14212287/10000000), (29313409/10000000)⟩],
    .empty⟩

theorem checked1816 : row1816.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row1817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5167189/5000000), (14111021/10000000), (14586063/5000000)⟩],
    .empty⟩

theorem checked1817 : row1817.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row1818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1281443/1250000), (7004963/5000000), (28893189/10000000)⟩],
    .empty⟩

theorem checked1818 : row1818.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row1819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1014999/1000000), (13889519/10000000), (7148841/2500000)⟩],
    .empty⟩

theorem checked1819 : row1819.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed129 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1806, checked1806⟩
  | ⟨1, _⟩ => ⟨row1807, checked1807⟩
  | ⟨2, _⟩ => ⟨row1808, checked1808⟩
  | ⟨3, _⟩ => ⟨row1809, checked1809⟩
  | ⟨4, _⟩ => ⟨row1810, checked1810⟩
  | ⟨5, _⟩ => ⟨row1811, checked1811⟩
  | ⟨6, _⟩ => ⟨row1812, checked1812⟩
  | ⟨7, _⟩ => ⟨row1813, checked1813⟩
  | ⟨8, _⟩ => ⟨row1814, checked1814⟩
  | ⟨9, _⟩ => ⟨row1815, checked1815⟩
  | ⟨10, _⟩ => ⟨row1816, checked1816⟩
  | ⟨11, _⟩ => ⟨row1817, checked1817⟩
  | ⟨12, _⟩ => ⟨row1818, checked1818⟩
  | ⟨13, _⟩ => ⟨row1819, checked1819⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
