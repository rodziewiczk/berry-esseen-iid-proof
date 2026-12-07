module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2265627/2000000), (7655307/5000000), (30559449/10000000)⟩],
    .empty⟩

theorem checked1806 : row1806.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row1807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1131699/1000000), (3820709/2500000), (30459681/10000000)⟩],
    .empty⟩

theorem checked1807 : row1807.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row1808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(225453/200000), (3036593/2000000), (1895609/625000)⟩],
    .empty⟩

theorem checked1808 : row1808.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row1809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5629631/5000000), (7540129/5000000), (1511301/500000)⟩],
    .empty⟩

theorem checked1809 : row1809.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row1810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5622383/5000000), (2995531/2000000), (15060169/5000000)⟩],
    .empty⟩

theorem checked1810 : row1810.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row1811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11208351/10000000), (3713429/2500000), (5998903/2000000)⟩],
    .empty⟩

theorem checked1811 : row1811.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row1812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2797917/2500000), (14751389/10000000), (29885033/10000000)⟩],
    .empty⟩

theorem checked1812 : row1812.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row1813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11173909/10000000), (1464919/1000000), (29773681/10000000)⟩],
    .empty⟩

theorem checked1813 : row1813.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row1814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1391807/1250000), (7262991/5000000), (14821251/5000000)⟩],
    .empty⟩

theorem checked1814 : row1814.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row1815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11114573/10000000), (3606027/2500000), (29527517/10000000)⟩],
    .empty⟩

theorem checked1815 : row1815.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row1816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2212667/2000000), (14291387/10000000), (587687/200000)⟩],
    .empty⟩

theorem checked1816 : row1816.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row1817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2758001/2500000), (1418989/1000000), (7310743/2500000)⟩],
    .empty⟩

theorem checked1817 : row1817.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row1818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10944267/10000000), (14088561/10000000), (28964101/10000000)⟩],
    .empty⟩

theorem checked1818 : row1818.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row1819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1354439/1250000), (13966801/10000000), (28665363/10000000)⟩],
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

end Sharp.Seventeen.Projection
