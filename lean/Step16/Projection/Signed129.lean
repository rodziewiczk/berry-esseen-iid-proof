module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12158091/10000000), (3083551/2000000), (957903/312500)⟩],
    .empty⟩

theorem checked1806 : row1806.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row1807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3036587/2500000), (192357/125000), (30552939/10000000)⟩],
    .empty⟩

theorem checked1807 : row1807.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row1808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6048463/5000000), (3057147/2000000), (15210483/5000000)⟩],
    .empty⟩

theorem checked1808 : row1808.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row1809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2416559/2000000), (15182757/10000000), (6063413/2000000)⟩],
    .empty⟩

theorem checked1809 : row1809.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row1810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12067483/10000000), (15079881/10000000), (3021121/1000000)⟩],
    .empty⟩

theorem checked1810 : row1810.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row1811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12027313/10000000), (3738573/2500000), (6016803/2000000)⟩],
    .empty⟩

theorem checked1811 : row1811.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row1812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12009673/10000000), (3712923/2500000), (29974369/10000000)⟩],
    .empty⟩

theorem checked1812 : row1812.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row1813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5995443/5000000), (14749219/10000000), (29862857/10000000)⟩],
    .empty⟩

theorem checked1813 : row1813.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row1814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5973749/5000000), (14624379/10000000), (5946067/2000000)⟩],
    .empty⟩

theorem checked1814 : row1814.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row1815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(745403/625000), (1452223/1000000), (29615199/10000000)⟩],
    .empty⟩

theorem checked1815 : row1815.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row1816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2967431/2500000), (14387163/10000000), (1178803/400000)⟩],
    .empty⟩

theorem checked1816 : row1816.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row1817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11836489/10000000), (892837/625000), (29328587/10000000)⟩],
    .empty⟩

theorem checked1817 : row1817.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row1818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(91744/78125), (3545947/2500000), (29049799/10000000)⟩],
    .empty⟩

theorem checked1818 : row1818.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row1819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(93009/80000), (878777/625000), (28749987/10000000)⟩],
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

end Sharp.Step16.Projection
