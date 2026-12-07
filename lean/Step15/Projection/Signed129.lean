module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13126829/10000000), (7775639/5000000), (30766457/10000000)⟩],
    .empty⟩

theorem checked1806 : row1806.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row1807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1639303/1250000), (15521773/10000000), (15333137/5000000)⟩],
    .empty⟩

theorem checked1807 : row1807.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row1808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6529411/5000000), (7706201/5000000), (30531941/10000000)⟩],
    .empty⟩

theorem checked1808 : row1808.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row1809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13043863/10000000), (612303/400000), (30427827/10000000)⟩],
    .empty⟩

theorem checked1809 : row1809.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row1810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6513821/5000000), (15204373/10000000), (7580441/2500000)⟩],
    .empty⟩

theorem checked1810 : row1810.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row1811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12982897/10000000), (15076831/10000000), (15096469/5000000)⟩],
    .empty⟩

theorem checked1811 : row1811.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row1812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2592837/2000000), (7486953/5000000), (3760387/1250000)⟩],
    .empty⟩

theorem checked1812 : row1812.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row1813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2588849/2000000), (2974221/2000000), (29971391/10000000)⟩],
    .empty⟩

theorem checked1813 : row1813.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row1814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(161201/125000), (2948867/2000000), (1193491/400000)⟩],
    .empty⟩

theorem checked1814 : row1814.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row1815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(321843/250000), (7320929/5000000), (29721957/10000000)⟩],
    .empty⟩

theorem checked1815 : row1815.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row1816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3202589/2500000), (14504079/10000000), (29574563/10000000)⟩],
    .empty⟩

theorem checked1816 : row1816.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row1817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12774973/10000000), (14401981/10000000), (29432943/10000000)⟩],
    .empty⟩

theorem checked1817 : row1817.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row1818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12675453/10000000), (14300047/10000000), (14577131/5000000)⟩],
    .empty⟩

theorem checked1818 : row1818.check Seed.band04.val.rho (Seed.band04.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row1819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3137137/2500000), (14174799/10000000), (28853179/10000000)⟩],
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

end Sharp.Step15.Projection
