module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5062779/5000000), (7774333/5000000), (29429787/10000000)⟩],
    .empty⟩

theorem checked1820 : row1820.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row1821 : ProjectionRecord :=
  ⟨.defect,
    [⟨(126077/125000), (7732223/5000000), (3660713/1250000)⟩],
    .empty⟩

theorem checked1821 : row1821.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row1822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(314841/312500), (3063807/2000000), (29166521/10000000)⟩],
    .empty⟩

theorem checked1822 : row1822.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row1823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5021523/5000000), (15153987/10000000), (1451301/500000)⟩],
    .empty⟩

theorem checked1823 : row1823.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row1824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5014127/5000000), (15014999/10000000), (28899921/10000000)⟩],
    .empty⟩

theorem checked1824 : row1824.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row1825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9983273/10000000), (7422357/5000000), (28743639/10000000)⟩],
    .empty⟩

theorem checked1825 : row1825.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row1826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9965009/10000000), (14706257/10000000), (14305451/5000000)⟩],
    .empty⟩

theorem checked1826 : row1826.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row1827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(620409/625000), (116381/80000), (2845753/1000000)⟩],
    .empty⟩

theorem checked1827 : row1827.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row1828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(990489/1000000), (7204873/5000000), (5663677/2000000)⟩],
    .empty⟩

theorem checked1828 : row1828.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row1829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9863247/10000000), (14251989/10000000), (28158933/10000000)⟩],
    .empty⟩

theorem checked1829 : row1829.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row1830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(983829/1000000), (14114761/10000000), (14006813/5000000)⟩],
    .empty⟩

theorem checked1830 : row1830.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row1831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4892447/5000000), (2789687/2000000), (6960053/2500000)⟩],
    .empty⟩

theorem checked1831 : row1831.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row1832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(606831/625000), (3452989/2500000), (13781997/5000000)⟩],
    .empty⟩

theorem checked1832 : row1832.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row1833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9581757/10000000), (1365617/1000000), (6795253/2500000)⟩],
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

end Sharp.Eighteen.Projection
