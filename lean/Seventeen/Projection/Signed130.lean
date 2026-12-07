module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1352341/1250000), (7822257/5000000), (5902287/2000000)⟩],
    .empty⟩

theorem checked1820 : row1820.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row1821 : ProjectionRecord :=
  ⟨.defect,
    [⟨(336723/312500), (7779021/5000000), (917671/312500)⟩],
    .empty⟩

theorem checked1821 : row1821.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row1822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10763323/10000000), (7706159/5000000), (5849213/2000000)⟩],
    .empty⟩

theorem checked1822 : row1822.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row1823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2682101/2500000), (15243789/10000000), (909509/312500)⟩],
    .empty⟩

theorem checked1823 : row1823.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row1824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1071283/1000000), (15102713/10000000), (28977979/10000000)⟩],
    .empty⟩

theorem checked1824 : row1824.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row1825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5331667/5000000), (14930273/10000000), (28819869/10000000)⟩],
    .empty⟩

theorem checked1825 : row1825.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row1826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10644077/10000000), (14791523/10000000), (5737387/2000000)⟩],
    .empty⟩

theorem checked1826 : row1826.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row1827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10602187/10000000), (7315711/5000000), (28532347/10000000)⟩],
    .empty⟩

theorem checked1827 : row1827.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row1828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10579331/10000000), (226457/156250), (28393019/10000000)⟩],
    .empty⟩

theorem checked1828 : row1828.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row1829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10534083/10000000), (3583509/2500000), (28232377/10000000)⟩],
    .empty⟩

theorem checked1829 : row1829.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row1830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5253861/5000000), (14196511/10000000), (28086899/10000000)⟩],
    .empty⟩

theorem checked1830 : row1830.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row1831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5224667/5000000), (1402807/1000000), (27911733/10000000)⟩],
    .empty⟩

theorem checked1831 : row1831.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row1832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1296159/1250000), (3472823/2500000), (6908877/2500000)⟩],
    .empty⟩

theorem checked1832 : row1832.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row1833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2558241/2500000), (42919/31250), (27251637/10000000)⟩],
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

end Sharp.Seventeen.Projection
