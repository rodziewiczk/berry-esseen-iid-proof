module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12556169/10000000), (7949951/5000000), (29728859/10000000)⟩],
    .empty⟩

theorem checked1820 : row1820.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 0 := by decide +kernel

def row1821 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12501419/10000000), (3951971/2500000), (7394557/2500000)⟩],
    .empty⟩

theorem checked1821 : row1821.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 1 := by decide +kernel

def row1822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6244147/5000000), (15661343/10000000), (29458231/10000000)⟩],
    .empty⟩

theorem checked1822 : row1822.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 2 := by decide +kernel

def row1823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12445213/10000000), (15488793/10000000), (29313163/10000000)⟩],
    .empty⟩

theorem checked1823 : row1823.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 3 := by decide +kernel

def row1824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12427807/10000000), (3835717/2500000), (228018/78125)⟩],
    .empty⟩

theorem checked1824 : row1824.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 4 := by decide +kernel

def row1825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(98931/80000), (15159397/10000000), (29023647/10000000)⟩],
    .empty⟩

theorem checked1825 : row1825.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 5 := by decide +kernel

def row1826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3086193/2500000), (15019887/10000000), (28890203/10000000)⟩],
    .empty⟩

theorem checked1826 : row1826.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 6 := by decide +kernel

def row1827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12293833/10000000), (7428007/5000000), (28732473/10000000)⟩],
    .empty⟩

theorem checked1827 : row1827.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 7 := by decide +kernel

def row1828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(383379/312500), (588683/400000), (7148167/2500000)⟩],
    .empty⟩

theorem checked1828 : row1828.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 8 := by decide +kernel

def row1829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12213401/10000000), (14554127/10000000), (3553619/1250000)⟩],
    .empty⟩

theorem checked1829 : row1829.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 9 := by decide +kernel

def row1830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12183699/10000000), (14415831/10000000), (28283029/10000000)⟩],
    .empty⟩

theorem checked1830 : row1830.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 10 := by decide +kernel

def row1831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6056113/5000000), (14242151/10000000), (1756469/625000)⟩],
    .empty⟩

theorem checked1831 : row1831.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 11 := by decide +kernel

def row1832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12021441/10000000), (70523/50000), (1113091/400000)⟩],
    .empty⟩

theorem checked1832 : row1832.check Seed.band04.val.rho (Seed.band04.val.signs[2]'(by decide +kernel)) 12 := by decide +kernel

def row1833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5931601/5000000), (13943717/10000000), (13720569/5000000)⟩],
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

end Sharp.Step15.Projection
