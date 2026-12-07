module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(171263/125000), (7593799/5000000), (7948171/2500000)⟩],
    .empty⟩

theorem checked1792 : row1792.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(855619/625000), (474079/312500), (6344019/2000000)⟩],
    .empty⟩

theorem checked1793 : row1793.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row1794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3419559/2500000), (757627/500000), (31646713/10000000)⟩],
    .empty⟩

theorem checked1794 : row1794.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row1795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6833019/5000000), (7566823/5000000), (15786273/5000000)⟩],
    .empty⟩

theorem checked1795 : row1795.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row1796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6813153/5000000), (3761999/2500000), (15738593/5000000)⟩],
    .empty⟩

theorem checked1796 : row1796.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row1797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(680653/500000), (7491629/5000000), (7850373/2500000)⟩],
    .empty⟩

theorem checked1797 : row1797.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row1798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6799647/5000000), (14918577/10000000), (7831259/2500000)⟩],
    .empty⟩

theorem checked1798 : row1798.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row1799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13585013/10000000), (3713489/2500000), (15623913/5000000)⟩],
    .empty⟩

theorem checked1799 : row1799.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row1800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6765203/5000000), (14754153/10000000), (31139841/10000000)⟩],
    .empty⟩

theorem checked1800 : row1800.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row1801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13515103/10000000), (14689707/10000000), (3106117/1000000)⟩],
    .empty⟩

theorem checked1801 : row1801.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row1802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13461751/10000000), (14625327/10000000), (30902283/10000000)⟩],
    .empty⟩

theorem checked1802 : row1802.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row1803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13399453/10000000), (7280507/5000000), (15362261/5000000)⟩],
    .empty⟩

theorem checked1803 : row1803.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row1804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13310199/10000000), (14473411/10000000), (30525743/10000000)⟩],
    .empty⟩

theorem checked1804 : row1804.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row1805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3311743/2500000), (1801159/1250000), (15172999/5000000)⟩],
    .empty⟩

theorem checked1805 : row1805.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed128 : SignedCertificate Seed.band04.val.rho
    (Seed.band04.val.signs[0]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row1792, checked1792⟩
  | ⟨1, _⟩ => ⟨row1793, checked1793⟩
  | ⟨2, _⟩ => ⟨row1794, checked1794⟩
  | ⟨3, _⟩ => ⟨row1795, checked1795⟩
  | ⟨4, _⟩ => ⟨row1796, checked1796⟩
  | ⟨5, _⟩ => ⟨row1797, checked1797⟩
  | ⟨6, _⟩ => ⟨row1798, checked1798⟩
  | ⟨7, _⟩ => ⟨row1799, checked1799⟩
  | ⟨8, _⟩ => ⟨row1800, checked1800⟩
  | ⟨9, _⟩ => ⟨row1801, checked1801⟩
  | ⟨10, _⟩ => ⟨row1802, checked1802⟩
  | ⟨11, _⟩ => ⟨row1803, checked1803⟩
  | ⟨12, _⟩ => ⟨row1804, checked1804⟩
  | ⟨13, _⟩ => ⟨row1805, checked1805⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
