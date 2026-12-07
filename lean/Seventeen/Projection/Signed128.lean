module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5920219/5000000), (14965713/10000000), (493681/156250)⟩],
    .empty⟩

theorem checked1792 : row1792.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5915237/5000000), (7474481/5000000), (7880807/2500000)⟩],
    .empty⟩

theorem checked1793 : row1793.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row1794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11820043/10000000), (7465647/5000000), (1258003/400000)⟩],
    .empty⟩

theorem checked1794 : row1794.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row1795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2952287/2500000), (14912721/10000000), (15688067/5000000)⟩],
    .empty⟩

theorem checked1795 : row1795.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row1796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2355433/2000000), (14830423/10000000), (15641789/5000000)⟩],
    .empty⟩

theorem checked1796 : row1796.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row1797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(235307/200000), (14766081/10000000), (31208101/10000000)⟩],
    .empty⟩

theorem checked1797 : row1797.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row1798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5876539/5000000), (14701797/10000000), (15565929/5000000)⟩],
    .empty⟩

theorem checked1798 : row1798.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row1799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2348071/2000000), (7318787/5000000), (31054859/10000000)⟩],
    .empty⟩

theorem checked1799 : row1799.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row1800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1169687/1000000), (14542617/10000000), (15475481/5000000)⟩],
    .empty⟩

theorem checked1800 : row1800.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row1801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11683251/10000000), (7239283/5000000), (30872493/10000000)⟩],
    .empty⟩

theorem checked1801 : row1801.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row1802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5818077/5000000), (7207291/5000000), (15356783/5000000)⟩],
    .empty⟩

theorem checked1802 : row1802.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row1803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11581191/10000000), (14350667/10000000), (7633927/2500000)⟩],
    .empty⟩

theorem checked1803 : row1803.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row1804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(575279/500000), (14266341/10000000), (6067871/2000000)⟩],
    .empty⟩

theorem checked1804 : row1804.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row1805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11449809/10000000), (7101299/5000000), (15079753/5000000)⟩],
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

end Sharp.Seventeen.Projection
