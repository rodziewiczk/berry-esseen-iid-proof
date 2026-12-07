module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6349841/5000000), (15065721/10000000), (7921121/2500000)⟩],
    .empty⟩

theorem checked1792 : row1792.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3172291/2500000), (601953/400000), (15806011/5000000)⟩],
    .empty⟩

theorem checked1793 : row1793.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row1794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3169537/2500000), (3757753/2500000), (6307753/2000000)⟩],
    .empty⟩

theorem checked1794 : row1794.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row1795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12666637/10000000), (15012293/10000000), (31464721/10000000)⟩],
    .empty⟩

theorem checked1795 : row1795.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row1796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3157793/2500000), (746423/500000), (7842721/2500000)⟩],
    .empty⟩

theorem checked1796 : row1796.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row1797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12618681/10000000), (14863937/10000000), (7823827/2500000)⟩],
    .empty⟩

theorem checked1797 : row1797.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row1798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2521141/2000000), (14799473/10000000), (31218969/10000000)⟩],
    .empty⟩

theorem checked1798 : row1798.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row1799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12592247/10000000), (14735069/10000000), (15570937/5000000)⟩],
    .empty⟩

theorem checked1799 : row1799.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row1800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12543747/10000000), (1829733/1250000), (6207217/2000000)⟩],
    .empty⟩

theorem checked1800 : row1800.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row1801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6264667/5000000), (14573633/10000000), (30957523/10000000)⟩],
    .empty⟩

theorem checked1801 : row1801.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row1802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2495861/2000000), (14509469/10000000), (30798613/10000000)⟩],
    .empty⟩

theorem checked1802 : row1802.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row1803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1552613/1250000), (14445373/10000000), (15310399/5000000)⟩],
    .empty⟩

theorem checked1803 : row1803.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row1804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(246781/200000), (14359547/10000000), (3802917/1250000)⟩],
    .empty⟩

theorem checked1804 : row1804.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row1805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2455957/2000000), (1786953/1250000), (7560883/2500000)⟩],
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

end Sharp.Step16.Projection
