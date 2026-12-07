module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row1792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11094687/10000000), (7441489/5000000), (31521909/10000000)⟩],
    .empty⟩

theorem checked1792 : row1792.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 0 := by decide +kernel

def row1793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11085223/10000000), (14866349/10000000), (31449641/10000000)⟩],
    .empty⟩

theorem checked1793 : row1793.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 1 := by decide +kernel

def row1794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11075319/10000000), (14848803/10000000), (1255063/400000)⟩],
    .empty⟩

theorem checked1794 : row1794.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 2 := by decide +kernel

def row1795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5532489/5000000), (926897/625000), (97821/31250)⟩],
    .empty⟩

theorem checked1795 : row1795.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 3 := by decide +kernel

def row1796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2758969/2500000), (3687339/2500000), (31211247/10000000)⟩],
    .empty⟩

theorem checked1796 : row1796.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 4 := by decide +kernel

def row1797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11024667/10000000), (7342583/5000000), (31135853/10000000)⟩],
    .empty⟩

theorem checked1797 : row1797.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 5 := by decide +kernel

def row1798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11013029/10000000), (2924207/2000000), (7764923/2500000)⟩],
    .empty⟩

theorem checked1798 : row1798.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 6 := by decide +kernel

def row1799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2750241/2500000), (7278483/5000000), (30982773/10000000)⟩],
    .empty⟩

theorem checked1799 : row1799.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 7 := by decide +kernel

def row1800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2740413/2500000), (3615991/2500000), (15440259/5000000)⟩],
    .empty⟩

theorem checked1800 : row1800.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 8 := by decide +kernel

def row1801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10948743/10000000), (2880013/2000000), (15401063/5000000)⟩],
    .empty⟩

theorem checked1801 : row1801.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 9 := by decide +kernel

def row1802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2180851/2000000), (14336233/10000000), (15321593/5000000)⟩],
    .empty⟩

theorem checked1802 : row1802.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 10 := by decide +kernel

def row1803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10852347/10000000), (14272471/10000000), (6093059/2000000)⟩],
    .empty⟩

theorem checked1803 : row1803.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 11 := by decide +kernel

def row1804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10782067/10000000), (7094707/5000000), (30269883/10000000)⟩],
    .empty⟩

theorem checked1804 : row1804.check Seed.band04.val.rho (Seed.band04.val.signs[0]'(by decide +kernel)) 12 := by decide +kernel

def row1805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(53647/50000), (110358/78125), (30089999/10000000)⟩],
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

end Sharp.Eighteen.Projection
