module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2786 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10640673/10000000), (18119471/10000000), (27727849/10000000)⟩],
    .empty⟩

theorem checked2786 : row2786.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row2787 : ProjectionRecord :=
  ⟨.defect,
    [⟨(665167/625000), (1775459/1000000), (6892287/2500000)⟩],
    .empty⟩

theorem checked2787 : row2787.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row2788 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5330249/5000000), (1738411/1000000), (13705617/5000000)⟩],
    .empty⟩

theorem checked2788 : row2788.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row2789 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2127881/2000000), (4246281/2500000), (3401071/1250000)⟩],
    .empty⟩

theorem checked2789 : row2789.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row2790 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5304509/5000000), (16587857/10000000), (13493537/5000000)⟩],
    .empty⟩

theorem checked2790 : row2790.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row2791 : ProjectionRecord :=
  ⟨.defect,
    [⟨(422329/400000), (8090667/5000000), (26738209/10000000)⟩],
    .empty⟩

theorem checked2791 : row2791.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row2792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5254413/5000000), (15787609/10000000), (26480737/10000000)⟩],
    .empty⟩

theorem checked2792 : row2792.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row2793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5236459/5000000), (15418817/10000000), (26225067/10000000)⟩],
    .empty⟩

theorem checked2793 : row2793.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row2794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2590559/2500000), (15002489/10000000), (647479/250000)⟩],
    .empty⟩

theorem checked2794 : row2794.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row2795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10282851/10000000), (1462737/1000000), (12795373/5000000)⟩],
    .empty⟩

theorem checked2795 : row2795.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row2796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10177953/10000000), (14238483/10000000), (25253603/10000000)⟩],
    .empty⟩

theorem checked2796 : row2796.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row2797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10079971/10000000), (13866957/10000000), (12457339/5000000)⟩],
    .empty⟩

theorem checked2797 : row2797.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row2798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4986601/5000000), (1687207/1250000), (2456147/1000000)⟩],
    .empty⟩

theorem checked2798 : row2798.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row2799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9624071/10000000), (818469/625000), (23709911/10000000)⟩],
    .empty⟩

theorem checked2799 : row2799.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed199 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2786, checked2786⟩
  | ⟨1, _⟩ => ⟨row2787, checked2787⟩
  | ⟨2, _⟩ => ⟨row2788, checked2788⟩
  | ⟨3, _⟩ => ⟨row2789, checked2789⟩
  | ⟨4, _⟩ => ⟨row2790, checked2790⟩
  | ⟨5, _⟩ => ⟨row2791, checked2791⟩
  | ⟨6, _⟩ => ⟨row2792, checked2792⟩
  | ⟨7, _⟩ => ⟨row2793, checked2793⟩
  | ⟨8, _⟩ => ⟨row2794, checked2794⟩
  | ⟨9, _⟩ => ⟨row2795, checked2795⟩
  | ⟨10, _⟩ => ⟨row2796, checked2796⟩
  | ⟨11, _⟩ => ⟨row2797, checked2797⟩
  | ⟨12, _⟩ => ⟨row2798, checked2798⟩
  | ⟨13, _⟩ => ⟨row2799, checked2799⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
