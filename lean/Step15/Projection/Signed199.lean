module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2786 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12439559/10000000), (18441863/10000000), (28006147/10000000)⟩],
    .empty⟩

theorem checked2786 : row2786.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row2787 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6218901/5000000), (18071673/10000000), (13920917/5000000)⟩],
    .empty⟩

theorem checked2787 : row2787.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row2788 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6229323/5000000), (17699559/10000000), (27681617/10000000)⟩],
    .empty⟩

theorem checked2788 : row2788.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row2789 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12421821/10000000), (17287749/10000000), (27467277/10000000)⟩],
    .empty⟩

theorem checked2789 : row2789.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row2790 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6192851/5000000), (16887477/10000000), (6810629/2500000)⟩],
    .empty⟩

theorem checked2790 : row2790.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row2791 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12315157/10000000), (4117093/2500000), (13491257/5000000)⟩],
    .empty⟩

theorem checked2791 : row2791.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row2792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6127619/5000000), (3213949/2000000), (5344103/2000000)⟩],
    .empty⟩

theorem checked2792 : row2792.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row2793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12214913/10000000), (98121/62500), (26463313/10000000)⟩],
    .empty⟩

theorem checked2793 : row2793.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row2794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2415937/2000000), (3815949/2500000), (13064743/5000000)⟩],
    .empty⟩

theorem checked2794 : row2794.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row2795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11985719/10000000), (930251/625000), (12908507/5000000)⟩],
    .empty⟩

theorem checked2795 : row2795.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row2796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2965303/2500000), (7244713/5000000), (25474983/10000000)⟩,
     ⟨(1988493/2500000), (4833931/5000000), (15426933/10000000)⟩],
    .empty⟩

theorem checked2796 : row2796.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row2797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11746109/10000000), (3528313/2500000), (6283067/2500000)⟩,
     ⟨(1972133/2500000), (588653/625000), (3799721/2500000)⟩],
    .empty⟩

theorem checked2797 : row2797.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row2798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11621011/10000000), (13739301/10000000), (4955079/2000000)⟩,
     ⟨(1956517/2500000), (286529/312500), (3746637/2500000)⟩],
    .empty⟩

theorem checked2798 : row2798.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row2799 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(56073/50000), (13328407/10000000), (2391853/1000000)⟩],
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

end Sharp.Step15.Projection
