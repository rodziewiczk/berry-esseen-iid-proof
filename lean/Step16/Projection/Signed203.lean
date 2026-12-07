module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8409379/10000000), (567141/312500), (5532721/2500000)⟩],
    .empty⟩

theorem checked2842 : row2842.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row2843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4244031/5000000), (4448361/2500000), (22177733/10000000)⟩],
    .empty⟩

theorem checked2843 : row2843.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row2844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2138749/2500000), (8684183/5000000), (2773857/1250000)⟩],
    .empty⟩

theorem checked2844 : row2844.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row2845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8576533/10000000), (4227051/2500000), (5535653/2500000)⟩],
    .empty⟩

theorem checked2845 : row2845.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row2846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2154609/2500000), (823913/500000), (2761509/1250000)⟩],
    .empty⟩

theorem checked2846 : row2846.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row2847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8647309/10000000), (16046653/10000000), (11005631/5000000)⟩],
    .empty⟩

theorem checked2847 : row2847.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row2848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4316957/5000000), (3896389/2500000), (2734593/1250000)⟩],
    .empty⟩

theorem checked2848 : row2848.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row2849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8636253/10000000), (15152247/10000000), (4347807/2000000)⟩],
    .empty⟩

theorem checked2849 : row2849.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row2850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2144649/2500000), (36683/25000), (4307081/2000000)⟩],
    .empty⟩

theorem checked2850 : row2850.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row2851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4263559/5000000), (14224927/10000000), (666329/312500)⟩],
    .empty⟩

theorem checked2851 : row2851.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row2852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(846287/1000000), (3445723/2500000), (843413/400000)⟩],
    .empty⟩

theorem checked2852 : row2852.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row2853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(26147/31250), (13323989/10000000), (20808973/10000000)⟩],
    .empty⟩

theorem checked2853 : row2853.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row2854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4139049/5000000), (805329/625000), (4105223/2000000)⟩],
    .empty⟩

theorem checked2854 : row2854.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row2855 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8066713/10000000), (12474337/10000000), (19949651/10000000)⟩],
    .empty⟩

theorem checked2855 : row2855.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed203 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[11]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2842, checked2842⟩
  | ⟨1, _⟩ => ⟨row2843, checked2843⟩
  | ⟨2, _⟩ => ⟨row2844, checked2844⟩
  | ⟨3, _⟩ => ⟨row2845, checked2845⟩
  | ⟨4, _⟩ => ⟨row2846, checked2846⟩
  | ⟨5, _⟩ => ⟨row2847, checked2847⟩
  | ⟨6, _⟩ => ⟨row2848, checked2848⟩
  | ⟨7, _⟩ => ⟨row2849, checked2849⟩
  | ⟨8, _⟩ => ⟨row2850, checked2850⟩
  | ⟨9, _⟩ => ⟨row2851, checked2851⟩
  | ⟨10, _⟩ => ⟨row2852, checked2852⟩
  | ⟨11, _⟩ => ⟨row2853, checked2853⟩
  | ⟨12, _⟩ => ⟨row2854, checked2854⟩
  | ⟨13, _⟩ => ⟨row2855, checked2855⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
