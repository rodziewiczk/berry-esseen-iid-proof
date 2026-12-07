module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4584199/5000000), (18327989/10000000), (22297211/10000000)⟩],
    .empty⟩

theorem checked2842 : row2842.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row2843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9252547/10000000), (8986031/5000000), (2792731/1250000)⟩],
    .empty⟩

theorem checked2843 : row2843.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row2844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4662077/5000000), (4386589/2500000), (22352899/10000000)⟩],
    .empty⟩

theorem checked2844 : row2844.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row2845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1167177/1250000), (3415409/2000000), (22295021/10000000)⟩],
    .empty⟩

theorem checked2845 : row2845.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row2846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9382289/10000000), (16646533/10000000), (22242759/10000000)⟩],
    .empty⟩

theorem checked2846 : row2846.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row2847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9413237/10000000), (16214369/10000000), (22160347/10000000)⟩],
    .empty⟩

theorem checked2847 : row2847.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row2848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9397949/10000000), (3938019/2500000), (22023707/10000000)⟩],
    .empty⟩

theorem checked2848 : row2848.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row2849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9400529/10000000), (1914777/1250000), (5471157/2500000)⟩],
    .empty⟩

theorem checked2849 : row2849.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row2850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1866927/2000000), (7417597/5000000), (169349/78125)⟩],
    .empty⟩

theorem checked2850 : row2850.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row2851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9277359/10000000), (14378667/10000000), (21461041/10000000)⟩],
    .empty⟩

theorem checked2851 : row2851.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row2852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4603223/5000000), (1741789/1250000), (663163/312500)⟩,
     ⟨(1142051/2000000), (4187527/5000000), (12376939/10000000)⟩],
    .empty⟩

theorem checked2852 : row2852.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row2853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1820207/2000000), (673631/500000), (10470953/5000000)⟩,
     ⟨(5647913/10000000), (4048493/5000000), (12179761/10000000)⟩],
    .empty⟩

theorem checked2853 : row2853.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row2854 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9003743/10000000), (13031559/10000000), (20656667/10000000)⟩],
    .empty⟩

theorem checked2854 : row2854.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row2855 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(8774933/10000000), (12617653/10000000), (20078339/10000000)⟩],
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

end Sharp.Step15.Projection
