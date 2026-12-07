module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7769599/10000000), (17998087/10000000), (21991661/10000000)⟩],
    .empty⟩

theorem checked2842 : row2842.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row2843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3921743/5000000), (8821867/5000000), (22040377/10000000)⟩],
    .empty⟩

theorem checked2843 : row2843.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row2844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3953161/5000000), (8609587/5000000), (22055247/10000000)⟩],
    .empty⟩

theorem checked2844 : row2844.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row2845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(792963/1000000), (16762497/10000000), (22011351/10000000)⟩],
    .empty⟩

theorem checked2845 : row2845.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row2846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3984467/5000000), (16333029/10000000), (343161/156250)⟩],
    .empty⟩

theorem checked2846 : row2846.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row2847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7995993/10000000), (15901891/10000000), (21882883/10000000)⟩],
    .empty⟩

theorem checked2847 : row2847.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row2848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(319371/400000), (15441961/10000000), (2718791/1250000)⟩],
    .empty⟩

theorem checked2848 : row2848.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row2849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(798641/1000000), (3001823/2000000), (5403451/2500000)⟩],
    .empty⟩

theorem checked2849 : row2849.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row2850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3970039/5000000), (7269197/5000000), (856723/400000)⟩],
    .empty⟩

theorem checked2850 : row2850.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row2851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3946691/5000000), (3524279/2500000), (10603771/5000000)⟩],
    .empty⟩

theorem checked2851 : row2851.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row2852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(195867/250000), (1365707/1000000), (20972573/10000000)⟩],
    .empty⟩

theorem checked2852 : row2852.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row2853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(774689/1000000), (2640121/2000000), (20698779/10000000)⟩],
    .empty⟩

theorem checked2853 : row2853.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row2854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(479061/625000), (3190971/2500000), (638061/312500)⟩],
    .empty⟩

theorem checked2854 : row2854.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row2855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3734271/5000000), (386111/312500), (4960781/2500000)⟩],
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

end Sharp.Seventeen.Projection
