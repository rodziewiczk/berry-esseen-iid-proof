module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2842 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7223337/10000000), (223389/125000), (21874269/10000000)⟩],
    .empty⟩

theorem checked2842 : row2842.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 0 := by decide +kernel

def row2843 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3646491/5000000), (17517367/10000000), (21924569/10000000)⟩],
    .empty⟩

theorem checked2843 : row2843.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 1 := by decide +kernel

def row2844 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3676097/5000000), (17093241/10000000), (21940923/10000000)⟩],
    .empty⟩

theorem checked2844 : row2844.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 2 := by decide +kernel

def row2845 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3687957/5000000), (4159689/2500000), (21900037/10000000)⟩],
    .empty⟩

theorem checked2845 : row2845.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 3 := by decide +kernel

def row2846 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1853231/2500000), (1620969/1000000), (21852267/10000000)⟩],
    .empty⟩

theorem checked2846 : row2846.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 4 := by decide +kernel

def row2847 : ProjectionRecord :=
  ⟨.defect,
    [⟨(464899/625000), (15778947/10000000), (1360877/625000)⟩],
    .empty⟩

theorem checked2847 : row2847.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 5 := by decide +kernel

def row2848 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7428753/10000000), (3830209/2500000), (2705483/1250000)⟩],
    .empty⟩

theorem checked2848 : row2848.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 6 := by decide +kernel

def row2849 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3715357/5000000), (7444191/5000000), (21508349/10000000)⟩],
    .empty⟩

theorem checked2849 : row2849.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 7 := by decide +kernel

def row2850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(739377/1000000), (7214553/5000000), (21319859/10000000)⟩],
    .empty⟩

theorem checked2850 : row2850.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 8 := by decide +kernel

def row2851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7351071/10000000), (1399007/1000000), (21111333/10000000)⟩],
    .empty⟩

theorem checked2851 : row2851.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 9 := by decide +kernel

def row2852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(57004/78125), (6775583/5000000), (1304861/625000)⟩],
    .empty⟩

theorem checked2852 : row2852.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 10 := by decide +kernel

def row2853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7216087/10000000), (13097421/10000000), (2575839/1250000)⟩],
    .empty⟩

theorem checked2853 : row2853.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 11 := by decide +kernel

def row2854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(22313/31250), (395701/312500), (5081907/2500000)⟩],
    .empty⟩

theorem checked2854 : row2854.check Seed.band06.val.rho (Seed.band06.val.signs[11]'(by decide +kernel)) 12 := by decide +kernel

def row2855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6956693/10000000), (12256377/10000000), (19754251/10000000)⟩],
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

end Sharp.Eighteen.Projection
