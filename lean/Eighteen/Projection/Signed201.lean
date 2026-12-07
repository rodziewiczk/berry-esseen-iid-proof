module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(171407/200000), (4523473/2500000), (24788263/10000000)⟩],
    .empty⟩

theorem checked2814 : row2814.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row2815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4310299/5000000), (17724973/10000000), (24737569/10000000)⟩],
    .empty⟩

theorem checked2815 : row2815.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row2816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4317957/5000000), (17287483/10000000), (492713/200000)⟩],
    .empty⟩

theorem checked2816 : row2816.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row2817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(866367/1000000), (2109389/1250000), (24528793/10000000)⟩],
    .empty⟩

theorem checked2817 : row2817.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row2818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8655423/10000000), (65741/40000), (4874509/2000000)⟩],
    .empty⟩

theorem checked2818 : row2818.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row2819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8636921/10000000), (15996583/10000000), (1209613/500000)⟩],
    .empty⟩

theorem checked2819 : row2819.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row2820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8630387/10000000), (15583761/10000000), (960371/400000)⟩],
    .empty⟩

theorem checked2820 : row2820.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row2821 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8585419/10000000), (15141999/10000000), (1486131/625000)⟩],
    .empty⟩

theorem checked2821 : row2821.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row2822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1707047/2000000), (7358967/5000000), (23530103/10000000)⟩],
    .empty⟩

theorem checked2822 : row2822.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row2823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4236891/5000000), (3575189/2500000), (23260469/10000000)⟩],
    .empty⟩

theorem checked2823 : row2823.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row2824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8387087/10000000), (13869699/10000000), (11478611/5000000)⟩],
    .empty⟩

theorem checked2824 : row2824.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row2825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1038191/1250000), (3364191/2500000), (22648451/10000000)⟩],
    .empty⟩

theorem checked2825 : row2825.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row2826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8179307/10000000), (13009627/10000000), (4457931/2000000)⟩],
    .empty⟩

theorem checked2826 : row2826.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row2827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(991433/1250000), (12602247/10000000), (4313979/2000000)⟩],
    .empty⟩

theorem checked2827 : row2827.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed201 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[9]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2814, checked2814⟩
  | ⟨1, _⟩ => ⟨row2815, checked2815⟩
  | ⟨2, _⟩ => ⟨row2816, checked2816⟩
  | ⟨3, _⟩ => ⟨row2817, checked2817⟩
  | ⟨4, _⟩ => ⟨row2818, checked2818⟩
  | ⟨5, _⟩ => ⟨row2819, checked2819⟩
  | ⟨6, _⟩ => ⟨row2820, checked2820⟩
  | ⟨7, _⟩ => ⟨row2821, checked2821⟩
  | ⟨8, _⟩ => ⟨row2822, checked2822⟩
  | ⟨9, _⟩ => ⟨row2823, checked2823⟩
  | ⟨10, _⟩ => ⟨row2824, checked2824⟩
  | ⟨11, _⟩ => ⟨row2825, checked2825⟩
  | ⟨12, _⟩ => ⟨row2826, checked2826⟩
  | ⟨13, _⟩ => ⟨row2827, checked2827⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
