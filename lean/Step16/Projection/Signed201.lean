module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9933863/10000000), (4592369/2500000), (25033603/10000000)⟩],
    .empty⟩

theorem checked2814 : row2814.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row2815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9990847/10000000), (17999183/10000000), (12490079/5000000)⟩],
    .empty⟩

theorem checked2815 : row2815.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row2816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10004749/10000000), (17557383/10000000), (6218217/2500000)⟩],
    .empty⟩

theorem checked2816 : row2816.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row2817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10036377/10000000), (2142979/1250000), (24763627/10000000)⟩],
    .empty⟩

theorem checked2817 : row2817.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row2818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10022017/10000000), (16698109/10000000), (6150259/2500000)⟩],
    .empty⟩

theorem checked2818 : row2818.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row2819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9998779/10000000), (8128071/5000000), (12208393/5000000)⟩],
    .empty⟩

theorem checked2819 : row2819.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row2820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4995849/5000000), (3960537/2500000), (12115957/5000000)⟩],
    .empty⟩

theorem checked2820 : row2820.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row2821 : ProjectionRecord :=
  ⟨.defect,
    [⟨(310161/312500), (7692179/5000000), (23986377/10000000)⟩],
    .empty⟩

theorem checked2821 : row2821.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row2822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9865393/10000000), (3736829/2500000), (23734329/10000000)⟩],
    .empty⟩

theorem checked2822 : row2822.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row2823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1224191/1250000), (3631691/2500000), (23461287/10000000)⟩],
    .empty⟩

theorem checked2823 : row2823.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row2824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(302837/312500), (2818069/2000000), (11576503/5000000)⟩],
    .empty⟩

theorem checked2824 : row2824.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row2825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4797823/5000000), (13673469/10000000), (5710163/2500000)⟩],
    .empty⟩

theorem checked2825 : row2825.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row2826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9445621/10000000), (3304689/2500000), (22475149/10000000)⟩],
    .empty⟩

theorem checked2826 : row2826.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row2827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4581377/5000000), (1280743/1000000), (679801/312500)⟩],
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

end Sharp.Step16.Projection
