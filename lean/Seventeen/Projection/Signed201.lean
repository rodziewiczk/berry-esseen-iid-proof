module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(919983/1000000), (9110011/5000000), (12450237/5000000)⟩],
    .empty⟩

theorem checked2814 : row2814.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row2815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4626617/5000000), (714019/400000), (12424259/5000000)⟩],
    .empty⟩

theorem checked2815 : row2815.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row2816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9268007/10000000), (8705491/5000000), (4948823/2000000)⟩],
    .empty⟩

theorem checked2816 : row2816.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row2817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2324393/2500000), (16998071/10000000), (6159041/2500000)⟩],
    .empty⟩

theorem checked2817 : row2817.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row2818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4643531/5000000), (206949/125000), (3059669/1250000)⟩],
    .empty⟩

theorem checked2818 : row2818.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row2819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9266011/10000000), (16115301/10000000), (6073719/2500000)⟩],
    .empty⟩

theorem checked2819 : row2819.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row2820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2314803/2500000), (15701941/10000000), (1506939/625000)⟩],
    .empty⟩

theorem checked2820 : row2820.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row2821 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2301111/2500000), (23832/15625), (11936493/5000000)⟩],
    .empty⟩

theorem checked2821 : row2821.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row2822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2287471/2500000), (14822451/10000000), (23623123/10000000)⟩],
    .empty⟩

theorem checked2822 : row2822.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row2823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1135493/1250000), (3601003/2500000), (11676089/5000000)⟩],
    .empty⟩

theorem checked2823 : row2823.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row2824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8989577/10000000), (6985077/5000000), (23046331/10000000)⟩],
    .empty⟩

theorem checked2824 : row2824.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row2825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8901761/10000000), (3388849/2500000), (22735907/10000000)⟩],
    .empty⟩

theorem checked2825 : row2825.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row2826 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1095579/1250000), (1310473/1000000), (22373997/10000000)⟩],
    .empty⟩

theorem checked2826 : row2826.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row2827 : ProjectionRecord :=
  ⟨.defect,
    [⟨(425023/500000), (507821/400000), (2706677/1250000)⟩],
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

end Sharp.Seventeen.Projection
