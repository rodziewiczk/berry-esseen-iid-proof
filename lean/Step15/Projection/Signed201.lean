module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(675033/625000), (9273919/5000000), (3149093/1250000)⟩],
    .empty⟩

theorem checked2814 : row2814.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 0 := by decide +kernel

def row2815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10861609/10000000), (9088327/5000000), (25137529/10000000)⟩],
    .empty⟩

theorem checked2815 : row2815.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 1 := by decide +kernel

def row2816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1359273/1250000), (709287/400000), (25026863/10000000)⟩],
    .empty⟩

theorem checked2816 : row2816.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 2 := by decide +kernel

def row2817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1363523/1250000), (865893/500000), (24916089/10000000)⟩],
    .empty⟩

theorem checked2817 : row2817.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 3 := by decide +kernel

def row2818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10883199/10000000), (16863003/10000000), (2474481/1000000)⟩],
    .empty⟩

theorem checked2818 : row2818.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 4 := by decide +kernel

def row2819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4343/4000), (3283927/2000000), (12279323/5000000)⟩],
    .empty⟩

theorem checked2819 : row2819.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 5 := by decide +kernel

def row2820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10850123/10000000), (160049/100000), (1523287/625000)⟩],
    .empty⟩

theorem checked2820 : row2820.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 6 := by decide +kernel

def row2821 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10774837/10000000), (15542967/10000000), (964919/400000)⟩],
    .empty⟩

theorem checked2821 : row2821.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 7 := by decide +kernel

def row2822 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10708819/10000000), (7551101/5000000), (11934177/5000000)⟩],
    .empty⟩

theorem checked2822 : row2822.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 8 := by decide +kernel

def row2823 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10629873/10000000), (14674611/10000000), (1474553/625000)⟩],
    .empty⟩

theorem checked2823 : row2823.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 9 := by decide +kernel

def row2824 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10517179/10000000), (2847049/2000000), (4656349/2000000)⟩,
     ⟨(3413131/5000000), (2255869/2500000), (695167/500000)⟩],
    .empty⟩

theorem checked2824 : row2824.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 10 := by decide +kernel

def row2825 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1041337/1000000), (2763179/2000000), (22967123/10000000)⟩,
     ⟨(845013/1250000), (68418/78125), (3420959/2500000)⟩],
    .empty⟩

theorem checked2825 : row2825.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 11 := by decide +kernel

def row2826 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5123953/5000000), (417391/312500), (451949/200000)⟩],
    .empty⟩

theorem checked2826 : row2826.check Seed.band06.val.rho (Seed.band06.val.signs[9]'(by decide +kernel)) 12 := by decide +kernel

def row2827 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9943421/10000000), (12942707/10000000), (21874857/10000000)⟩],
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

end Sharp.Step15.Projection
