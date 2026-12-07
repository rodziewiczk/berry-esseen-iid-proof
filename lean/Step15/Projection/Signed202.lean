module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9955087/10000000), (9222609/5000000), (23725011/10000000)⟩],
    .empty⟩

theorem checked2828 : row2828.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row2829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5014461/5000000), (18077349/10000000), (23719667/10000000)⟩],
    .empty⟩

theorem checked2829 : row2829.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row2830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1261193/1250000), (17655619/10000000), (23683019/10000000)⟩],
    .empty⟩

theorem checked2830 : row2830.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row2831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2534139/2500000), (8616033/5000000), (5904057/2500000)⟩],
    .empty⟩

theorem checked2831 : row2831.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row2832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10124473/10000000), (41917/25000), (23485329/10000000)⟩],
    .empty⟩

theorem checked2832 : row2832.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row2833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10143533/10000000), (2042639/1250000), (23361997/10000000)⟩],
    .empty⟩

theorem checked2833 : row2833.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row2834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10116359/10000000), (15886387/10000000), (23187319/10000000)⟩],
    .empty⟩

theorem checked2834 : row2834.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row2835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5026463/5000000), (15411961/10000000), (22970383/10000000)⟩],
    .empty⟩

theorem checked2835 : row2835.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row2836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4999117/5000000), (3739603/2500000), (22746491/10000000)⟩],
    .empty⟩

theorem checked2836 : row2836.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row2837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9961227/10000000), (2908413/2000000), (22523003/10000000)⟩],
    .empty⟩

theorem checked2837 : row2837.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row2838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(307107/312500), (3515599/2500000), (5553543/2500000)⟩,
     ⟨(313051/500000), (1739777/2000000), (1641/1250)⟩],
    .empty⟩

theorem checked2838 : row2838.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row2839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4866517/5000000), (13629579/10000000), (10961813/5000000)⟩,
     ⟨(6197759/10000000), (168563/200000), (1292171/1000000)⟩],
    .empty⟩

theorem checked2839 : row2839.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row2840 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1200791/1250000), (3295441/2500000), (4319559/2000000)⟩],
    .empty⟩

theorem checked2840 : row2840.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row2841 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9331257/10000000), (1275373/1000000), (10466987/5000000)⟩],
    .empty⟩

theorem checked2841 : row2841.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed202 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[10]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2828, checked2828⟩
  | ⟨1, _⟩ => ⟨row2829, checked2829⟩
  | ⟨2, _⟩ => ⟨row2830, checked2830⟩
  | ⟨3, _⟩ => ⟨row2831, checked2831⟩
  | ⟨4, _⟩ => ⟨row2832, checked2832⟩
  | ⟨5, _⟩ => ⟨row2833, checked2833⟩
  | ⟨6, _⟩ => ⟨row2834, checked2834⟩
  | ⟨7, _⟩ => ⟨row2835, checked2835⟩
  | ⟨8, _⟩ => ⟨row2836, checked2836⟩
  | ⟨9, _⟩ => ⟨row2837, checked2837⟩
  | ⟨10, _⟩ => ⟨row2838, checked2838⟩
  | ⟨11, _⟩ => ⟨row2839, checked2839⟩
  | ⟨12, _⟩ => ⟨row2840, checked2840⟩
  | ⟨13, _⟩ => ⟨row2841, checked2841⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
