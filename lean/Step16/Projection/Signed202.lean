module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9145259/10000000), (2283411/1250000), (1472709/625000)⟩],
    .empty⟩

theorem checked2828 : row2828.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row2829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2303559/2500000), (17900283/10000000), (1177999/500000)⟩],
    .empty⟩

theorem checked2829 : row2829.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row2830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9270837/10000000), (17479257/10000000), (367581/156250)⟩],
    .empty⟩

theorem checked2830 : row2830.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row2831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1862939/2000000), (8528197/5000000), (23460123/10000000)⟩],
    .empty⟩

theorem checked2831 : row2831.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row2832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9312459/10000000), (8300127/5000000), (23338267/10000000)⟩],
    .empty⟩

theorem checked2832 : row2832.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row2833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(116627/125000), (808761/500000), (2321637/1000000)⟩],
    .empty⟩

theorem checked2833 : row2833.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row2834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1861119/2000000), (15721803/10000000), (1152183/500000)⟩],
    .empty⟩

theorem checked2834 : row2834.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row2835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2312547/2500000), (3050289/2000000), (22830987/10000000)⟩],
    .empty⟩

theorem checked2835 : row2835.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row2836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9201071/10000000), (3700089/2500000), (22609809/10000000)⟩],
    .empty⟩

theorem checked2836 : row2836.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row2837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2291587/2500000), (14390491/10000000), (11193669/5000000)⟩],
    .empty⟩

theorem checked2837 : row2837.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row2838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4523019/5000000), (1739427/1250000), (22083023/10000000)⟩],
    .empty⟩

theorem checked2838 : row2838.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row2839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1791951/2000000), (2697/2000), (21794847/10000000)⟩],
    .empty⟩

theorem checked2839 : row2839.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row2840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(552749/625000), (6520067/5000000), (21471791/10000000)⟩],
    .empty⟩

theorem checked2840 : row2840.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row2841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1073587/1250000), (12614529/10000000), (20809169/10000000)⟩],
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

end Sharp.Step16.Projection
