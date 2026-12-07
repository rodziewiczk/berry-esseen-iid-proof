module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4230423/5000000), (18118213/10000000), (183032/78125)⟩],
    .empty⟩

theorem checked2828 : row2828.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row2829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(66606/78125), (17751927/10000000), (23426399/10000000)⟩],
    .empty⟩

theorem checked2829 : row2829.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row2830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(171573/200000), (17331487/10000000), (5848291/2500000)⟩],
    .empty⟩

theorem checked2830 : row2830.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row2831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1077469/1250000), (16909197/10000000), (23329561/10000000)⟩],
    .empty⟩

theorem checked2831 : row2831.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row2832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2155169/2500000), (822829/500000), (23211693/10000000)⟩],
    .empty⟩

theorem checked2832 : row2832.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row2833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4318599/5000000), (16032101/10000000), (11545519/5000000)⟩],
    .empty⟩

theorem checked2833 : row2833.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row2834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4307473/5000000), (15579951/10000000), (2865019/1250000)⟩],
    .empty⟩

theorem checked2834 : row2834.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row2835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4285341/5000000), (604717/400000), (22715239/10000000)⟩],
    .empty⟩

theorem checked2835 : row2835.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row2836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8526159/10000000), (14672121/10000000), (1406023/625000)⟩],
    .empty⟩

theorem checked2836 : row2836.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row2837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1698691/2000000), (7132269/5000000), (11137377/5000000)⟩],
    .empty⟩

theorem checked2837 : row2837.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row2838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2096079/2500000), (1724181/1250000), (5493581/2500000)⟩],
    .empty⟩

theorem checked2838 : row2838.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row2839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8304853/10000000), (1336509/1000000), (10844083/5000000)⟩],
    .empty⟩

theorem checked2839 : row2839.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row2840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8198321/10000000), (3230699/2500000), (4273503/2000000)⟩],
    .empty⟩

theorem checked2840 : row2840.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row2841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(796011/1000000), (6249637/5000000), (10352967/5000000)⟩],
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

end Sharp.Seventeen.Projection
