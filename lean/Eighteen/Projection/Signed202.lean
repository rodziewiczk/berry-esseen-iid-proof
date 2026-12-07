module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2828 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3935419/5000000), (17985731/10000000), (11650831/5000000)⟩],
    .empty⟩

theorem checked2828 : row2828.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 0 := by decide +kernel

def row2829 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7927407/10000000), (275413/156250), (5822261/2500000)⟩],
    .empty⟩

theorem checked2829 : row2829.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 1 := by decide +kernel

def row2830 : ProjectionRecord :=
  ⟨.defect,
    [⟨(797259/1000000), (8603151/5000000), (23244169/10000000)⟩],
    .empty⟩

theorem checked2830 : row2830.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 2 := by decide +kernel

def row2831 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3990761/5000000), (16757031/10000000), (361633/156250)⟩],
    .empty⟩

theorem checked2831 : row2831.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 3 := by decide +kernel

def row2832 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8003163/10000000), (16333683/10000000), (23038991/10000000)⟩],
    .empty⟩

theorem checked2832 : row2832.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 4 := by decide +kernel

def row2833 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7989461/10000000), (3970883/2500000), (22882581/10000000)⟩],
    .empty⟩

theorem checked2833 : row2833.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 5 := by decide +kernel

def row2834 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7987159/10000000), (3864723/2500000), (11360529/5000000)⟩],
    .empty⟩

theorem checked2834 : row2834.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 6 := by decide +kernel

def row2835 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1986453/2500000), (15004279/10000000), (4501539/2000000)⟩],
    .empty⟩

theorem checked2835 : row2835.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 7 := by decide +kernel

def row2836 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7898617/10000000), (14564187/10000000), (4454973/2000000)⟩],
    .empty⟩

theorem checked2836 : row2836.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 8 := by decide +kernel

def row2837 : ProjectionRecord :=
  ⟨.defect,
    [⟨(979939/1250000), (14133773/10000000), (4403539/2000000)⟩],
    .empty⟩

theorem checked2837 : row2837.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 9 := by decide +kernel

def row2838 : ProjectionRecord :=
  ⟨.defect,
    [⟨(775453/1000000), (13688771/10000000), (5430989/2500000)⟩],
    .empty⟩

theorem checked2838 : row2838.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 10 := by decide +kernel

def row2839 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7674063/10000000), (13261799/10000000), (10711317/5000000)⟩],
    .empty⟩

theorem checked2839 : row2839.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 11 := by decide +kernel

def row2840 : ProjectionRecord :=
  ⟨.defect,
    [⟨(943543/1250000), (6399793/5000000), (10534013/5000000)⟩],
    .empty⟩

theorem checked2840 : row2840.check Seed.band06.val.rho (Seed.band06.val.signs[10]'(by decide +kernel)) 12 := by decide +kernel

def row2841 : ProjectionRecord :=
  ⟨.defect,
    [⟨(731623/1000000), (3094401/2500000), (1018973/500000)⟩],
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

end Sharp.Eighteen.Projection
