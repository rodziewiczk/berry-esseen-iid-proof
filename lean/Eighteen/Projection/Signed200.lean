module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9225057/10000000), (28146/15625), (26159611/10000000)⟩],
    .empty⟩

theorem checked2800 : row2800.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row2801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9241699/10000000), (8818277/5000000), (26047053/10000000)⟩],
    .empty⟩

theorem checked2801 : row2801.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row2802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9271177/10000000), (17249149/10000000), (25930953/10000000)⟩],
    .empty⟩

theorem checked2802 : row2802.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row2803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(579067/625000), (16834041/10000000), (25767523/10000000)⟩],
    .empty⟩

theorem checked2803 : row2803.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row2804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4636261/5000000), (4111269/2500000), (25602899/10000000)⟩],
    .empty⟩

theorem checked2804 : row2804.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row2805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9245619/10000000), (16030593/10000000), (25394293/10000000)⟩],
    .empty⟩

theorem checked2805 : row2805.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row2806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1150511/1250000), (15612297/10000000), (25160619/10000000)⟩],
    .empty⟩

theorem checked2806 : row2806.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row2807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1831551/2000000), (118758/78125), (6227863/2500000)⟩],
    .empty⟩

theorem checked2807 : row2807.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row2808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9100547/10000000), (14805511/10000000), (3080249/1250000)⟩],
    .empty⟩

theorem checked2808 : row2808.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row2809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9018461/10000000), (14395931/10000000), (3042553/1250000)⟩],
    .empty⟩

theorem checked2809 : row2809.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row2810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8941839/10000000), (14003667/10000000), (4806859/2000000)⟩],
    .empty⟩

theorem checked2810 : row2810.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row2811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2210277/2500000), (3399523/2500000), (296223/125000)⟩],
    .empty⟩

theorem checked2811 : row2811.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row2812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4362857/5000000), (13189009/10000000), (23339893/10000000)⟩],
    .empty⟩

theorem checked2812 : row2812.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row2813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1055069/1250000), (799353/625000), (5638163/2500000)⟩],
    .empty⟩

theorem checked2813 : row2813.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed200 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2800, checked2800⟩
  | ⟨1, _⟩ => ⟨row2801, checked2801⟩
  | ⟨2, _⟩ => ⟨row2802, checked2802⟩
  | ⟨3, _⟩ => ⟨row2803, checked2803⟩
  | ⟨4, _⟩ => ⟨row2804, checked2804⟩
  | ⟨5, _⟩ => ⟨row2805, checked2805⟩
  | ⟨6, _⟩ => ⟨row2806, checked2806⟩
  | ⟨7, _⟩ => ⟨row2807, checked2807⟩
  | ⟨8, _⟩ => ⟨row2808, checked2808⟩
  | ⟨9, _⟩ => ⟨row2809, checked2809⟩
  | ⟨10, _⟩ => ⟨row2810, checked2810⟩
  | ⟨11, _⟩ => ⟨row2811, checked2811⟩
  | ⟨12, _⟩ => ⟨row2812, checked2812⟩
  | ⟨13, _⟩ => ⟨row2813, checked2813⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
