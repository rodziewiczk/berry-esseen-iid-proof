module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2800 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2907903/2500000), (18569241/10000000), (208117/78125)⟩],
    .empty⟩

theorem checked2800 : row2800.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row2801 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11677973/10000000), (1820399/1000000), (26536359/10000000)⟩],
    .empty⟩

theorem checked2801 : row2801.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row2802 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5838041/5000000), (17773097/10000000), (26382217/10000000)⟩],
    .empty⟩

theorem checked2802 : row2802.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row2803 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2924003/2500000), (17372779/10000000), (26230383/10000000)⟩],
    .empty⟩

theorem checked2803 : row2803.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row2804 : ProjectionRecord :=
  ⟨.defect,
    [⟨(466299/400000), (4233237/2500000), (26021893/10000000)⟩],
    .empty⟩

theorem checked2804 : row2804.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row2805 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11618843/10000000), (4126271/2500000), (25801157/10000000)⟩],
    .empty⟩

theorem checked2805 : row2805.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row2806 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2886247/2500000), (401467/250000), (25543083/10000000)⟩],
    .empty⟩

theorem checked2806 : row2806.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row2807 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1435123/1250000), (15633337/10000000), (25281469/10000000)⟩],
    .empty⟩

theorem checked2807 : row2807.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row2808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11404619/10000000), (15209747/10000000), (25000623/10000000)⟩],
    .empty⟩

theorem checked2808 : row2808.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row2809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11295049/10000000), (7392637/5000000), (987441/400000)⟩],
    .empty⟩

theorem checked2809 : row2809.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row2810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11194871/10000000), (1438099/1000000), (24369149/10000000)⟩,
     ⟨(1479707/2000000), (4677821/5000000), (7342797/5000000)⟩],
    .empty⟩

theorem checked2810 : row2810.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row2811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(553177/500000), (6981161/5000000), (2402107/1000000)⟩,
     ⟨(3663659/5000000), (2272379/2500000), (7224427/5000000)⟩],
    .empty⟩

theorem checked2811 : row2811.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row2812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2182263/2000000), (13537879/10000000), (11824827/5000000)⟩,
     ⟨(3625139/5000000), (8824633/10000000), (3550041/2500000)⟩],
    .empty⟩

theorem checked2812 : row2812.check Seed.band06.val.rho (Seed.band06.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row2813 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(528017/500000), (6563067/5000000), (22860269/10000000)⟩],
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

end Sharp.Step15.Projection
