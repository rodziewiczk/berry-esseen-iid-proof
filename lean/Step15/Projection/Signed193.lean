module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1078681/625000), (8352019/5000000), (35977771/10000000)⟩],
    .empty⟩

theorem checked2702 : row2702.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row2703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3438913/2000000), (2079433/1250000), (17887647/5000000)⟩],
    .empty⟩

theorem checked2703 : row2703.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row2704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2144799/1250000), (8250989/5000000), (35590451/10000000)⟩],
    .empty⟩

theorem checked2704 : row2704.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row2705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4267419/2500000), (653091/400000), (35369629/10000000)⟩],
    .empty⟩

theorem checked2705 : row2705.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row2706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1064293/625000), (3238573/2000000), (35179471/10000000)⟩],
    .empty⟩

theorem checked2706 : row2706.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row2707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16955309/10000000), (16034701/10000000), (17483409/5000000)⟩],
    .empty⟩

theorem checked2707 : row2707.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row2708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16909651/10000000), (1590067/1000000), (34771547/10000000)⟩],
    .empty⟩

theorem checked2708 : row2708.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row2709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4207991/2500000), (15743259/10000000), (34554123/10000000)⟩],
    .empty⟩

theorem checked2709 : row2709.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row2710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3346777/2000000), (3892947/2500000), (34322299/10000000)⟩],
    .empty⟩

theorem checked2710 : row2710.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row2711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4170377/2500000), (3087707/2000000), (6823959/2000000)⟩],
    .empty⟩

theorem checked2711 : row2711.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row2712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4149447/2500000), (1528253/1000000), (338957/100000)⟩],
    .empty⟩

theorem checked2712 : row2712.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row2713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8247577/5000000), (3022733/2000000), (16829131/5000000)⟩],
    .empty⟩

theorem checked2713 : row2713.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row2714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16310581/10000000), (14981337/10000000), (4152469/1250000)⟩],
    .empty⟩

theorem checked2714 : row2714.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row2715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16093937/10000000), (3706719/2500000), (16377581/5000000)⟩],
    .empty⟩

theorem checked2715 : row2715.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed193 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2702, checked2702⟩
  | ⟨1, _⟩ => ⟨row2703, checked2703⟩
  | ⟨2, _⟩ => ⟨row2704, checked2704⟩
  | ⟨3, _⟩ => ⟨row2705, checked2705⟩
  | ⟨4, _⟩ => ⟨row2706, checked2706⟩
  | ⟨5, _⟩ => ⟨row2707, checked2707⟩
  | ⟨6, _⟩ => ⟨row2708, checked2708⟩
  | ⟨7, _⟩ => ⟨row2709, checked2709⟩
  | ⟨8, _⟩ => ⟨row2710, checked2710⟩
  | ⟨9, _⟩ => ⟨row2711, checked2711⟩
  | ⟨10, _⟩ => ⟨row2712, checked2712⟩
  | ⟨11, _⟩ => ⟨row2713, checked2713⟩
  | ⟨12, _⟩ => ⟨row2714, checked2714⟩
  | ⟨13, _⟩ => ⟨row2715, checked2715⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
