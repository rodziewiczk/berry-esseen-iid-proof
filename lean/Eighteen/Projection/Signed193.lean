module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13977909/10000000), (4087673/2500000), (35673201/10000000)⟩],
    .empty⟩

theorem checked2702 : row2702.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row2703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(870401/625000), (8144241/5000000), (7094051/2000000)⟩],
    .empty⟩

theorem checked2703 : row2703.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row2704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(555737/400000), (8080659/5000000), (35281027/10000000)⟩],
    .empty⟩

theorem checked2704 : row2704.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row2705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1382329/1000000), (999601/625000), (17530293/5000000)⟩],
    .empty⟩

theorem checked2705 : row2705.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row2706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6893063/5000000), (126883/80000), (8716397/2500000)⟩],
    .empty⟩

theorem checked2706 : row2706.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row2707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(686333/500000), (628303/400000), (34651457/10000000)⟩],
    .empty⟩

theorem checked2707 : row2707.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row2708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13685459/10000000), (3893677/2500000), (17225459/5000000)⟩],
    .empty⟩

theorem checked2708 : row2708.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row2709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13622209/10000000), (15422591/10000000), (8557887/2500000)⟩],
    .empty⟩

theorem checked2709 : row2709.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row2710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13543859/10000000), (15258039/10000000), (8499747/2500000)⟩],
    .empty⟩

theorem checked2710 : row2710.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row2711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13496871/10000000), (15125933/10000000), (33790611/10000000)⟩],
    .empty⟩

theorem checked2711 : row2711.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row2712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13428309/10000000), (14975097/10000000), (8390973/2500000)⟩],
    .empty⟩

theorem checked2712 : row2712.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row2713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13345979/10000000), (14813127/10000000), (33325137/10000000)⟩],
    .empty⟩

theorem checked2713 : row2713.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row2714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2637681/2000000), (14681931/10000000), (2054819/625000)⟩],
    .empty⟩

theorem checked2714 : row2714.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row2715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13009209/10000000), (7266259/5000000), (32407377/10000000)⟩],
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

end Sharp.Eighteen.Projection
