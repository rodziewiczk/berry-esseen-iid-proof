module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14919769/10000000), (4112003/2500000), (35761277/10000000)⟩],
    .empty⟩

theorem checked2702 : row2702.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row2703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(371657/250000), (16385933/10000000), (35561899/10000000)⟩],
    .empty⟩

theorem checked2703 : row2703.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row2704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7416961/5000000), (1625477/1000000), (35377491/10000000)⟩],
    .empty⟩

theorem checked2704 : row2704.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row2705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1476031/1000000), (4021271/2500000), (703213/200000)⟩],
    .empty⟩

theorem checked2705 : row2705.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row2706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14723731/10000000), (15951551/10000000), (34970893/10000000)⟩],
    .empty⟩

theorem checked2706 : row2706.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row2707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14662227/10000000), (3949319/2500000), (34761207/10000000)⟩],
    .empty⟩

theorem checked2707 : row2707.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row2708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2924311/2000000), (7832061/5000000), (8641577/2500000)⟩],
    .empty⟩

theorem checked2708 : row2708.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row2709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3639059/2500000), (3877639/2500000), (34351789/10000000)⟩],
    .empty⟩

theorem checked2709 : row2709.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row2710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2894877/2000000), (7672027/5000000), (17061921/5000000)⟩],
    .empty⟩

theorem checked2710 : row2710.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row2711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14427829/10000000), (15211671/10000000), (33921669/10000000)⟩],
    .empty⟩

theorem checked2711 : row2711.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row2712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14357151/10000000), (1505943/1000000), (16850189/5000000)⟩],
    .empty⟩

theorem checked2712 : row2712.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row2713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14271311/10000000), (14895523/10000000), (33466777/10000000)⟩],
    .empty⟩

theorem checked2713 : row2713.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row2714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(14108457/10000000), (14764061/10000000), (33027883/10000000)⟩],
    .empty⟩

theorem checked2714 : row2714.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row2715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13920779/10000000), (2922657/2000000), (32565327/10000000)⟩],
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

end Sharp.Seventeen.Projection
