module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2702 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8000353/5000000), (1656209/1000000), (2241207/625000)⟩],
    .empty⟩

theorem checked2702 : row2702.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row2703 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15942291/10000000), (16498243/10000000), (17829257/5000000)⟩],
    .empty⟩

theorem checked2703 : row2703.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row2704 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15908129/10000000), (409167/250000), (35473909/10000000)⟩],
    .empty⟩

theorem checked2704 : row2704.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row2705 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7913817/5000000), (16194667/10000000), (1410209/400000)⟩],
    .empty⟩

theorem checked2705 : row2705.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row2706 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15788973/10000000), (3212147/2000000), (17532643/5000000)⟩],
    .empty⟩

theorem checked2706 : row2706.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row2707 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15722059/10000000), (636187/400000), (34854241/10000000)⟩],
    .empty⟩

theorem checked2707 : row2707.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row2708 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3919759/2500000), (15771121/10000000), (34659173/10000000)⟩],
    .empty⟩

theorem checked2708 : row2708.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row2709 : ProjectionRecord :=
  ⟨.defect,
    [⟨(624323/400000), (1561579/1000000), (34443323/10000000)⟩],
    .empty⟩

theorem checked2709 : row2709.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row2710 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3879703/2500000), (15446983/10000000), (1710679/500000)⟩],
    .empty⟩

theorem checked2710 : row2710.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row2711 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3867379/2500000), (3828551/2500000), (4251407/1250000)⟩],
    .empty⟩

theorem checked2711 : row2711.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row2712 : ProjectionRecord :=
  ⟨.defect,
    [⟨(15392877/10000000), (3790059/2500000), (33788681/10000000)⟩],
    .empty⟩

theorem checked2712 : row2712.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row2713 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7649681/5000000), (14994029/10000000), (33553301/10000000)⟩],
    .empty⟩

theorem checked2713 : row2713.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row2714 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1890791/1250000), (14862173/10000000), (33114579/10000000)⟩],
    .empty⟩

theorem checked2714 : row2714.check Seed.band06.val.rho (Seed.band06.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row2715 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3731309/2500000), (14709707/10000000), (32651087/10000000)⟩],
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

end Sharp.Step16.Projection
