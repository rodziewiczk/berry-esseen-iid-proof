module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2786 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11467411/10000000), (9133197/5000000), (6963639/2500000)⟩],
    .empty⟩

theorem checked2786 : row2786.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row2787 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2866951/2500000), (17899057/10000000), (2769327/1000000)⟩],
    .empty⟩

theorem checked2787 : row2787.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row2788 : ProjectionRecord :=
  ⟨.defect,
    [⟨(717939/625000), (2190979/1250000), (5506861/2000000)⟩],
    .empty⟩

theorem checked2788 : row2788.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row2789 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11461487/10000000), (17125187/10000000), (5465631/2000000)⟩],
    .empty⟩

theorem checked2789 : row2789.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row2790 : ProjectionRecord :=
  ⟨.defect,
    [⟨(28571/25000), (16726453/10000000), (13552543/5000000)⟩],
    .empty⟩

theorem checked2790 : row2790.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row2791 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11366179/10000000), (4077899/2500000), (26848999/10000000)⟩],
    .empty⟩

theorem checked2791 : row2791.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row2792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11312013/10000000), (7957807/5000000), (531789/200000)⟩],
    .empty⟩

theorem checked2792 : row2792.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row2793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5637011/5000000), (15546093/10000000), (26333081/10000000)⟩],
    .empty⟩

theorem checked2793 : row2793.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row2794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5576107/5000000), (472529/312500), (26003517/10000000)⟩],
    .empty⟩

theorem checked2794 : row2794.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row2795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11066159/10000000), (14743663/10000000), (642331/250000)⟩],
    .empty⟩

theorem checked2795 : row2795.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row2796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2738069/2500000), (7176063/5000000), (3169229/1250000)⟩],
    .empty⟩

theorem checked2796 : row2796.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row2797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10846437/10000000), (698923/500000), (12506583/5000000)⟩],
    .empty⟩

theorem checked2797 : row2797.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row2798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2146249/2000000), (13607019/10000000), (12329137/5000000)⟩],
    .empty⟩

theorem checked2798 : row2798.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row2799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1035567/1000000), (825051/625000), (11902121/5000000)⟩],
    .empty⟩

theorem checked2799 : row2799.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed199 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2786, checked2786⟩
  | ⟨1, _⟩ => ⟨row2787, checked2787⟩
  | ⟨2, _⟩ => ⟨row2788, checked2788⟩
  | ⟨3, _⟩ => ⟨row2789, checked2789⟩
  | ⟨4, _⟩ => ⟨row2790, checked2790⟩
  | ⟨5, _⟩ => ⟨row2791, checked2791⟩
  | ⟨6, _⟩ => ⟨row2792, checked2792⟩
  | ⟨7, _⟩ => ⟨row2793, checked2793⟩
  | ⟨8, _⟩ => ⟨row2794, checked2794⟩
  | ⟨9, _⟩ => ⟨row2795, checked2795⟩
  | ⟨10, _⟩ => ⟨row2796, checked2796⟩
  | ⟨11, _⟩ => ⟨row2797, checked2797⟩
  | ⟨12, _⟩ => ⟨row2798, checked2798⟩
  | ⟨13, _⟩ => ⟨row2799, checked2799⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
