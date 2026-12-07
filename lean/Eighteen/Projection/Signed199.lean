module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2786 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4964537/5000000), (8997777/5000000), (27621121/10000000)⟩],
    .empty⟩

theorem checked2786 : row2786.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row2787 : ProjectionRecord :=
  ⟨.defect,
    [⟨(397291/400000), (22041/12500), (27464643/10000000)⟩],
    .empty⟩

theorem checked2787 : row2787.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row2788 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9948893/10000000), (17262951/10000000), (27307617/10000000)⟩],
    .empty⟩

theorem checked2788 : row2788.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row2789 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4965299/5000000), (8433169/5000000), (13553643/5000000)⟩],
    .empty⟩

theorem checked2789 : row2789.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row2790 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1237903/1250000), (1647111/1000000), (3360973/1250000)⟩],
    .empty⟩

theorem checked2790 : row2790.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row2791 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9861929/10000000), (16072263/10000000), (13322759/5000000)⟩],
    .empty⟩

theorem checked2791 : row2791.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row2792 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4908267/5000000), (3920119/2500000), (26389817/10000000)⟩],
    .empty⟩

theorem checked2792 : row2792.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row2793 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4891247/5000000), (15315973/10000000), (13067369/5000000)⟩],
    .empty⟩

theorem checked2793 : row2793.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row2794 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4840579/5000000), (14903537/10000000), (25811991/10000000)⟩],
    .empty⟩

theorem checked2794 : row2794.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row2795 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9607463/10000000), (7265129/5000000), (1594073/625000)⟩],
    .empty⟩

theorem checked2795 : row2795.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row2796 : ProjectionRecord :=
  ⟨.defect,
    [⟨(594391/625000), (1767961/1250000), (25169997/10000000)⟩],
    .empty⟩

theorem checked2796 : row2796.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row2797 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4709509/5000000), (13773999/10000000), (310407/125000)⟩],
    .empty⟩

theorem checked2797 : row2797.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row2798 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9319493/10000000), (13406533/10000000), (24480793/10000000)⟩],
    .empty⟩

theorem checked2798 : row2798.check Seed.band06.val.rho (Seed.band06.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row2799 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4496641/5000000), (13007901/10000000), (5907851/2500000)⟩],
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

end Sharp.Eighteen.Projection
