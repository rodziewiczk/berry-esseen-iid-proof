module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(712427/625000), (721757/400000), (14589957/5000000)⟩],
    .empty⟩

theorem checked2772 : row2772.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 0 := by decide +kernel

def row2773 : ProjectionRecord :=
  ⟨.defect,
    [⟨(91089/80000), (8851401/5000000), (14491763/5000000)⟩],
    .empty⟩

theorem checked2773 : row2773.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 1 := by decide +kernel

def row2774 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5681141/5000000), (17327379/10000000), (5753609/2000000)⟩],
    .empty⟩

theorem checked2774 : row2774.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 2 := by decide +kernel

def row2775 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2271299/2000000), (16980173/10000000), (28558061/10000000)⟩],
    .empty⟩

theorem checked2775 : row2775.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 3 := by decide +kernel

def row2776 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11314561/10000000), (16607143/10000000), (28309561/10000000)⟩],
    .empty⟩

theorem checked2776 : row2776.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 4 := by decide +kernel

def row2777 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5626679/5000000), (16225341/10000000), (3504639/1250000)⟩],
    .empty⟩

theorem checked2777 : row2777.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 5 := by decide +kernel

def row2778 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11194709/10000000), (15856519/10000000), (6939741/2500000)⟩],
    .empty⟩

theorem checked2778 : row2778.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 6 := by decide +kernel

def row2779 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11126997/10000000), (3873497/2500000), (13733041/5000000)⟩],
    .empty⟩

theorem checked2779 : row2779.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 7 := by decide +kernel

def row2780 : ProjectionRecord :=
  ⟨.defect,
    [⟨(68957/62500), (15125337/10000000), (5429021/2000000)⟩],
    .empty⟩

theorem checked2780 : row2780.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 8 := by decide +kernel

def row2781 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10947973/10000000), (2954931/2000000), (6706137/2500000)⟩],
    .empty⟩

theorem checked2781 : row2781.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 9 := by decide +kernel

def row2782 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5407793/5000000), (7194413/5000000), (13229857/5000000)⟩],
    .empty⟩

theorem checked2782 : row2782.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 10 := by decide +kernel

def row2783 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1071429/1000000), (7021037/5000000), (13056943/5000000)⟩],
    .empty⟩

theorem checked2783 : row2783.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 11 := by decide +kernel

def row2784 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10581739/10000000), (1710441/1250000), (6431179/2500000)⟩],
    .empty⟩

theorem checked2784 : row2784.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 12 := by decide +kernel

def row2785 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10224517/10000000), (13307833/10000000), (12430779/5000000)⟩],
    .empty⟩

theorem checked2785 : row2785.check Seed.band06.val.rho (Seed.band06.val.signs[6]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed198 : SignedCertificate Seed.band06.val.rho
    (Seed.band06.val.signs[6]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2772, checked2772⟩
  | ⟨1, _⟩ => ⟨row2773, checked2773⟩
  | ⟨2, _⟩ => ⟨row2774, checked2774⟩
  | ⟨3, _⟩ => ⟨row2775, checked2775⟩
  | ⟨4, _⟩ => ⟨row2776, checked2776⟩
  | ⟨5, _⟩ => ⟨row2777, checked2777⟩
  | ⟨6, _⟩ => ⟨row2778, checked2778⟩
  | ⟨7, _⟩ => ⟨row2779, checked2779⟩
  | ⟨8, _⟩ => ⟨row2780, checked2780⟩
  | ⟨9, _⟩ => ⟨row2781, checked2781⟩
  | ⟨10, _⟩ => ⟨row2782, checked2782⟩
  | ⟨11, _⟩ => ⟨row2783, checked2783⟩
  | ⟨12, _⟩ => ⟨row2784, checked2784⟩
  | ⟨13, _⟩ => ⟨row2785, checked2785⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
