module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(465163/625000), (9764251/5000000), (7645567/5000000)⟩],
    .empty⟩

theorem checked3850 : row3850.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row3851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(939267/1250000), (9741049/5000000), (3926707/2500000)⟩],
    .empty⟩

theorem checked3851 : row3851.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row3852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3717959/5000000), (4768909/2500000), (3211441/2000000)⟩],
    .empty⟩

theorem checked3852 : row3852.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row3853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(741227/1000000), (1170323/625000), (16421571/10000000)⟩],
    .empty⟩

theorem checked3853 : row3853.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row3854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7414431/10000000), (9302367/5000000), (4241009/2500000)⟩],
    .empty⟩

theorem checked3854 : row3854.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row3855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(29643/40000), (18472467/10000000), (273219/156250)⟩],
    .empty⟩

theorem checked3855 : row3855.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row3856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7397607/10000000), (9157849/5000000), (224673/125000)⟩],
    .empty⟩

theorem checked3856 : row3856.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row3857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1857911/2500000), (18136383/10000000), (18427427/10000000)⟩],
    .empty⟩

theorem checked3857 : row3857.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row3858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7615501/10000000), (17936709/10000000), (18847007/10000000)⟩],
    .empty⟩

theorem checked3858 : row3858.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row3859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(776181/1000000), (17690233/10000000), (9602631/5000000)⟩,
     ⟨(5170259/10000000), (4836143/5000000), (11594271/10000000)⟩],
    .empty⟩

theorem checked3859 : row3859.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row3860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7897043/10000000), (17422891/10000000), (19526253/10000000)⟩,
     ⟨(5200363/10000000), (4727169/5000000), (11562273/10000000)⟩],
    .empty⟩

theorem checked3860 : row3860.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row3861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8046333/10000000), (17159701/10000000), (19831909/10000000)⟩,
     ⟨(1044621/2000000), (4616163/5000000), (11508993/10000000)⟩],
    .empty⟩

theorem checked3861 : row3861.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row3862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2038927/2500000), (4213301/2500000), (20075921/10000000)⟩,
     ⟨(261737/500000), (4500743/5000000), (11419999/10000000)⟩],
    .empty⟩

theorem checked3862 : row3862.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row3863 : ProjectionRecord :=
  ⟨.defect,
    [⟨(514387/625000), (826423/500000), (20228243/10000000)⟩,
     ⟨(5202873/10000000), (8762237/10000000), (11181133/10000000)⟩],
    .empty⟩

theorem checked3863 : row3863.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed275 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3850, checked3850⟩
  | ⟨1, _⟩ => ⟨row3851, checked3851⟩
  | ⟨2, _⟩ => ⟨row3852, checked3852⟩
  | ⟨3, _⟩ => ⟨row3853, checked3853⟩
  | ⟨4, _⟩ => ⟨row3854, checked3854⟩
  | ⟨5, _⟩ => ⟨row3855, checked3855⟩
  | ⟨6, _⟩ => ⟨row3856, checked3856⟩
  | ⟨7, _⟩ => ⟨row3857, checked3857⟩
  | ⟨8, _⟩ => ⟨row3858, checked3858⟩
  | ⟨9, _⟩ => ⟨row3859, checked3859⟩
  | ⟨10, _⟩ => ⟨row3860, checked3860⟩
  | ⟨11, _⟩ => ⟨row3861, checked3861⟩
  | ⟨12, _⟩ => ⟨row3862, checked3862⟩
  | ⟨13, _⟩ => ⟨row3863, checked3863⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
