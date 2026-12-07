module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8011143/10000000), (9818787/5000000), (1540959/1000000)⟩],
    .empty⟩

theorem checked3850 : row3850.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row3851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4045417/5000000), (19592841/10000000), (15826569/10000000)⟩],
    .empty⟩

theorem checked3851 : row3851.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row3852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2002407/2500000), (19187313/10000000), (808813/500000)⟩],
    .empty⟩

theorem checked3852 : row3852.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row3853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7988551/10000000), (18839361/10000000), (129231/78125)⟩],
    .empty⟩

theorem checked3853 : row3853.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row3854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(159857/200000), (29251/15625), (533879/312500)⟩],
    .empty⟩

theorem checked3854 : row3854.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row3855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(799137/1000000), (18590519/10000000), (17606619/10000000)⟩],
    .empty⟩

theorem checked3855 : row3855.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row3856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7979407/10000000), (18435583/10000000), (18094617/10000000)⟩],
    .empty⟩

theorem checked3856 : row3856.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row3857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8014627/10000000), (912907/500000), (9274209/5000000)⟩],
    .empty⟩

theorem checked3857 : row3857.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row3858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2052983/2500000), (18060753/10000000), (3793727/2000000)⟩,
     ⟨(681143/1250000), (2496581/2500000), (11555023/10000000)⟩],
    .empty⟩

theorem checked3858 : row3858.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row3859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8367139/10000000), (8907433/5000000), (19325887/10000000)⟩,
     ⟨(1389879/2500000), (4888187/5000000), (11772729/10000000)⟩],
    .empty⟩

theorem checked3859 : row3859.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row3860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8510587/10000000), (4387031/2500000), (4911487/2500000)⟩,
     ⟨(349727/625000), (9558699/10000000), (11751293/10000000)⟩],
    .empty⟩

theorem checked3860 : row3860.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row3861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8670751/10000000), (17286903/10000000), (3990411/2000000)⟩,
     ⟨(2812241/5000000), (4668551/5000000), (5855259/5000000)⟩],
    .empty⟩

theorem checked3861 : row3861.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row3862 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4393377/5000000), (16981019/10000000), (4039057/2000000)⟩,
     ⟨(2820621/5000000), (9106069/10000000), (11633687/10000000)⟩],
    .empty⟩

theorem checked3862 : row3862.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row3863 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1108219/1250000), (16656881/10000000), (20347049/10000000)⟩,
     ⟨(1396617/2500000), (443309/500000), (11328081/10000000)⟩],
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

end Sharp.Seventeen.Projection
