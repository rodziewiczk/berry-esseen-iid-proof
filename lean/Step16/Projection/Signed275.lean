module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3850 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8677557/10000000), (19766841/10000000), (15550113/10000000)⟩],
    .empty⟩

theorem checked3850 : row3850.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row3851 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1753433/2000000), (3944801/2000000), (1996029/1250000)⟩],
    .empty⟩

theorem checked3851 : row3851.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row3852 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8682883/10000000), (9659759/5000000), (16317067/10000000)⟩],
    .empty⟩

theorem checked3852 : row3852.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row3853 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8665433/10000000), (474361/250000), (3336681/2000000)⟩],
    .empty⟩

theorem checked3853 : row3853.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row3854 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2168121/2500000), (9428833/5000000), (689041/400000)⟩],
    .empty⟩

theorem checked3854 : row3854.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row3855 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8673939/10000000), (2341253/1250000), (4437273/2500000)⟩],
    .empty⟩

theorem checked3855 : row3855.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row3856 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8663641/10000000), (2322147/1250000), (284957/156250)⟩],
    .empty⟩

theorem checked3856 : row3856.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row3857 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8700127/10000000), (3680373/2000000), (3738251/2000000)⟩,
     ⟨(5761461/10000000), (5152883/5000000), (1148951/1000000)⟩],
    .empty⟩

theorem checked3857 : row3857.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row3858 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8913053/10000000), (227589/125000), (4778049/2500000)⟩,
     ⟨(5896311/10000000), (10109993/10000000), (2352777/2000000)⟩],
    .empty⟩

theorem checked3858 : row3858.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row3859 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1134789/1250000), (4490477/2500000), (4867069/2500000)⟩,
     ⟨(6020153/10000000), (9900707/10000000), (11991939/10000000)⟩],
    .empty⟩

theorem checked3859 : row3859.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row3860 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9231039/10000000), (17695857/10000000), (19787251/10000000)⟩,
     ⟨(3032277/5000000), (1936691/2000000), (239681/200000)⟩],
    .empty⟩

theorem checked3860 : row3860.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row3861 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9403789/10000000), (17436881/10000000), (10046923/5000000)⟩,
     ⟨(1525533/2500000), (1892501/2000000), (747471/625000)⟩],
    .empty⟩

theorem checked3861 : row3861.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row3862 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(4763637/5000000), (2141463/1250000), (4067233/2000000)⟩,
     ⟨(3063257/5000000), (576963/625000), (11898653/10000000)⟩],
    .empty⟩

theorem checked3862 : row3862.check Seed.band08.val.rho (Seed.band08.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row3863 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(9611367/10000000), (3361653/2000000), (20487277/10000000)⟩,
     ⟨(6036377/10000000), (4494767/5000000), (11505051/10000000)⟩],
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

end Sharp.Step16.Projection
