module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6711509/10000000), (18725247/10000000), (17325579/10000000)⟩],
    .empty⟩

theorem checked3808 : row3808.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row3809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(420817/625000), (18516509/10000000), (17707297/10000000)⟩],
    .empty⟩

theorem checked3809 : row3809.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row3810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3324183/5000000), (3611477/2000000), (3601667/2000000)⟩],
    .empty⟩

theorem checked3810 : row3810.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row3811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(268129/400000), (17559651/10000000), (18228597/10000000)⟩],
    .empty⟩

theorem checked3811 : row3811.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row3812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3419351/5000000), (17082249/10000000), (18426629/10000000)⟩],
    .empty⟩

theorem checked3812 : row3812.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row3813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3480393/5000000), (16598353/10000000), (9287931/5000000)⟩],
    .empty⟩

theorem checked3813 : row3813.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row3814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7041433/10000000), (16091513/10000000), (18654327/10000000)⟩],
    .empty⟩

theorem checked3814 : row3814.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row3815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7193089/10000000), (7881007/5000000), (3780509/2000000)⟩],
    .empty⟩

theorem checked3815 : row3815.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row3816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7348539/10000000), (7753931/5000000), (9619309/5000000)⟩],
    .empty⟩

theorem checked3816 : row3816.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row3817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3744337/5000000), (7615953/5000000), (9766031/5000000)⟩],
    .empty⟩

theorem checked3817 : row3817.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row3818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7612257/10000000), (14935187/10000000), (4945567/2500000)⟩],
    .empty⟩

theorem checked3818 : row3818.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row3819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1537299/2000000), (364743/250000), (9979137/5000000)⟩],
    .empty⟩

theorem checked3819 : row3819.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row3820 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7740647/10000000), (7117789/5000000), (20086347/10000000)⟩],
    .empty⟩

theorem checked3820 : row3820.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row3821 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1544083/2000000), (13895369/10000000), (19998023/10000000)⟩],
    .empty⟩

theorem checked3821 : row3821.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed272 : SignedCertificate Seed.band08.val.rho
    (Seed.band08.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row3808, checked3808⟩
  | ⟨1, _⟩ => ⟨row3809, checked3809⟩
  | ⟨2, _⟩ => ⟨row3810, checked3810⟩
  | ⟨3, _⟩ => ⟨row3811, checked3811⟩
  | ⟨4, _⟩ => ⟨row3812, checked3812⟩
  | ⟨5, _⟩ => ⟨row3813, checked3813⟩
  | ⟨6, _⟩ => ⟨row3814, checked3814⟩
  | ⟨7, _⟩ => ⟨row3815, checked3815⟩
  | ⟨8, _⟩ => ⟨row3816, checked3816⟩
  | ⟨9, _⟩ => ⟨row3817, checked3817⟩
  | ⟨10, _⟩ => ⟨row3818, checked3818⟩
  | ⟨11, _⟩ => ⟨row3819, checked3819⟩
  | ⟨12, _⟩ => ⟨row3820, checked3820⟩
  | ⟨13, _⟩ => ⟨row3821, checked3821⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
