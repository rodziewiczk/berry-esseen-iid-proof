module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row3808 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7311093/10000000), (2361769/1250000), (1094003/625000)⟩],
    .empty⟩

theorem checked3808 : row3808.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row3809 : ProjectionRecord :=
  ⟨.defect,
    [⟨(917063/1250000), (3735983/2000000), (8949969/5000000)⟩],
    .empty⟩

theorem checked3809 : row3809.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row3810 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7249693/10000000), (18223041/10000000), (284597/156250)⟩],
    .empty⟩

theorem checked3810 : row3810.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row3811 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1839509/2500000), (4438789/2500000), (18475369/10000000)⟩],
    .empty⟩

theorem checked3811 : row3811.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row3812 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3739071/5000000), (17249979/10000000), (3731657/2000000)⟩],
    .empty⟩

theorem checked3812 : row3812.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row3813 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3808853/5000000), (16768019/10000000), (941101/500000)⟩],
    .empty⟩

theorem checked3813 : row3813.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row3814 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7711417/10000000), (3252299/2000000), (18913957/10000000)⟩],
    .empty⟩

theorem checked3814 : row3814.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row3815 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1979653/2500000), (15965383/10000000), (9603777/5000000)⟩],
    .empty⟩

theorem checked3815 : row3815.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row3816 : ProjectionRecord :=
  ⟨.defect,
    [⟨(404693/500000), (15712583/10000000), (19561069/10000000)⟩],
    .empty⟩

theorem checked3816 : row3816.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row3817 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4126639/5000000), (964873/625000), (4968233/2500000)⟩],
    .empty⟩

theorem checked3817 : row3817.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row3818 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4179337/5000000), (1510929/1000000), (20113351/10000000)⟩,
     ⟨(4576263/10000000), (7923987/10000000), (5487287/5000000)⟩],
    .empty⟩

theorem checked3818 : row3818.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row3819 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8482479/10000000), (7397023/5000000), (5085079/2500000)⟩,
     ⟨(4596407/10000000), (3842163/5000000), (10910471/10000000)⟩],
    .empty⟩

theorem checked3819 : row3819.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row3820 : ProjectionRecord :=
  ⟨.defect,
    [⟨(213837/250000), (7216281/5000000), (20497873/10000000)⟩,
     ⟨(4602589/10000000), (743687/1000000), (10805869/10000000)⟩],
    .empty⟩

theorem checked3820 : row3820.check Seed.band08.val.rho (Seed.band08.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row3821 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(428339/500000), (7046843/5000000), (10243101/5000000)⟩],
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

end Sharp.Step16.Projection
