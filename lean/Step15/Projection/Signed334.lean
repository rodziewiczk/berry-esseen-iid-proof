module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5249167/5000000), (20269107/10000000), (11070481/5000000)⟩],
    .empty⟩

theorem checked4676 : row4676.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 0 := by decide +kernel

def row4677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5392339/5000000), (10146627/5000000), (5618511/2500000)⟩],
    .empty⟩

theorem checked4677 : row4677.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 1 := by decide +kernel

def row4678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11050937/10000000), (3949061/2000000), (5683787/2500000)⟩],
    .empty⟩

theorem checked4678 : row4678.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 2 := by decide +kernel

def row4679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1406383/1250000), (153241/80000), (22898149/10000000)⟩],
    .empty⟩

theorem checked4679 : row4679.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 3 := by decide +kernel

def row4680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11471707/10000000), (18591243/10000000), (11513951/5000000)⟩],
    .empty⟩

theorem checked4680 : row4680.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 4 := by decide +kernel

def row4681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2322911/2000000), (8992013/5000000), (1441399/625000)⟩],
    .empty⟩

theorem checked4681 : row4681.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 5 := by decide +kernel

def row4682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11725721/10000000), (17370619/10000000), (23037267/10000000)⟩],
    .empty⟩

theorem checked4682 : row4682.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 6 := by decide +kernel

def row4683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11803939/10000000), (130879/78125), (5738859/2500000)⟩],
    .empty⟩

theorem checked4683 : row4683.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 7 := by decide +kernel

def row4684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(11851443/10000000), (8070817/5000000), (11411017/5000000)⟩],
    .empty⟩

theorem checked4684 : row4684.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 8 := by decide +kernel

def row4685 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2987949/2500000), (15682727/10000000), (4575721/2000000)⟩,
     ⟨(421091/625000), (4489619/5000000), (13232611/10000000)⟩],
    .empty⟩

theorem checked4685 : row4685.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 9 := by decide +kernel

def row4686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6033229/5000000), (15318431/10000000), (11536921/5000000)⟩,
     ⟨(3383951/5000000), (1737423/2000000), (13157219/10000000)⟩],
    .empty⟩

theorem checked4686 : row4686.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 10 := by decide +kernel

def row4687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12148651/10000000), (14930753/10000000), (11606923/5000000)⟩,
     ⟨(6777797/10000000), (524203/625000), (6519157/5000000)⟩],
    .empty⟩

theorem checked4687 : row4687.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 11 := by decide +kernel

def row4688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(12192163/10000000), (2903537/2000000), (4659003/2000000)⟩,
     ⟨(270579/400000), (4040097/5000000), (6435947/5000000)⟩],
    .empty⟩

theorem checked4688 : row4688.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 12 := by decide +kernel

def row4689 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(11806101/10000000), (7044489/5000000), (226473/100000)⟩],
    .empty⟩

theorem checked4689 : row4689.check Seed.band10.val.rho (Seed.band10.val.signs[14]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed334 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[14]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4676, checked4676⟩
  | ⟨1, _⟩ => ⟨row4677, checked4677⟩
  | ⟨2, _⟩ => ⟨row4678, checked4678⟩
  | ⟨3, _⟩ => ⟨row4679, checked4679⟩
  | ⟨4, _⟩ => ⟨row4680, checked4680⟩
  | ⟨5, _⟩ => ⟨row4681, checked4681⟩
  | ⟨6, _⟩ => ⟨row4682, checked4682⟩
  | ⟨7, _⟩ => ⟨row4683, checked4683⟩
  | ⟨8, _⟩ => ⟨row4684, checked4684⟩
  | ⟨9, _⟩ => ⟨row4685, checked4685⟩
  | ⟨10, _⟩ => ⟨row4686, checked4686⟩
  | ⟨11, _⟩ => ⟨row4687, checked4687⟩
  | ⟨12, _⟩ => ⟨row4688, checked4688⟩
  | ⟨13, _⟩ => ⟨row4689, checked4689⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
