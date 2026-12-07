module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4648 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1303989/1000000), (2680243/1250000), (26123209/10000000)⟩],
    .empty⟩

theorem checked4648 : row4648.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 0 := by decide +kernel

def row4649 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13308343/10000000), (5225581/2500000), (3283899/1250000)⟩],
    .empty⟩

theorem checked4649 : row4649.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 1 := by decide +kernel

def row4650 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2700617/2000000), (5075371/2500000), (13161527/5000000)⟩],
    .empty⟩

theorem checked4650 : row4650.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 2 := by decide +kernel

def row4651 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13665101/10000000), (19692733/10000000), (2631131/1000000)⟩],
    .empty⟩

theorem checked4651 : row4651.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 3 := by decide +kernel

def row4652 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6896381/5000000), (9538761/5000000), (6559827/2500000)⟩],
    .empty⟩

theorem checked4652 : row4652.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 4 := by decide +kernel

def row4653 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13884973/10000000), (18457273/10000000), (13055157/5000000)⟩],
    .empty⟩

theorem checked4653 : row4653.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 5 := by decide +kernel

def row4654 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1737239/1250000), (8901227/5000000), (25901261/10000000)⟩],
    .empty⟩

theorem checked4654 : row4654.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 6 := by decide +kernel

def row4655 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1386869/1000000), (8570629/5000000), (12819221/5000000)⟩],
    .empty⟩

theorem checked4655 : row4655.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 7 := by decide +kernel

def row4656 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13810029/10000000), (4121/2500), (25332221/10000000)⟩,
     ⟨(4121667/5000000), (1007523/1000000), (15200093/10000000)⟩],
    .empty⟩

theorem checked4656 : row4656.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 8 := by decide +kernel

def row4657 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1371047/1000000), (3959479/2500000), (24978073/10000000)⟩,
     ⟨(8150091/10000000), (9656897/10000000), (596727/400000)⟩],
    .empty⟩

theorem checked4657 : row4657.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 9 := by decide +kernel

def row4658 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13582731/10000000), (7604987/5000000), (4917169/2000000)⟩,
     ⟨(8037001/10000000), (1848263/2000000), (1824761/1250000)⟩],
    .empty⟩

theorem checked4658 : row4658.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 10 := by decide +kernel

def row4659 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1350291/1000000), (14695263/10000000), (24363467/10000000)⟩,
     ⟨(7997673/10000000), (1781287/2000000), (14343891/10000000)⟩],
    .empty⟩

theorem checked4659 : row4659.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 11 := by decide +kernel

def row4660 : ProjectionRecord :=
  ⟨.defect,
    [⟨(13449741/10000000), (14267899/10000000), (24327549/10000000)⟩,
     ⟨(318223/400000), (2147489/2500000), (281993/200000)⟩],
    .empty⟩

theorem checked4660 : row4660.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 12 := by decide +kernel

def row4661 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(13136139/10000000), (2765527/2000000), (11933559/5000000)⟩],
    .empty⟩

theorem checked4661 : row4661.check Seed.band10.val.rho (Seed.band10.val.signs[12]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed332 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[12]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4648, checked4648⟩
  | ⟨1, _⟩ => ⟨row4649, checked4649⟩
  | ⟨2, _⟩ => ⟨row4650, checked4650⟩
  | ⟨3, _⟩ => ⟨row4651, checked4651⟩
  | ⟨4, _⟩ => ⟨row4652, checked4652⟩
  | ⟨5, _⟩ => ⟨row4653, checked4653⟩
  | ⟨6, _⟩ => ⟨row4654, checked4654⟩
  | ⟨7, _⟩ => ⟨row4655, checked4655⟩
  | ⟨8, _⟩ => ⟨row4656, checked4656⟩
  | ⟨9, _⟩ => ⟨row4657, checked4657⟩
  | ⟨10, _⟩ => ⟨row4658, checked4658⟩
  | ⟨11, _⟩ => ⟨row4659, checked4659⟩
  | ⟨12, _⟩ => ⟨row4660, checked4660⟩
  | ⟨13, _⟩ => ⟨row4661, checked4661⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
