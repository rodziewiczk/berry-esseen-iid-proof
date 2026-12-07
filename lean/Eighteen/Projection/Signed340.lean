module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4760 : ProjectionRecord :=
  ⟨.defect,
    [⟨(74299/80000), (5226007/2500000), (16045347/10000000)⟩],
    .empty⟩

theorem checked4760 : row4760.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 0 := by decide +kernel

def row4761 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1884611/2000000), (10475429/5000000), (1655073/1000000)⟩],
    .empty⟩

theorem checked4761 : row4761.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 1 := by decide +kernel

def row4762 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9389877/10000000), (5142299/2500000), (17039247/10000000)⟩],
    .empty⟩

theorem checked4762 : row4762.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 2 := by decide +kernel

def row4763 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4729579/5000000), (204583/100000), (8864241/5000000)⟩],
    .empty⟩

theorem checked4763 : row4763.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 3 := by decide +kernel

def row4764 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9499421/10000000), (10192231/5000000), (737259/400000)⟩],
    .empty⟩

theorem checked4764 : row4764.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 4 := by decide +kernel

def row4765 : ProjectionRecord :=
  ⟨.defect,
    [⟨(949641/1000000), (5064267/2500000), (3814739/2000000)⟩],
    .empty⟩

theorem checked4765 : row4765.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 5 := by decide +kernel

def row4766 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1189033/1250000), (804971/400000), (19701609/10000000)⟩],
    .empty⟩

theorem checked4766 : row4766.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 6 := by decide +kernel

def row4767 : ProjectionRecord :=
  ⟨.defect,
    [⟨(95489/100000), (19940773/10000000), (4053209/2000000)⟩],
    .empty⟩

theorem checked4767 : row4767.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 7 := by decide +kernel

def row4768 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4913589/5000000), (617169/312500), (20807229/10000000)⟩,
     ⟨(850957/1250000), (11133871/10000000), (3280477/2500000)⟩],
    .empty⟩

theorem checked4768 : row4768.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 8 := by decide +kernel

def row4769 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5033633/5000000), (4877671/2500000), (21283769/10000000)⟩,
     ⟨(69751/100000), (2181447/2000000), (3359569/2500000)⟩],
    .empty⟩

theorem checked4769 : row4769.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 9 := by decide +kernel

def row4770 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1282419/1250000), (960983/500000), (4337921/2000000)⟩,
     ⟨(3526433/5000000), (5332827/5000000), (13504837/10000000)⟩],
    .empty⟩

theorem checked4770 : row4770.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 10 := by decide +kernel

def row4771 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10463741/10000000), (18926021/10000000), (4414029/2000000)⟩,
     ⟨(7075981/10000000), (5208757/5000000), (13429747/10000000)⟩],
    .empty⟩

theorem checked4771 : row4771.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 11 := by decide +kernel

def row4772 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10652701/10000000), (3722163/2000000), (5601259/2500000)⟩,
     ⟨(1416957/2000000), (5080423/5000000), (13319099/10000000)⟩,
     ⟨(6713689/10000000), (4791951/5000000), (12048463/10000000)⟩],
    .empty⟩

theorem checked4772 : row4772.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 12 := by decide +kernel

def row4773 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(5393563/5000000), (364913/200000), (11333227/5000000)⟩,
     ⟨(1738763/2500000), (9892599/10000000), (12829673/10000000)⟩],
    .empty⟩

theorem checked4773 : row4773.check Seed.band10.val.rho (Seed.band10.val.signs[20]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed340 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[20]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4760, checked4760⟩
  | ⟨1, _⟩ => ⟨row4761, checked4761⟩
  | ⟨2, _⟩ => ⟨row4762, checked4762⟩
  | ⟨3, _⟩ => ⟨row4763, checked4763⟩
  | ⟨4, _⟩ => ⟨row4764, checked4764⟩
  | ⟨5, _⟩ => ⟨row4765, checked4765⟩
  | ⟨6, _⟩ => ⟨row4766, checked4766⟩
  | ⟨7, _⟩ => ⟨row4767, checked4767⟩
  | ⟨8, _⟩ => ⟨row4768, checked4768⟩
  | ⟨9, _⟩ => ⟨row4769, checked4769⟩
  | ⟨10, _⟩ => ⟨row4770, checked4770⟩
  | ⟨11, _⟩ => ⟨row4771, checked4771⟩
  | ⟨12, _⟩ => ⟨row4772, checked4772⟩
  | ⟨13, _⟩ => ⟨row4773, checked4773⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
