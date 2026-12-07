module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(123651/156250), (1835953/1250000), (22208031/10000000)⟩],
    .empty⟩

theorem checked952 : row952.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3941053/5000000), (1459761/1000000), (22135629/10000000)⟩],
    .empty⟩

theorem checked953 : row953.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(985661/1250000), (7229487/5000000), (5523709/2500000)⟩],
    .empty⟩

theorem checked954 : row954.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3943577/5000000), (895033/625000), (22050669/10000000)⟩],
    .empty⟩

theorem checked955 : row955.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7887701/10000000), (1418229/1000000), (880127/400000)⟩],
    .empty⟩

theorem checked956 : row956.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7861677/10000000), (14016157/10000000), (21928157/10000000)⟩],
    .empty⟩

theorem checked957 : row957.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3929793/5000000), (13878417/10000000), (21874207/10000000)⟩],
    .empty⟩

theorem checked958 : row958.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(491011/625000), (2748187/2000000), (21817067/10000000)⟩],
    .empty⟩

theorem checked959 : row959.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7851451/10000000), (13603729/10000000), (21756781/10000000)⟩],
    .empty⟩

theorem checked960 : row960.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1562201/2000000), (6715643/5000000), (108303/50000)⟩,
     ⟨(2803113/5000000), (1775529/2000000), (3299771/2500000)⟩],
    .empty⟩

theorem checked961 : row961.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7803661/10000000), (3325079/2500000), (21594227/10000000)⟩,
     ⟨(1399633/2500000), (8793267/10000000), (65821/50000)⟩],
    .empty⟩

theorem checked962 : row962.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1559003/2000000), (13169593/10000000), (21524841/10000000)⟩,
     ⟨(5590193/10000000), (4354401/5000000), (3281811/2500000)⟩],
    .empty⟩

theorem checked963 : row963.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1549789/2000000), (2602549/2000000), (5349261/2500000)⟩,
     ⟨(2786797/5000000), (4310069/5000000), (13058183/10000000)⟩],
    .empty⟩

theorem checked964 : row964.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3839571/5000000), (402581/312500), (10578213/5000000)⟩,
     ⟨(5530137/10000000), (8524997/10000000), (3223173/2500000)⟩],
    .empty⟩

theorem checked965 : row965.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed068 : SignedCertificate Seed.band02.val.rho
    (Seed.band02.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row952, checked952⟩
  | ⟨1, _⟩ => ⟨row953, checked953⟩
  | ⟨2, _⟩ => ⟨row954, checked954⟩
  | ⟨3, _⟩ => ⟨row955, checked955⟩
  | ⟨4, _⟩ => ⟨row956, checked956⟩
  | ⟨5, _⟩ => ⟨row957, checked957⟩
  | ⟨6, _⟩ => ⟨row958, checked958⟩
  | ⟨7, _⟩ => ⟨row959, checked959⟩
  | ⟨8, _⟩ => ⟨row960, checked960⟩
  | ⟨9, _⟩ => ⟨row961, checked961⟩
  | ⟨10, _⟩ => ⟨row962, checked962⟩
  | ⟨11, _⟩ => ⟨row963, checked963⟩
  | ⟨12, _⟩ => ⟨row964, checked964⟩
  | ⟨13, _⟩ => ⟨row965, checked965⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
