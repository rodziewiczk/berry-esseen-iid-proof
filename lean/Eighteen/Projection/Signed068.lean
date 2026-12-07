module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3164051/5000000), (1793543/1250000), (21905199/10000000)⟩],
    .empty⟩

theorem checked952 : row952.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6307781/10000000), (7133271/5000000), (4368069/2000000)⟩],
    .empty⟩

theorem checked953 : row953.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6310339/10000000), (14128601/10000000), (21800541/10000000)⟩],
    .empty⟩

theorem checked954 : row954.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1262361/2000000), (6995429/5000000), (1087867/500000)⟩],
    .empty⟩

theorem checked955 : row955.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6312179/10000000), (1385333/1000000), (5427697/2500000)⟩],
    .empty⟩

theorem checked956 : row956.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6294273/10000000), (3423121/2500000), (21640751/10000000)⟩],
    .empty⟩

theorem checked957 : row957.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(314623/500000), (13555463/10000000), (2698461/1250000)⟩],
    .empty⟩

theorem checked958 : row958.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1257911/2000000), (13421907/10000000), (5382853/2500000)⟩],
    .empty⟩

theorem checked959 : row959.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6285561/10000000), (6645577/5000000), (21471969/10000000)⟩],
    .empty⟩

theorem checked960 : row960.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3128871/5000000), (6565423/5000000), (2672863/1250000)⟩],
    .empty⟩

theorem checked961 : row961.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(312579/500000), (1625073/1250000), (21317317/10000000)⟩],
    .empty⟩

theorem checked962 : row962.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3122171/5000000), (6435289/5000000), (10624349/5000000)⟩],
    .empty⟩

theorem checked963 : row963.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6209757/10000000), (794923/625000), (10562707/5000000)⟩],
    .empty⟩

theorem checked964 : row964.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(96123/156250), (6294673/5000000), (10442297/5000000)⟩],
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

end Sharp.Eighteen.Projection
