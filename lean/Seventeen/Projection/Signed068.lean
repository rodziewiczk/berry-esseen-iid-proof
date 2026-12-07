module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row952 : ProjectionRecord :=
  ⟨.defect,
    [⟨(677653/1000000), (14440277/10000000), (21987281/10000000)⟩],
    .empty⟩

theorem checked952 : row952.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row953 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6753231/10000000), (7178059/5000000), (876811/400000)⟩],
    .empty⟩

theorem checked953 : row953.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row954 : ProjectionRecord :=
  ⟨.defect,
    [⟨(52781/78125), (14217983/10000000), (21880199/10000000)⟩],
    .empty⟩

theorem checked954 : row954.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row955 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1689387/2500000), (14080043/10000000), (5459183/2500000)⟩],
    .empty⟩

theorem checked955 : row955.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row956 : ProjectionRecord :=
  ⟨.defect,
    [⟨(422373/625000), (3485579/2500000), (21789921/10000000)⟩],
    .empty⟩

theorem checked956 : row956.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row957 : ProjectionRecord :=
  ⟨.defect,
    [⟨(842239/1250000), (13779989/10000000), (43437/20000)⟩],
    .empty⟩

theorem checked957 : row957.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row958 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3368007/5000000), (13642767/10000000), (21665193/10000000)⟩],
    .empty⟩

theorem checked958 : row958.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row959 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6732957/10000000), (13505809/10000000), (10804339/5000000)⟩],
    .empty⟩

theorem checked959 : row959.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row960 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3364373/5000000), (13374377/10000000), (10774501/5000000)⟩],
    .empty⟩

theorem checked960 : row960.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row961 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3348771/5000000), (1651487/1250000), (4291583/2000000)⟩],
    .empty⟩

theorem checked961 : row961.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row962 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6691031/10000000), (3270359/2500000), (21392111/10000000)⟩],
    .empty⟩

theorem checked962 : row962.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row963 : ProjectionRecord :=
  ⟨.defect,
    [⟨(6683377/10000000), (12951227/10000000), (21323279/10000000)⟩],
    .empty⟩

theorem checked963 : row963.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row964 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3322827/5000000), (12798011/10000000), (1059937/500000)⟩],
    .empty⟩

theorem checked964 : row964.check Seed.band02.val.rho (Seed.band02.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row965 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1646069/2500000), (12668383/10000000), (1309873/625000)⟩],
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

end Sharp.Seventeen.Projection
