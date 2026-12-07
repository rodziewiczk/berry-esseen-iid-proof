module

public import Seventeen.Step

@[expose] public section

namespace Sharp.Seventeen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4536 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19862621/10000000), (20347011/10000000), (804407/200000)⟩],
    .empty⟩

theorem checked4536 : row4536.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 0 := by decide +kernel

def row4537 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19727903/10000000), (19888399/10000000), (39683477/10000000)⟩],
    .empty⟩

theorem checked4537 : row4537.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 1 := by decide +kernel

def row4538 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3922397/2000000), (19458989/10000000), (19576791/5000000)⟩],
    .empty⟩

theorem checked4538 : row4538.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 2 := by decide +kernel

def row4539 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3895067/2000000), (2378329/1250000), (1206449/312500)⟩],
    .empty⟩

theorem checked4539 : row4539.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 3 := by decide +kernel

def row4540 : ProjectionRecord :=
  ⟨.defect,
    [⟨(482347/250000), (9286089/5000000), (1188359/312500)⟩],
    .empty⟩

theorem checked4540 : row4540.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 4 := by decide +kernel

def row4541 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4773501/2500000), (18117633/10000000), (37433763/10000000)⟩],
    .empty⟩

theorem checked4541 : row4541.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 5 := by decide +kernel

def row4542 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9455183/5000000), (17703221/10000000), (18423423/5000000)⟩],
    .empty⟩

theorem checked4542 : row4542.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 6 := by decide +kernel

def row4543 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18684533/10000000), (17268897/10000000), (18115541/5000000)⟩],
    .empty⟩

theorem checked4543 : row4543.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 7 := by decide +kernel

def row4544 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9221461/5000000), (8417341/5000000), (35602991/10000000)⟩],
    .empty⟩

theorem checked4544 : row4544.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 8 := by decide +kernel

def row4545 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4547269/2500000), (2050383/1250000), (34964957/10000000)⟩],
    .empty⟩

theorem checked4545 : row4545.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 9 := by decide +kernel

def row4546 : ProjectionRecord :=
  ⟨.defect,
    [⟨(896187/500000), (3194877/2000000), (17158803/5000000)⟩],
    .empty⟩

theorem checked4546 : row4546.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 10 := by decide +kernel

def row4547 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8823841/5000000), (1943623/1250000), (33661549/10000000)⟩],
    .empty⟩

theorem checked4547 : row4547.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 11 := by decide +kernel

def row4548 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2140883/1250000), (1510669/1000000), (16316931/5000000)⟩],
    .empty⟩

theorem checked4548 : row4548.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 12 := by decide +kernel

def row4549 : ProjectionRecord :=
  ⟨.defect,
    [⟨(16427989/10000000), (7344641/5000000), (3126343/1000000)⟩],
    .empty⟩

theorem checked4549 : row4549.check Seed.band10.val.rho (Seed.band10.val.signs[4]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed324 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[4]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4536, checked4536⟩
  | ⟨1, _⟩ => ⟨row4537, checked4537⟩
  | ⟨2, _⟩ => ⟨row4538, checked4538⟩
  | ⟨3, _⟩ => ⟨row4539, checked4539⟩
  | ⟨4, _⟩ => ⟨row4540, checked4540⟩
  | ⟨5, _⟩ => ⟨row4541, checked4541⟩
  | ⟨6, _⟩ => ⟨row4542, checked4542⟩
  | ⟨7, _⟩ => ⟨row4543, checked4543⟩
  | ⟨8, _⟩ => ⟨row4544, checked4544⟩
  | ⟨9, _⟩ => ⟨row4545, checked4545⟩
  | ⟨10, _⟩ => ⟨row4546, checked4546⟩
  | ⟨11, _⟩ => ⟨row4547, checked4547⟩
  | ⟨12, _⟩ => ⟨row4548, checked4548⟩
  | ⟨13, _⟩ => ⟨row4549, checked4549⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Seventeen.Projection
