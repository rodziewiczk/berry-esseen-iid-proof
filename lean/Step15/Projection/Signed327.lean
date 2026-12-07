module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4578 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19287867/10000000), (21620983/10000000), (7053963/2000000)⟩],
    .empty⟩

theorem checked4578 : row4578.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 0 := by decide +kernel

def row4579 : ProjectionRecord :=
  ⟨.defect,
    [⟨(773289/400000), (2108557/1000000), (17459191/5000000)⟩],
    .empty⟩

theorem checked4579 : row4579.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 1 := by decide +kernel

def row4580 : ProjectionRecord :=
  ⟨.defect,
    [⟨(19249211/10000000), (5120113/2500000), (34475767/10000000)⟩],
    .empty⟩

theorem checked4580 : row4580.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 2 := by decide +kernel

def row4581 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9592313/5000000), (622171/312500), (8506981/2500000)⟩],
    .empty⟩

theorem checked4581 : row4581.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 3 := by decide +kernel

def row4582 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2385281/1250000), (9666589/5000000), (8386063/2500000)⟩],
    .empty⟩

theorem checked4582 : row4582.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 4 := by decide +kernel

def row4583 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3781507/2000000), (18727849/10000000), (33007043/10000000)⟩],
    .empty⟩

theorem checked4583 : row4583.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 5 := by decide +kernel

def row4584 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18751479/10000000), (18156963/10000000), (32468563/10000000)⟩,
     ⟨(12349/10000), (2522911/2000000), (10318559/5000000)⟩],
    .empty⟩

theorem checked4584 : row4584.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 6 := by decide +kernel

def row4585 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4630129/2500000), (3511117/2000000), (31877751/10000000)⟩,
     ⟨(489129/400000), (762631/625000), (20214637/10000000)⟩],
    .empty⟩

theorem checked4585 : row4585.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 7 := by decide +kernel

def row4586 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3652767/2000000), (8487533/5000000), (31263/10000)⟩,
     ⟨(2417887/2000000), (1179039/1000000), (3953551/2000000)⟩],
    .empty⟩

theorem checked4586 : row4586.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 8 := by decide +kernel

def row4587 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17987271/10000000), (328069/200000), (1225133/400000)⟩,
     ⟨(11934339/10000000), (11381037/10000000), (9649727/5000000)⟩],
    .empty⟩

theorem checked4587 : row4587.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 9 := by decide +kernel

def row4588 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8820029/5000000), (15804423/10000000), (14973171/5000000)⟩,
     ⟨(470241/400000), (1371213/1250000), (18793037/10000000)⟩],
    .empty⟩

theorem checked4588 : row4588.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 10 := by decide +kernel

def row4589 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8659627/5000000), (3048409/2000000), (457363/156250)⟩,
     ⟨(11570663/10000000), (2641833/2500000), (9141461/5000000)⟩],
    .empty⟩

theorem checked4589 : row4589.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 11 := by decide +kernel

def row4590 : ProjectionRecord :=
  ⟨.defect,
    [⟨(421843/250000), (14655929/10000000), (14230707/5000000)⟩,
     ⟨(5662989/5000000), (10167399/10000000), (4413119/2500000)⟩],
    .empty⟩

theorem checked4590 : row4590.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 12 := by decide +kernel

def row4591 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3209089/2000000), (44081/31250), (27014987/10000000)⟩],
    .empty⟩

theorem checked4591 : row4591.check Seed.band10.val.rho (Seed.band10.val.signs[7]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed327 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[7]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4578, checked4578⟩
  | ⟨1, _⟩ => ⟨row4579, checked4579⟩
  | ⟨2, _⟩ => ⟨row4580, checked4580⟩
  | ⟨3, _⟩ => ⟨row4581, checked4581⟩
  | ⟨4, _⟩ => ⟨row4582, checked4582⟩
  | ⟨5, _⟩ => ⟨row4583, checked4583⟩
  | ⟨6, _⟩ => ⟨row4584, checked4584⟩
  | ⟨7, _⟩ => ⟨row4585, checked4585⟩
  | ⟨8, _⟩ => ⟨row4586, checked4586⟩
  | ⟨9, _⟩ => ⟨row4587, checked4587⟩
  | ⟨10, _⟩ => ⟨row4588, checked4588⟩
  | ⟨11, _⟩ => ⟨row4589, checked4589⟩
  | ⟨12, _⟩ => ⟨row4590, checked4590⟩
  | ⟨13, _⟩ => ⟨row4591, checked4591⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
