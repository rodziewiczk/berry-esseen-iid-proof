module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4592 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2264753/1250000), (875503/400000), (33580133/10000000)⟩],
    .empty⟩

theorem checked4592 : row4592.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 0 := by decide +kernel

def row4593 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18162397/10000000), (2660197/1250000), (16641811/5000000)⟩],
    .empty⟩

theorem checked4593 : row4593.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 1 := by decide +kernel

def row4594 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9108067/5000000), (161749/78125), (32969649/10000000)⟩],
    .empty⟩

theorem checked4594 : row4594.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 2 := by decide +kernel

def row4595 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18140983/10000000), (10028811/5000000), (32560423/10000000)⟩],
    .empty⟩

theorem checked4595 : row4595.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 3 := by decide +kernel

def row4596 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9041343/5000000), (19446357/10000000), (6428557/2000000)⟩],
    .empty⟩

theorem checked4596 : row4596.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 4 := by decide +kernel

def row4597 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3597/2000), (4707711/2500000), (31686093/10000000)⟩],
    .empty⟩

theorem checked4597 : row4597.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 5 := by decide +kernel

def row4598 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17813397/10000000), (227343/125000), (31172707/10000000)⟩,
     ⟨(2903933/2500000), (1233377/1000000), (9877119/5000000)⟩],
    .empty⟩

theorem checked4598 : row4598.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 6 := by decide +kernel

def row4599 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8808711/5000000), (17550909/10000000), (7658049/2500000)⟩,
     ⟨(11507241/10000000), (11907491/10000000), (2420857/1250000)⟩],
    .empty⟩

theorem checked4599 : row4599.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 7 := by decide +kernel

def row4600 : ProjectionRecord :=
  ⟨.defect,
    [⟨(17428057/10000000), (1695287/1000000), (15041521/5000000)⟩,
     ⟨(11381747/10000000), (5741923/5000000), (2370079/1250000)⟩],
    .empty⟩

theorem checked4600 : row4600.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 8 := by decide +kernel

def row4601 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4292529/2500000), (16341029/10000000), (3685533/1250000)⟩,
     ⟨(11230819/10000000), (5528583/5000000), (18512227/10000000)⟩],
    .empty⟩

theorem checked4601 : row4601.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 9 := by decide +kernel

def row4602 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3369417/2000000), (15707721/10000000), (14419407/5000000)⟩,
     ⟨(11055923/10000000), (5317467/5000000), (18024091/10000000)⟩],
    .empty⟩

theorem checked4602 : row4602.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 10 := by decide +kernel

def row4603 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8270111/5000000), (15106957/10000000), (14096351/5000000)⟩,
     ⟨(10870089/10000000), (10230279/10000000), (17524001/10000000)⟩],
    .empty⟩

theorem checked4603 : row4603.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 11 := by decide +kernel

def row4604 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3234647/2000000), (3621909/2500000), (27503959/10000000)⟩,
     ⟨(5331827/5000000), (2456359/2500000), (16987587/10000000)⟩],
    .empty⟩

theorem checked4604 : row4604.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 12 := by decide +kernel

def row4605 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(7686679/5000000), (347537/250000), (26111801/10000000)⟩],
    .empty⟩

theorem checked4605 : row4605.check Seed.band10.val.rho (Seed.band10.val.signs[8]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed328 : SignedCertificate Seed.band10.val.rho
    (Seed.band10.val.signs[8]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4592, checked4592⟩
  | ⟨1, _⟩ => ⟨row4593, checked4593⟩
  | ⟨2, _⟩ => ⟨row4594, checked4594⟩
  | ⟨3, _⟩ => ⟨row4595, checked4595⟩
  | ⟨4, _⟩ => ⟨row4596, checked4596⟩
  | ⟨5, _⟩ => ⟨row4597, checked4597⟩
  | ⟨6, _⟩ => ⟨row4598, checked4598⟩
  | ⟨7, _⟩ => ⟨row4599, checked4599⟩
  | ⟨8, _⟩ => ⟨row4600, checked4600⟩
  | ⟨9, _⟩ => ⟨row4601, checked4601⟩
  | ⟨10, _⟩ => ⟨row4602, checked4602⟩
  | ⟨11, _⟩ => ⟨row4603, checked4603⟩
  | ⟨12, _⟩ => ⟨row4604, checked4604⟩
  | ⟨13, _⟩ => ⟨row4605, checked4605⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
