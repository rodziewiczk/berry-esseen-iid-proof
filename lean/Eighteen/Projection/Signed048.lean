module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row672 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2546611/10000000), (6463531/5000000), (5225229/5000000)⟩],
    .empty⟩

theorem checked672 : row672.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 0 := by decide +kernel

def row673 : ProjectionRecord :=
  ⟨.defect,
    [⟨(101933/400000), (12924753/10000000), (10508081/10000000)⟩],
    .empty⟩

theorem checked673 : row673.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 1 := by decide +kernel

def row674 : ProjectionRecord :=
  ⟨.defect,
    [⟨(157319/625000), (1275613/1000000), (2640421/2500000)⟩],
    .empty⟩

theorem checked674 : row674.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 2 := by decide +kernel

def row675 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2485811/10000000), (1573357/1250000), (10611249/10000000)⟩],
    .empty⟩

theorem checked675 : row675.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 3 := by decide +kernel

def row676 : ProjectionRecord :=
  ⟨.defect,
    [⟨(490899/2000000), (776069/625000), (5328383/5000000)⟩],
    .empty⟩

theorem checked676 : row676.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 4 := by decide +kernel

def row677 : ProjectionRecord :=
  ⟨.defect,
    [⟨(302909/1250000), (12247413/10000000), (5349113/5000000)⟩],
    .empty⟩

theorem checked677 : row677.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 5 := by decide +kernel

def row678 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2404133/10000000), (12106497/10000000), (10760179/10000000)⟩],
    .empty⟩

theorem checked678 : row678.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 6 := by decide +kernel

def row679 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1197251/5000000), (12022411/10000000), (10870753/10000000)⟩],
    .empty⟩

theorem checked679 : row679.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 7 := by decide +kernel

def row680 : ProjectionRecord :=
  ⟨.defect,
    [⟨(596167/2500000), (5968151/5000000), (10978451/10000000)⟩,
     ⟨(690439/5000000), (5896841/10000000), (1585171/2500000)⟩],
    .empty⟩

theorem checked680 : row680.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 8 := by decide +kernel

def row681 : ProjectionRecord :=
  ⟨.defect,
    [⟨(18552/78125), (11848209/10000000), (2217331/2000000)⟩,
     ⟨(697/5000), (2915617/5000000), (797561/1250000)⟩],
    .empty⟩

theorem checked681 : row681.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 9 := by decide +kernel

def row682 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2364489/10000000), (11758173/10000000), (279773/250000)⟩,
     ⟨(1405617/10000000), (5765407/10000000), (6406911/10000000)⟩],
    .empty⟩

theorem checked682 : row682.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 10 := by decide +kernel

def row683 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1177097/5000000), (11666239/10000000), (11291199/10000000)⟩,
     ⟨(1416957/10000000), (2849701/5000000), (803881/1250000)⟩],
    .empty⟩

theorem checked683 : row683.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 11 := by decide +kernel

def row684 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1171899/5000000), (231449/200000), (11387451/10000000)⟩,
     ⟨(142801/1000000), (2816631/5000000), (3226451/5000000)⟩],
    .empty⟩

theorem checked684 : row684.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 12 := by decide +kernel

def row685 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2333327/10000000), (2869213/2500000), (2266117/2000000)⟩],
    .empty⟩

theorem checked685 : row685.check Seed.band01.val.rho (Seed.band01.val.signs[16]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed048 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[16]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row672, checked672⟩
  | ⟨1, _⟩ => ⟨row673, checked673⟩
  | ⟨2, _⟩ => ⟨row674, checked674⟩
  | ⟨3, _⟩ => ⟨row675, checked675⟩
  | ⟨4, _⟩ => ⟨row676, checked676⟩
  | ⟨5, _⟩ => ⟨row677, checked677⟩
  | ⟨6, _⟩ => ⟨row678, checked678⟩
  | ⟨7, _⟩ => ⟨row679, checked679⟩
  | ⟨8, _⟩ => ⟨row680, checked680⟩
  | ⟨9, _⟩ => ⟨row681, checked681⟩
  | ⟨10, _⟩ => ⟨row682, checked682⟩
  | ⟨11, _⟩ => ⟨row683, checked683⟩
  | ⟨12, _⟩ => ⟨row684, checked684⟩
  | ⟨13, _⟩ => ⟨row685, checked685⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
