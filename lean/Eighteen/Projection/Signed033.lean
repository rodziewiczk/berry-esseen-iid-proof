module

public import Eighteen.Step

@[expose] public section

namespace Sharp.Eighteen.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row462 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5789283/10000000), (2645623/2000000), (10500701/5000000)⟩],
    .empty⟩

theorem checked462 : row462.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 0 := by decide +kernel

def row463 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5789891/10000000), (13217321/10000000), (20985723/10000000)⟩],
    .empty⟩

theorem checked463 : row463.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 1 := by decide +kernel

def row464 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5790333/10000000), (13206003/10000000), (20969479/10000000)⟩],
    .empty⟩

theorem checked464 : row464.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 2 := by decide +kernel

def row465 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1154041/2000000), (13164527/10000000), (10463513/5000000)⟩],
    .empty⟩

theorem checked465 : row465.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 3 := by decide +kernel

def row466 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1154063/2000000), (409721/312500), (20909689/10000000)⟩],
    .empty⟩

theorem checked466 : row466.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 4 := by decide +kernel

def row467 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2885129/5000000), (13058463/10000000), (4178359/2000000)⟩],
    .empty⟩

theorem checked467 : row467.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 5 := by decide +kernel

def row468 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1154007/2000000), (3251473/2500000), (5218337/2500000)⟩],
    .empty⟩

theorem checked468 : row468.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 6 := by decide +kernel

def row469 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2884823/5000000), (6476681/5000000), (20854351/10000000)⟩],
    .empty⟩

theorem checked469 : row469.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 7 := by decide +kernel

def row470 : ProjectionRecord :=
  ⟨.defect,
    [⟨(576909/1000000), (12900873/10000000), (2604351/1250000)⟩],
    .empty⟩

theorem checked470 : row470.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 8 := by decide +kernel

def row471 : ProjectionRecord :=
  ⟨.defect,
    [⟨(360523/625000), (12848427/10000000), (32523/15625)⟩],
    .empty⟩

theorem checked471 : row471.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 9 := by decide +kernel

def row472 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5762539/10000000), (511841/400000), (20775409/10000000)⟩],
    .empty⟩

theorem checked472 : row472.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 10 := by decide +kernel

def row473 : ProjectionRecord :=
  ⟨.defect,
    [⟨(8976/15625), (12743667/10000000), (10345249/5000000)⟩],
    .empty⟩

theorem checked473 : row473.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 11 := by decide +kernel

def row474 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5710453/10000000), (12668971/10000000), (10292423/5000000)⟩],
    .empty⟩

theorem checked474 : row474.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 12 := by decide +kernel

def row475 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2846141/5000000), (12616717/10000000), (10249447/5000000)⟩],
    .empty⟩

theorem checked475 : row475.check Seed.band01.val.rho (Seed.band01.val.signs[1]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed033 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[1]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row462, checked462⟩
  | ⟨1, _⟩ => ⟨row463, checked463⟩
  | ⟨2, _⟩ => ⟨row464, checked464⟩
  | ⟨3, _⟩ => ⟨row465, checked465⟩
  | ⟨4, _⟩ => ⟨row466, checked466⟩
  | ⟨5, _⟩ => ⟨row467, checked467⟩
  | ⟨6, _⟩ => ⟨row468, checked468⟩
  | ⟨7, _⟩ => ⟨row469, checked469⟩
  | ⟨8, _⟩ => ⟨row470, checked470⟩
  | ⟨9, _⟩ => ⟨row471, checked471⟩
  | ⟨10, _⟩ => ⟨row472, checked472⟩
  | ⟨11, _⟩ => ⟨row473, checked473⟩
  | ⟨12, _⟩ => ⟨row474, checked474⟩
  | ⟨13, _⟩ => ⟨row475, checked475⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Eighteen.Projection
