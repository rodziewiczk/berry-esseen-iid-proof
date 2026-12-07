module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row686 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3223151/10000000), (2711073/2000000), (2112247/2000000)⟩,
     ⟨(181977/1000000), (699113/1000000), (1522577/2500000)⟩],
    .empty⟩

theorem checked686 : row686.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 0 := by decide +kernel

def row687 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1604149/5000000), (13478459/10000000), (1327337/1250000)⟩,
     ⟨(452683/2500000), (6964801/10000000), (1234359/2000000)⟩],
    .empty⟩

theorem checked687 : row687.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 1 := by decide +kernel

def row688 : ProjectionRecord :=
  ⟨.defect,
    [⟨(793281/2500000), (2663051/2000000), (5336139/5000000)⟩,
     ⟨(1794477/10000000), (1721863/2500000), (6247777/10000000)⟩],
    .empty⟩

theorem checked688 : row688.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 2 := by decide +kernel

def row689 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1569109/5000000), (13153067/10000000), (2680493/2500000)⟩,
     ⟨(222009/1250000), (3396763/5000000), (632209/1000000)⟩],
    .empty⟩

theorem checked689 : row689.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 3 := by decide +kernel

def row690 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3122537/10000000), (3259461/2500000), (84446/78125)⟩,
     ⟨(1774553/10000000), (3361491/5000000), (50206/78125)⟩],
    .empty⟩

theorem checked690 : row690.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 4 := by decide +kernel

def row691 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1556037/5000000), (3240261/2500000), (5462543/5000000)⟩,
     ⟨(1776279/10000000), (1664543/2500000), (817081/1250000)⟩],
    .empty⟩

theorem checked691 : row691.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 5 := by decide +kernel

def row692 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3101273/10000000), (80513/62500), (11037653/10000000)⟩,
     ⟨(889071/5000000), (6592841/10000000), (6611169/10000000)⟩],
    .empty⟩

theorem checked692 : row692.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 6 := by decide +kernel

def row693 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3090159/10000000), (6400493/5000000), (11147073/10000000)⟩,
     ⟨(1796123/10000000), (6527033/10000000), (6681859/10000000)⟩],
    .empty⟩

theorem checked693 : row693.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 7 := by decide +kernel

def row694 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1539379/5000000), (6358899/5000000), (450301/400000)⟩,
     ⟨(2836/15625), (646079/1000000), (843871/1250000)⟩],
    .empty⟩

theorem checked694 : row694.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 8 := by decide +kernel

def row695 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3067099/10000000), (12632553/10000000), (2272841/2000000)⟩,
     ⟨(228883/1250000), (1278831/2000000), (6796033/10000000)⟩],
    .empty⟩

theorem checked695 : row695.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 9 := by decide +kernel

def row696 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3055209/10000000), (1568161/1250000), (11467059/10000000)⟩,
     ⟨(1844659/10000000), (6327171/10000000), (1705559/2500000)⟩],
    .empty⟩

theorem checked696 : row696.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 10 := by decide +kernel

def row697 : ProjectionRecord :=
  ⟨.live,
    [⟨(3043117/10000000), (6228021/5000000), (289151/250000)⟩,
     ⟨(92897/500000), (3129941/5000000), (6846211/10000000)⟩,
     ⟨(1833597/10000000), (1223291/2000000), (1653241/2500000)⟩,
     ⟨(1833139/10000000), (6113093/10000000), (3303989/5000000)⟩,
     ⟨(183313/1000000), (6113027/10000000), (6607881/10000000)⟩,
     ⟨(183313/1000000), (3056513/5000000), (6607879/10000000)⟩,
     ⟨(183313/1000000), (3056513/5000000), (6607879/10000000)⟩,
     ⟨(183313/1000000), (3056513/5000000), (6607879/10000000)⟩],
    .live ⟨⟨(94452404137558510359/194434657345000000000), (99982253207441489641/202374374167500000000)⟩, ⟨(38886931469/39996450484), (80949749667/79992900968)⟩, ⟨(183313/1000000), (3056513/5000000), (6607879/10000000)⟩⟩⟩

theorem checked697 : row697.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 11 := by decide +kernel

def row698 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3030851/10000000), (12364857/10000000), (11661101/10000000)⟩,
     ⟨(934753/5000000), (774041/1250000), (6857717/10000000)⟩],
    .empty⟩

theorem checked698 : row698.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 12 := by decide +kernel

def row699 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3018443/10000000), (3067943/2500000), (364963/312500)⟩,
     ⟨(1868053/10000000), (6123779/10000000), (3388651/5000000)⟩],
    .empty⟩

theorem checked699 : row699.check Seed.band01.val.rho (Seed.band01.val.signs[17]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed049 : SignedCertificate Seed.band01.val.rho
    (Seed.band01.val.signs[17]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row686, checked686⟩
  | ⟨1, _⟩ => ⟨row687, checked687⟩
  | ⟨2, _⟩ => ⟨row688, checked688⟩
  | ⟨3, _⟩ => ⟨row689, checked689⟩
  | ⟨4, _⟩ => ⟨row690, checked690⟩
  | ⟨5, _⟩ => ⟨row691, checked691⟩
  | ⟨6, _⟩ => ⟨row692, checked692⟩
  | ⟨7, _⟩ => ⟨row693, checked693⟩
  | ⟨8, _⟩ => ⟨row694, checked694⟩
  | ⟨9, _⟩ => ⟨row695, checked695⟩
  | ⟨10, _⟩ => ⟨row696, checked696⟩
  | ⟨11, _⟩ => ⟨row697, checked697⟩
  | ⟨12, _⟩ => ⟨row698, checked698⟩
  | ⟨13, _⟩ => ⟨row699, checked699⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
