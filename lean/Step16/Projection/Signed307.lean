module

public import Step16.Step

@[expose] public section

namespace Sharp.Step16.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row4298 : ProjectionRecord :=
  ⟨.defect,
    [⟨(4732239/5000000), (10183649/5000000), (649353/400000)⟩],
    .empty⟩

theorem checked4298 : row4298.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row4299 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1914447/2000000), (2033163/1000000), (3341223/2000000)⟩],
    .empty⟩

theorem checked4299 : row4299.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row4300 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2379179/2500000), (1992743/1000000), (4282289/2500000)⟩],
    .empty⟩

theorem checked4300 : row4300.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row4301 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2370147/2500000), (2442679/1250000), (17522737/10000000)⟩],
    .empty⟩

theorem checked4301 : row4301.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row4302 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9486833/10000000), (19368589/10000000), (1807809/1000000)⟩],
    .empty⟩

theorem checked4302 : row4302.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row4303 : ProjectionRecord :=
  ⟨.defect,
    [⟨(952123/1000000), (4815569/2500000), (4671171/2500000)⟩],
    .empty⟩

theorem checked4303 : row4303.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row4304 : ProjectionRecord :=
  ⟨.defect,
    [⟨(190269/200000), (3821243/2000000), (4807509/2500000)⟩],
    .empty⟩

theorem checked4304 : row4304.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row4305 : ProjectionRecord :=
  ⟨.defect,
    [⟨(9755037/10000000), (756847/400000), (9866577/5000000)⟩,
     ⟨(1609497/2500000), (2674523/2500000), (6120713/5000000)⟩],
    .empty⟩

theorem checked4305 : row4305.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row4306 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1993313/2000000), (18684081/10000000), (20169589/10000000)⟩,
     ⟨(6599169/10000000), (419323/400000), (12541753/10000000)⟩],
    .empty⟩

theorem checked4306 : row4306.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row4307 : ProjectionRecord :=
  ⟨.defect,
    [⟨(5101951/5000000), (369031/200000), (20592349/10000000)⟩,
     ⟨(67593/100000), (5131403/5000000), (12820743/10000000)⟩],
    .empty⟩

theorem checked4307 : row4307.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row4308 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2605331/2500000), (18192157/10000000), (10484383/5000000)⟩,
     ⟨(851309/1250000), (2006271/2000000), (100109/78125)⟩],
    .empty⟩

theorem checked4308 : row4308.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row4309 : ProjectionRecord :=
  ⟨.defect,
    [⟨(10584703/10000000), (17882671/10000000), (21275631/10000000)⟩,
     ⟨(3422509/5000000), (9787111/10000000), (12766173/10000000)⟩],
    .empty⟩

theorem checked4309 : row4309.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row4310 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(2682109/2500000), (17550939/10000000), (21537723/10000000)⟩,
     ⟨(3432891/5000000), (9534887/10000000), (1585691/1250000)⟩],
    .empty⟩

theorem checked4310 : row4310.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row4311 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(1354069/1250000), (17198111/10000000), (1085811/500000)⟩,
     ⟨(84133/125000), (9268541/10000000), (12206377/10000000)⟩],
    .empty⟩

theorem checked4311 : row4311.check Seed.band09.val.rho (Seed.band09.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed307 : SignedCertificate Seed.band09.val.rho
    (Seed.band09.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row4298, checked4298⟩
  | ⟨1, _⟩ => ⟨row4299, checked4299⟩
  | ⟨2, _⟩ => ⟨row4300, checked4300⟩
  | ⟨3, _⟩ => ⟨row4301, checked4301⟩
  | ⟨4, _⟩ => ⟨row4302, checked4302⟩
  | ⟨5, _⟩ => ⟨row4303, checked4303⟩
  | ⟨6, _⟩ => ⟨row4304, checked4304⟩
  | ⟨7, _⟩ => ⟨row4305, checked4305⟩
  | ⟨8, _⟩ => ⟨row4306, checked4306⟩
  | ⟨9, _⟩ => ⟨row4307, checked4307⟩
  | ⟨10, _⟩ => ⟨row4308, checked4308⟩
  | ⟨11, _⟩ => ⟨row4309, checked4309⟩
  | ⟨12, _⟩ => ⟨row4310, checked4310⟩
  | ⟨13, _⟩ => ⟨row4311, checked4311⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step16.Projection
