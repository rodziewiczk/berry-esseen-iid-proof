module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row2506 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3505037/5000000), (17897441/10000000), (13572183/10000000)⟩],
    .empty⟩

theorem checked2506 : row2506.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 0 := by decide +kernel

def row2507 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7028251/10000000), (17805077/10000000), (552787/400000)⟩],
    .empty⟩

theorem checked2507 : row2507.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 1 := by decide +kernel

def row2508 : ProjectionRecord :=
  ⟨.defect,
    [⟨(3502551/5000000), (17537213/10000000), (2818421/2000000)⟩,
     ⟨(1089179/2500000), (5049213/5000000), (4241979/5000000)⟩],
    .empty⟩

theorem checked2508 : row2508.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 2 := by decide +kernel

def row2509 : ProjectionRecord :=
  ⟨.defect,
    [⟨(7012361/10000000), (17428183/10000000), (7238173/5000000)⟩,
     ⟨(34044/78125), (9953349/10000000), (8821517/10000000)⟩],
    .empty⟩

theorem checked2509 : row2509.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 3 := by decide +kernel

def row2510 : ProjectionRecord :=
  ⟨.defect,
    [⟨(877217/1250000), (3466011/2000000), (1857863/1250000)⟩,
     ⟨(1089089/2500000), (9802991/10000000), (9147609/10000000)⟩],
    .empty⟩

theorem checked2510 : row2510.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 4 := by decide +kernel

def row2511 : ProjectionRecord :=
  ⟨.defect,
    [⟨(873569/1250000), (4298147/2500000), (15204707/10000000)⟩,
     ⟨(2176779/5000000), (9643737/10000000), (14771/15625)⟩],
    .empty⟩

theorem checked2511 : row2511.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 5 := by decide +kernel

def row2512 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1751317/2500000), (4271709/2500000), (7787799/5000000)⟩,
     ⟨(2198107/5000000), (4743073/5000000), (4878679/5000000)⟩],
    .empty⟩

theorem checked2512 : row2512.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 6 := by decide +kernel

def row2513 : ProjectionRecord :=
  ⟨.defect,
    [⟨(348399/500000), (16924507/10000000), (1985279/1250000)⟩,
     ⟨(2238909/5000000), (4658633/5000000), (9949003/10000000)⟩],
    .empty⟩

theorem checked2513 : row2513.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 7 := by decide +kernel

def row2514 : ProjectionRecord :=
  ⟨.defect,
    [⟨(434861/625000), (16777271/10000000), (16198071/10000000)⟩,
     ⟨(4555133/10000000), (4573817/5000000), (2528219/2500000)⟩],
    .empty⟩

theorem checked2514 : row2514.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 8 := by decide +kernel

def row2515 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1382761/2000000), (16591191/10000000), (16467177/10000000)⟩,
     ⟨(924343/2000000), (4485513/5000000), (5114279/5000000)⟩],
    .empty⟩

theorem checked2515 : row2515.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 9 := by decide +kernel

def row2516 : ProjectionRecord :=
  ⟨.live,
    [⟨(6946609/10000000), (1639367/1000000), (8358427/5000000)⟩,
     ⟨(4658333/10000000), (8806491/10000000), (10238417/10000000)⟩,
     ⟨(2262589/5000000), (4239211/5000000), (9622681/10000000)⟩,
     ⟨(2259301/5000000), (1691551/2000000), (9588277/10000000)⟩,
     ⟨(2259139/5000000), (528543/625000), (9586543/10000000)⟩,
     ⟨(2259131/5000000), (1691327/2000000), (9586457/10000000)⟩,
     ⟨(2259131/5000000), (8456633/10000000), (9586453/10000000)⟩,
     ⟨(2259131/5000000), (8456633/10000000), (9586453/10000000)⟩],
    .live ⟨⟨(82442181997354381631/181987984650000000000), (99545802652645618369/213084947027500000000)⟩, ⟨(18198798465/19954528574), (85233978811/79818114296)⟩, ⟨(2259131/5000000), (8456633/10000000), (9586453/10000000)⟩⟩⟩

theorem checked2516 : row2516.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 10 := by decide +kernel

def row2517 : ProjectionRecord :=
  ⟨.live,
    [⟨(3520561/5000000), (8092529/5000000), (847333/500000)⟩,
     ⟨(4695459/10000000), (2161837/2500000), (5126887/5000000)⟩,
     ⟨(4550691/10000000), (2078071/2500000), (9596791/10000000)⟩,
     ⟨(2271607/5000000), (1658059/2000000), (9558477/10000000)⟩,
     ⟨(454283/1000000), (8289111/10000000), (9556463/10000000)⟩,
     ⟨(454281/1000000), (165781/200000), (9556359/10000000)⟩,
     ⟨(4542809/10000000), (8289047/10000000), (4778177/5000000)⟩,
     ⟨(4542809/10000000), (4144523/5000000), (4778177/5000000)⟩],
    .live ⟨⟨(81296408897354381631/180842211550000000000), (99545802652645618369/211937132207500000000)⟩, ⟨(18084221155/19954528574), (84774852883/79818114296)⟩, ⟨(4542809/10000000), (4144523/5000000), (4778177/5000000)⟩⟩⟩

theorem checked2517 : row2517.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 11 := by decide +kernel

def row2518 : ProjectionRecord :=
  ⟨.live,
    [⟨(3564923/5000000), (498929/312500), (8578107/5000000)⟩,
     ⟨(471201/1000000), (2121247/2500000), (5097951/5000000)⟩,
     ⟨(4571111/10000000), (8141471/10000000), (9552133/10000000)⟩,
     ⟨(4563531/10000000), (8120339/10000000), (9513761/10000000)⟩,
     ⟨(2281563/5000000), (1623833/2000000), (1188959/1250000)⟩,
     ⟨(142597/312500), (4059551/5000000), (237789/250000)⟩,
     ⟨(4563103/10000000), (8119099/10000000), (4755777/5000000)⟩,
     ⟨(4563103/10000000), (4059549/5000000), (9511553/10000000)⟩],
    .live ⟨⟨(80158305537354381631/179704108190000000000), (99545802652645618369/210796977287500000000)⟩, ⟨(17970410819/19954528574), (84318790915/79818114296)⟩, ⟨(4563103/10000000), (4059549/5000000), (9511553/10000000)⟩⟩⟩

theorem checked2518 : row2518.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 12 := by decide +kernel

def row2519 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(3592909/5000000), (196701/125000), (690803/400000)⟩,
     ⟨(4665533/10000000), (8308067/10000000), (1241097/1250000)⟩],
    .empty⟩

theorem checked2519 : row2519.check Seed.band05.val.rho (Seed.band05.val.signs[19]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed179 : SignedCertificate Seed.band05.val.rho
    (Seed.band05.val.signs[19]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row2506, checked2506⟩
  | ⟨1, _⟩ => ⟨row2507, checked2507⟩
  | ⟨2, _⟩ => ⟨row2508, checked2508⟩
  | ⟨3, _⟩ => ⟨row2509, checked2509⟩
  | ⟨4, _⟩ => ⟨row2510, checked2510⟩
  | ⟨5, _⟩ => ⟨row2511, checked2511⟩
  | ⟨6, _⟩ => ⟨row2512, checked2512⟩
  | ⟨7, _⟩ => ⟨row2513, checked2513⟩
  | ⟨8, _⟩ => ⟨row2514, checked2514⟩
  | ⟨9, _⟩ => ⟨row2515, checked2515⟩
  | ⟨10, _⟩ => ⟨row2516, checked2516⟩
  | ⟨11, _⟩ => ⟨row2517, checked2517⟩
  | ⟨12, _⟩ => ⟨row2518, checked2518⟩
  | ⟨13, _⟩ => ⟨row2519, checked2519⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
