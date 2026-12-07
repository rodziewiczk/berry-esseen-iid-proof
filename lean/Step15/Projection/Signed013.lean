module

public import Step15.Step

@[expose] public section

namespace Sharp.Step15.Projection

set_option maxHeartbeats 0

set_option maxRecDepth 8192

def row182 : ProjectionRecord :=
  ⟨.defect,
    [⟨(117791/400000), (12331929/10000000), (138189/125000)⟩,
     ⟨(882027/5000000), (6358653/10000000), (201621/312500)⟩],
    .empty⟩

theorem checked182 : row182.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 0 := by decide +kernel

def row183 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2939429/10000000), (769033/625000), (11079073/10000000)⟩,
     ⟨(441469/2500000), (6350567/10000000), (203237/312500)⟩],
    .empty⟩

theorem checked183 : row183.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 1 := by decide +kernel

def row184 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2920503/10000000), (6105047/5000000), (11101727/10000000)⟩,
     ⟨(353471/2000000), (6304821/10000000), (3274519/5000000)⟩],
    .empty⟩

theorem checked184 : row184.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 2 := by decide +kernel

def row185 : ProjectionRecord :=
  ⟨.defect,
    [⟨(580321/2000000), (3028899/2500000), (11123079/10000000)⟩,
     ⟨(110563/625000), (250357/400000), (3296943/5000000)⟩],
    .empty⟩

theorem checked185 : row185.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 3 := by decide +kernel

def row186 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2882739/10000000), (150263/125000), (2785783/2500000)⟩,
     ⟨(1770823/10000000), (1242577/2000000), (6638119/10000000)⟩],
    .empty⟩

theorem checked186 : row186.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 4 := by decide +kernel

def row187 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2863909/10000000), (11926431/10000000), (2790471/2500000)⟩,
     ⟨(885109/5000000), (385419/625000), (6661337/10000000)⟩],
    .empty⟩

theorem checked187 : row187.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 5 := by decide +kernel

def row188 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2845119/10000000), (473271/400000), (5589669/5000000)⟩,
     ⟨(442263/2500000), (6111491/10000000), (1335901/2000000)⟩],
    .empty⟩

theorem checked188 : row188.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 6 := by decide +kernel

def row189 : ProjectionRecord :=
  ⟨.defect,
    [⟨(706593/2500000), (11737079/10000000), (11195493/10000000)⟩,
     ⟨(176789/1000000), (151341/250000), (6697267/10000000)⟩],
    .empty⟩

theorem checked189 : row189.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 7 := by decide +kernel

def row190 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1403837/5000000), (2910587/2500000), (11210353/10000000)⟩,
     ⟨(220841/1250000), (1199161/2000000), (3357311/5000000)⟩],
    .empty⟩

theorem checked190 : row190.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 8 := by decide +kernel

def row191 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2789027/10000000), (2886897/2500000), (5611959/5000000)⟩,
     ⟨(1763283/10000000), (742249/1250000), (6714567/10000000)⟩],
    .empty⟩

theorem checked191 : row191.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 9 := by decide +kernel

def row192 : ProjectionRecord :=
  ⟨.defect,
    [⟨(2770437/10000000), (5726403/5000000), (11236191/10000000)⟩,
     ⟨(351789/2000000), (367513/625000), (1676991/2500000)⟩],
    .empty⟩

theorem checked192 : row192.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 10 := by decide +kernel

def row193 : ProjectionRecord :=
  ⟨.defect,
    [⟨(1375953/5000000), (11358007/10000000), (5623587/5000000)⟩,
     ⟨(1754497/10000000), (2911229/5000000), (837591/1250000)⟩],
    .empty⟩

theorem checked193 : row193.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 11 := by decide +kernel

def row194 : ProjectionRecord :=
  ⟨.live,
    [⟨(21462/78125), (5631599/5000000), (1125687/1000000)⟩,
     ⟨(13654/78125), (5765849/10000000), (1669121/2500000)⟩,
     ⟨(1729247/10000000), (565779/1000000), (3250781/5000000)⟩,
     ⟨(864443/5000000), (5655549/10000000), (6497791/10000000)⟩,
     ⟨(1728879/10000000), (353469/625000), (1624429/2500000)⟩,
     ⟨(1728879/10000000), (5655503/10000000), (3248857/5000000)⟩,
     ⟨(1728879/10000000), (5655503/10000000), (3248857/5000000)⟩,
     ⟨(1728879/10000000), (5655503/10000000), (3248857/5000000)⟩],
    .live ⟨⟨(2883813038918017439/5660591454375000000), (8330335246370947683/16195204467812500000)⟩, ⟨(27170838981/26661869296), (51824654297/53323738592)⟩, ⟨(1728879/10000000), (5655503/10000000), (3248857/5000000)⟩⟩⟩

theorem checked194 : row194.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 12 := by decide +kernel

def row195 : ProjectionRecord :=
  ⟨.geometry,
    [⟨(342107/1250000), (5584193/5000000), (2241353/2000000)⟩,
     ⟨(866883/5000000), (285377/500000), (6606903/10000000)⟩],
    .empty⟩

theorem checked195 : row195.check Seed.band00.val.rho (Seed.band00.val.signs[13]'(by decide +kernel)) 13 := by decide +kernel

noncomputable def signed013 : SignedCertificate Seed.band00.val.rho
    (Seed.band00.val.signs[13]'(by decide +kernel)) := fun j => match j with
  | ⟨0, _⟩ => ⟨row182, checked182⟩
  | ⟨1, _⟩ => ⟨row183, checked183⟩
  | ⟨2, _⟩ => ⟨row184, checked184⟩
  | ⟨3, _⟩ => ⟨row185, checked185⟩
  | ⟨4, _⟩ => ⟨row186, checked186⟩
  | ⟨5, _⟩ => ⟨row187, checked187⟩
  | ⟨6, _⟩ => ⟨row188, checked188⟩
  | ⟨7, _⟩ => ⟨row189, checked189⟩
  | ⟨8, _⟩ => ⟨row190, checked190⟩
  | ⟨9, _⟩ => ⟨row191, checked191⟩
  | ⟨10, _⟩ => ⟨row192, checked192⟩
  | ⟨11, _⟩ => ⟨row193, checked193⟩
  | ⟨12, _⟩ => ⟨row194, checked194⟩
  | ⟨13, _⟩ => ⟨row195, checked195⟩
  | ⟨k+14, impossible⟩ => by omega

end Sharp.Step15.Projection
