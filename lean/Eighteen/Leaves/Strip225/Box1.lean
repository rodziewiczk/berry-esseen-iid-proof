module

public import Eighteen.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip225

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (15/56), (113/420), (-5/8), (-5852742791/10000000000), (376292331/200000000), (-32750000000000000000000/131702315840788125532617), 2⟩],
   [⟨5, (15/56), (113/420), (-1/2), (-4590834959/10000000000), (376292331/200000000), (-8000000000000000000000/43900771946929375177539), 2⟩],
   (-463282206361249147655705248030299/712108210544442584228515625000000)⟩

theorem checked3 : input3.check 18 strip225Cell3 strip225Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (15/56), (113/420), (-1/2), (-4590834959/10000000000), (376292331/200000000), (-8000000000000000000000/43900771946929375177539), 2⟩],
   [⟨5, (15/56), (113/420), (-3/8), (-165678109/500000000), (376292331/200000000), (-15250000000000000000000/131702315840788125532617), 2⟩],
   (-46443118722000000/116671809215601473)⟩

theorem checked4 : input4.check 18 strip225Cell4 strip225Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨5, (15/56), (451/1680), (-3/8), (-3194675223/10000000000), (4700360759/2500000000), (-7250000000000000000000/65805050621797252101063), 2⟩],
   [⟨5, (15/56), (451/1680), (-5/16), (-1275596041/5000000000), (4700360759/2500000000), (-187500000000000000000/2437224097103601929669), 2⟩],
   (-1920373488600000000/6986600389817128243)⟩

theorem checked5 : input5.check 18 strip225Cell5 strip225Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨5, (451/1680), (113/420), (-3/8), (-320611519/1000000000), (376292331/200000000), (-15250000000000000000000/131702315840788125532617), 2⟩],
   [⟨5, (451/1680), (113/420), (-5/16), (-1281884409/5000000000), (376292331/200000000), (-3625000000000000000000/43900771946929375177539), 2⟩],
   (-467008717615650000000/1577286188785716313487)⟩

theorem checked6 : input6.check 18 strip225Cell6 strip225Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (15/56), (113/420), (-5/16), (-2670878243/10000000000), (376292331/200000000), (-3625000000000000000000/43900771946929375177539), 2⟩],
   [⟨5, (15/56), (113/420), (-1/4), (-405285839/2000000000), (376292331/200000000), (-6500000000000000000000/131702315840788125532617), 2⟩],
   (-17115653005500000/116671809215601473)⟩

theorem checked7 : input7.check 18 strip225Cell7 strip225Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (15/56), (113/420), (-1/4), (-405285839/2000000000), (376292331/200000000), (-6500000000000000000000/131702315840788125532617), 2⟩],
   [⟨5, (15/56), (113/420), 0, (277129883/5000000000), (376292331/200000000), (250000000000000000/2993234451602673929), 2⟩],
   (375834807202256941/1134784525606250000)⟩

theorem checked8 : input8.check 18 strip225Cell8 strip225Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip225Box1.domain 18)
  | 3 => some ⟨strip225Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip225Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip225Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip225Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip225Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip225Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip225Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip225
