module

public import Step15.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip244

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨4, (61/210), (7/24), (-1/2), (-2296230703/5000000000), (17603858479/10000000000), (-625000000000000000000/1257418462635100104557), 3⟩],
   [⟨4, (61/210), (7/24), (-3/8), (-862008497/2500000000), (17603858479/10000000000), (-3750000000000000000000/8801929238445700731899), 3⟩],
   (-957639813364966203621221512325859/762439745043279905000000000000000)⟩

theorem checked4 : input4.check 15 strip244Cell4 strip244Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (61/210), (7/24), (-3/8), (-862008497/2500000000), (17603858479/10000000000), (-3750000000000000000000/8801929238445700731899), 3⟩],
   [⟨4, (61/210), (7/24), (-1/4), (-113423561/500000000), (17603858479/10000000000), (-3125000000000000000000/8801929238445700731899), 3⟩],
   (-161469678076171875/152487949008655981)⟩

theorem checked5 : input5.check 15 strip244Cell5 strip244Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (61/210), (7/24), (-1/4), (-113423561/500000000), (17603858479/10000000000), (-3125000000000000000000/8801929238445700731899), 3⟩],
   [⟨4, (61/210), (7/24), 0, (175122041/10000000000), (17603858479/10000000000), (-1875000000000000000000/8801929238445700731899), 2⟩],
   (-57995664669028419940683/89227234162779271168000)⟩

theorem checked6 : input6.check 15 strip244Cell6 strip244Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (290774630974399/1000000000000000), (7/24), 0, (110751629/5000000000), (17603858479/10000000000), (-1875000000000000000000/8801929238445700731899), 2⟩],
   [⟨4, (290774630974399/1000000000000000), (7/24), (1/8), (368153241/2500000000), (17603858479/10000000000), (-1250000000000000000000/8801929238445700731899), 2⟩],
   (-872239910112716410640626464392946973238496385923/1286413842866153846568552865239010285645518208000)⟩

theorem checked7 : input7.check 15 strip244Cell7 strip244Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip244Box2.domain 15)
  | 4 => some ⟨strip244Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip244Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip244Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip244Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip244Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip244
