module

public import Step15.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip244

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (61/210), (7/24), (-1/2), (-2296230703/5000000000), (17603858479/10000000000), (-625000000000000000000/1257418462635100104557), 3⟩],
   [⟨4, (61/210), (7/24), 0, (175122041/10000000000), (17603858479/10000000000), (-1875000000000000000000/8801929238445700731899), 2⟩],
   (-294778790160010167009615187228057945089427116987/458388288505026100000000000000000000000000000000)⟩

theorem checked2 : input2.check 15 strip244Cell2 strip244Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (290774630974399/1000000000000000), (7/24), 0, (110751629/5000000000), (17603858479/10000000000), (-1875000000000000000000/8801929238445700731899), 2⟩],
   [⟨4, (290774630974399/1000000000000000), (7/24), (1/8), (368153241/2500000000), (17603858479/10000000000), (-1250000000000000000000/8801929238445700731899), 2⟩],
   (-872239910112716410640626464392946973238496385923/1260413438504169181917703839641428400099502052000)⟩

theorem checked3 : input3.check 15 strip244Cell3 strip244Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip244Box1.domain 15)
  | 2 => some ⟨strip244Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip244Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip244Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip244
