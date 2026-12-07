module

public import Step15.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip256

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input22 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (32/105), (171/560), (-13/16), (-389772123/500000000), (4459338777/2500000000), (-6875000000000000000000/31215371432819063731129), 2⟩],
   [⟨5, (32/105), (171/560), (-3/4), (-7138057411/10000000000), (4459338777/2500000000), (-5781250000000000000000/31215371432819063731129), 2⟩],
   (-459394168939173455583355921564668153/778963586322470621593600000000000000)⟩

theorem checked22 : input22.check 15 strip256Cell22 strip256Box4.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (171/560), (257/840), (-13/16), (-1950057317/2500000000), (17847080499/10000000000), (-9375000000000000000000/41643187821325875452227), 2⟩],
   [⟨5, (171/560), (257/840), (-3/4), (-1786160661/2500000000), (17847080499/10000000000), (-23750000000000000000000/124929563463977626356681), 2⟩],
   (-1111543454035782406204465941465329/1836620486173906565000000000000000)⟩

theorem checked23 : input23.check 15 strip256Cell23 strip256Box4.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (32/105), (257/840), (-3/4), (-3619429901/5000000000), (17847080499/10000000000), (-23750000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   (-3812695033203125/29024120252349112)⟩

theorem checked24 : input24.check 15 strip256Cell24 strip256Box4.domain := by decide +kernel

def input25 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), 0, (747374103/10000000000), (17847080499/10000000000), (89843750000000000000/390404885909752395171), 3⟩],
   (4347294302601639081/11469610824908800000)⟩

theorem checked25 : input25.check 15 strip256Cell25 strip256Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip256Box4.domain 15)
  | 22 => some ⟨strip256Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip256Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip256Cell24, input24.certify checked24⟩
  | 25 => some ⟨strip256Cell25, input25.certify checked25⟩
  | _ => none

theorem covers4 : strip256Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip256
