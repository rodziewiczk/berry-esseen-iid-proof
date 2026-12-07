module

public import Step15.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip238

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input58 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (17/60), (239/840), (-5/8), (-5386181319/10000000000), (4368602587/2500000000), (78125000000000000000/1274175754587070570011), 2⟩],
   [⟨5, (17/60), (239/840), (-1/2), (-3937197433/10000000000), (4368602587/2500000000), (507812500000000000000/3822527263761211710033), 2⟩],
   (22725000000/41696319679)⟩

theorem checked58 : input58.check 15 strip238Cell58 strip238Box9.domain := by decide +kernel

def input59 : CountLeafInput :=
  ⟨(43/64),
   [(7/4)],
   [⟨5, (17/60), (239/840), (-1/2), (-3937197433/10000000000), (4368602587/2500000000), (507812500000000000000/3822527263761211710033), 2⟩],
   [⟨5, (17/60), (239/840), 0, (822514881/5000000000), (4368602587/2500000000), (1601562500000000000000/3822527263761211710033), 3⟩],
   (47572587433862253/29783085485000000)⟩

theorem checked59 : input59.check 15 strip238Cell59 strip238Box9.domain := by decide +kernel

def input60 : CountLeafInput :=
  ⟨(43/64),
   [],
   [⟨5, (2133654442203481/7500000000000000), (239/840), 0, (902907127/5000000000), (4368602587/2500000000), (1601562500000000000000/3822527263761211710033), 3⟩],
   [⟨5, (2133654442203481/7500000000000000), (239/840), (1/2), (3373143097/5000000000), (4368602587/2500000000), (898437500000000000000/1274175754587070570011), 4⟩],
   (3288455106365728238625000000000000000000/2066344871609724325679522304352712402689)⟩

theorem checked60 : input60.check 15 strip238Cell60 strip238Box9.domain := by decide +kernel

def lookup9 : ℕ → Option (CertifiedRectangle strip238Box9.domain 15)
  | 58 => some ⟨strip238Cell58, input58.certify checked58⟩
  | 59 => some ⟨strip238Cell59, input59.certify checked59⟩
  | 60 => some ⟨strip238Cell60, input60.certify checked60⟩
  | _ => none

theorem covers9 : strip238Box9.checkLeaves lookup9 := by decide +kernel

end Sharp.Step15.Leaves.Strip238
