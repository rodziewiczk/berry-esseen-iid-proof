module

public import Step15.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip238

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input55 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (17/60), (239/840), (-5/8), (-5386181319/10000000000), (4368602587/2500000000), (78125000000000000000/1274175754587070570011), 2⟩],
   [⟨5, (17/60), (239/840), (-1/2), (-3937197433/10000000000), (4368602587/2500000000), (507812500000000000000/3822527263761211710033), 2⟩],
   (22725000000/41696319679)⟩

theorem checked55 : input55.check 15 strip238Cell55 strip238Box8.domain := by decide +kernel

def input56 : CountLeafInput :=
  ⟨(43/64),
   [(7/4)],
   [⟨5, (17/60), (239/840), (-1/2), (-3937197433/10000000000), (4368602587/2500000000), (507812500000000000000/3822527263761211710033), 2⟩],
   [⟨5, (17/60), (239/840), 0, (822514881/5000000000), (4368602587/2500000000), (1601562500000000000000/3822527263761211710033), 3⟩],
   (699413528704113/437986551250000)⟩

theorem checked56 : input56.check 15 strip238Cell56 strip238Box8.domain := by decide +kernel

def input57 : CountLeafInput :=
  ⟨(43/64),
   [],
   [⟨5, (533437612853917/1875000000000000), (239/840), 0, (903801587/5000000000), (4368602587/2500000000), (1601562500000000000000/3822527263761211710033), 3⟩],
   [⟨5, (533437612853917/1875000000000000), (239/840), (1/2), (1349615023/2000000000), (4368602587/2500000000), (898437500000000000000/1274175754587070570011), 4⟩],
   (285381362124451662890625000000000000000/179377507582711561805316400532585572519)⟩

theorem checked57 : input57.check 15 strip238Cell57 strip238Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip238Box8.domain 15)
  | 55 => some ⟨strip238Cell55, input55.certify checked55⟩
  | 56 => some ⟨strip238Cell56, input56.certify checked56⟩
  | 57 => some ⟨strip238Cell57, input57.certify checked57⟩
  | _ => none

theorem covers8 : strip238Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip238
