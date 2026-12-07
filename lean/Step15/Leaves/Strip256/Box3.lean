module

public import Step15.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip256

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (32/105), (257/840), (-13/16), (-1973806889/2500000000), (17847080499/10000000000), (-9375000000000000000000/41643187821325875452227), 2⟩],
   [⟨5, (32/105), (257/840), (-3/4), (-3619429901/5000000000), (17847080499/10000000000), (-23750000000000000000000/124929563463977626356681), 2⟩],
   (-3827681147563525212402860856368895699/6570132138290822809600000000000000000)⟩

theorem checked19 : input19.check 15 strip256Cell19 strip256Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (32/105), (257/840), (-3/4), (-3619429901/5000000000), (17847080499/10000000000), (-23750000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   (-133444326162109375/1026583146607941064)⟩

theorem checked20 : input20.check 15 strip256Cell20 strip256Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), 0, (747374103/10000000000), (17847080499/10000000000), (89843750000000000000/390404885909752395171), 3⟩],
   (21812798461559465367/57348054124544000000)⟩

theorem checked21 : input21.check 15 strip256Cell21 strip256Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip256Box3.domain 15)
  | 19 => some ⟨strip256Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip256Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip256Cell21, input21.certify checked21⟩
  | _ => none

theorem covers3 : strip256Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip256
