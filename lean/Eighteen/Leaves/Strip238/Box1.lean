module

public import Eighteen.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip238

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (17/60), (239/840), (-1/2), (-118149727/250000000), (9571128727/5000000000), (-290000000000000000000/893305347659102204337), 2⟩],
   [⟨5, (17/60), (239/840), 0, (724851/31250000), (9571128727/5000000000), (-170000000000000000000/2679916042977306613011), 2⟩],
   (-9296700862352410150500078038416509/46636651206726394000000000000000000)⟩

theorem checked7 : input7.check 18 strip238Cell7 strip238Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (17/60), (239/840), 0, (724851/31250000), (9571128727/5000000000), (-170000000000000000000/2679916042977306613011), 2⟩],
   [⟨5, (17/60), (239/840), (1/4), (2761577199/10000000000), (9571128727/5000000000), (112500000000000000000/1674947527232442482173), 2⟩],
   (795576922113951/2452724687000000)⟩

theorem checked8 : input8.check 18 strip238Cell8 strip238Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨5, (510121223678837/1800000000000000), (239/840), (1/4), (2773886459/10000000000), (9571128727/5000000000), (112500000000000000000/1674947527232442482173), 2⟩],
   [⟨5, (510121223678837/1800000000000000), (239/840), (1/2), (2640766721/5000000000), (9571128727/5000000000), (331250000000000000000/1674947527232442482173), 2⟩],
   (3142528842350106450000000000000000000/9690350883537983222141852638825653241)⟩

theorem checked9 : input9.check 18 strip238Cell9 strip238Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip238Box1.domain 18)
  | 7 => some ⟨strip238Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip238Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip238Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip238Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip238
