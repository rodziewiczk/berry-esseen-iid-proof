module

public import Step15.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip227

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input28 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (227/840), (19/70), (-3/8), (-3369017893/10000000000), (17223026827/10000000000), (-7812500000000000000000/30140296941709552201849), 2⟩],
   [⟨4, (227/840), (19/70), (-1/4), (-531926249/2500000000), (17223026827/10000000000), (-5625000000000000000000/30140296941709552201849), 2⟩],
   (-1512041587113834876944146196501111815947/2502141231464307532880500000000000000000)⟩

theorem checked28 : input28.check 15 strip227Cell28 strip227Box3.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (227/840), (19/70), (-1/4), (-531926249/2500000000), (17223026827/10000000000), (-5625000000000000000000/30140296941709552201849), 2⟩],
   [⟨4, (227/840), (19/70), 0, (399064689/10000000000), (17223026827/10000000000), (-1250000000000000000000/30140296941709552201849), 2⟩],
   (-536912339315625000000/5004282462928615065761)⟩

theorem checked29 : input29.check 15 strip227Cell29 strip227Box3.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (227/840), (19/70), 0, (399064689/10000000000), (17223026827/10000000000), (-1250000000000000000000/30140296941709552201849), 2⟩],
   [⟨4, (227/840), (19/70), (1/8), (167109497/1000000000), (17223026827/10000000000), (7812500000000000000/251169141237458793741), 2⟩],
   (20107080000000/123589110672101)⟩

theorem checked30 : input30.check 15 strip227Cell30 strip227Box3.domain := by decide +kernel

def input31 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨4, (227/840), (19/70), (1/8), (167109497/1000000000), (17223026827/10000000000), (7812500000000000000/251169141237458793741), 2⟩],
   [⟨4, (227/840), (19/70), (3/16), (2306452447/10000000000), (17223026827/10000000000), (50781250000000000000/753507423712376381223), 2⟩],
   (37700775000000/123589110672101)⟩

theorem checked31 : input31.check 15 strip227Cell31 strip227Box3.domain := by decide +kernel

def input32 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (227/840), (19/70), (-13/16), (-716889197/1000000000), (17223026827/10000000000), (50781250000000000000/753507423712376381223), 2⟩],
   [⟨5, (227/840), (19/70), (-3/4), (-3195456297/5000000000), (17223026827/10000000000), (78125000000000000000/753507423712376381223), 2⟩],
   (122440258598253017121/308972776680252500000)⟩

theorem checked32 : input32.check 15 strip227Cell32 strip227Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip227Box3.domain 15)
  | 28 => some ⟨strip227Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip227Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip227Cell30, input30.certify checked30⟩
  | 31 => some ⟨strip227Cell31, input31.certify checked31⟩
  | 32 => some ⟨strip227Cell32, input32.certify checked32⟩
  | _ => none

theorem covers3 : strip227Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip227
