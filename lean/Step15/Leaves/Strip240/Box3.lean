module

public import Step15.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip240

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (2/7), (241/840), (-1/2), (-2305374011/5000000000), (17518151423/10000000000), (-56250000000000000000000/122627059938179748574903), 3⟩],
   [⟨4, (2/7), (241/840), 0, (2559881/125000000), (17518151423/10000000000), (-21250000000000000000000/122627059938179748574903), 2⟩],
   (-7866405936251720039859628300666317/14259727833973800781250000000000000)⟩

theorem checked8 : input8.check 15 strip240Cell8 strip240Box3.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (2/7), (241/840), 0, (2559881/125000000), (17518151423/10000000000), (-21250000000000000000000/122627059938179748574903), 2⟩],
   [⟨4, (2/7), (241/840), (1/8), (1459887177/10000000000), (17518151423/10000000000), (-12500000000000000000000/122627059938179748574903), 2⟩],
   (-2282727603515625/7300980650994586)⟩

theorem checked9 : input9.check 15 strip240Cell9 strip240Box3.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (2/7), (241/840), (1/8), (1459887177/10000000000), (17518151423/10000000000), (-12500000000000000000000/122627059938179748574903), 2⟩],
   [⟨4, (2/7), (241/840), (3/16), (2091267647/10000000000), (17518151423/10000000000), (-8125000000000000000000/122627059938179748574903), 2⟩],
   (-704471044921875/3650490325497293)⟩

theorem checked10 : input10.check 15 strip240Cell10 strip240Box3.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (2/7), (241/840), (-13/16), (-1905889873/2500000000), (17518151423/10000000000), (-8125000000000000000000/122627059938179748574903), 2⟩],
   [⟨5, (2/7), (241/840), (-3/4), (-6904383811/10000000000), (17518151423/10000000000), (-3750000000000000000000/122627059938179748574903), 2⟩],
   (-1027783353515625/14601961301989172)⟩

theorem checked11 : input11.check 15 strip240Cell11 strip240Box3.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨5, (2/7), (241/840), (-3/4), (-6904383811/10000000000), (17518151423/10000000000), (-3750000000000000000000/122627059938179748574903), 2⟩],
   [⟨5, (2/7), (241/840), (-1/2), (-201449201/500000000), (17518151423/10000000000), (26855468750000000000/239505976494770105799), 2⟩],
   (86735018573905331/223640570000000000)⟩

theorem checked12 : input12.check 15 strip240Cell12 strip240Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip240Box3.domain 15)
  | 8 => some ⟨strip240Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip240Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip240Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip240Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip240Cell12, input12.certify checked12⟩
  | _ => none

theorem covers3 : strip240Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip240
