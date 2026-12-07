module

public import Step15.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip238

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (17/60), (239/840), (-3/4), (-6840571891/10000000000), (4368602587/2500000000), (-1425000000000000000000/2446417448264326163683), 3⟩],
   [⟨4, (17/60), (239/840), (-1/2), (-1153894429/2500000000), (4368602587/2500000000), (-1075000000000000000000/2446417448264326163683), 3⟩],
   (-3634973226737945131680846919013523363/2754402749746127519000000000000000000)⟩

theorem checked3 : input3.check 15 strip238Cell3 strip238Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (17/60), (239/840), (-1/2), (-1153894429/2500000000), (4368602587/2500000000), (-1075000000000000000000/2446417448264326163683), 3⟩],
   [⟨4, (17/60), (239/840), (-3/8), (-1723301509/5000000000), (4368602587/2500000000), (-900000000000000000000/2446417448264326163683), 3⟩],
   (-649368351562500000/586357651555973479)⟩

theorem checked4 : input4.check 15 strip238Cell4 strip238Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (17/60), (239/840), (-3/8), (-1723301509/5000000000), (4368602587/2500000000), (-900000000000000000000/2446417448264326163683), 3⟩],
   [⟨4, (17/60), (239/840), (-1/4), (-1123235367/5000000000), (4368602587/2500000000), (-725000000000000000000/2446417448264326163683), 2⟩],
   (-299704672350000000000/327773927219789174761)⟩

theorem checked5 : input5.check 15 strip238Cell5 strip238Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (17/60), (239/840), (-1/4), (-1123235367/5000000000), (4368602587/2500000000), (-725000000000000000000/2446417448264326163683), 2⟩],
   [⟨4, (17/60), (239/840), 0, (224721723/10000000000), (4368602587/2500000000), (-375000000000000000000/2446417448264326163683), 2⟩],
   (-504339783964350848929413/749197547930946685168000)⟩

theorem checked6 : input6.check 15 strip238Cell6 strip238Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip238Box1.domain 15)
  | 3 => some ⟨strip238Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip238Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip238Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip238Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip238Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip238
