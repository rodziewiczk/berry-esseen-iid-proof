module

public import Step15.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip238

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (17/60), (239/840), (-1/2), (-1153894429/2500000000), (4368602587/2500000000), (-1075000000000000000000/2446417448264326163683), 3⟩],
   [⟨4, (17/60), (239/840), 0, (224721723/10000000000), (4368602587/2500000000), (-375000000000000000000/2446417448264326163683), 2⟩],
   (-24557419018673750592096850296321399/50022466582376955601562500000000000)⟩

theorem checked7 : input7.check 15 strip238Cell7 strip238Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (17/60), (239/840), 0, (224721723/10000000000), (4368602587/2500000000), (-375000000000000000000/2446417448264326163683), 2⟩],
   [⟨4, (17/60), (239/840), (1/4), (2747132917/10000000000), (4368602587/2500000000), (-25000000000000000000/2446417448264326163683), 2⟩],
   0⟩

theorem checked8 : input8.check 15 strip238Cell8 strip238Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨4, (17/60), (239/840), (1/4), (2747132917/10000000000), (4368602587/2500000000), (-25000000000000000000/2446417448264326163683), 2⟩],
   [⟨4, (17/60), (239/840), (1/2), (5273228279/10000000000), (4368602587/2500000000), (507812500000000000000/3822527263761211710033), 2⟩],
   (4050768329174439/10424079919750000)⟩

theorem checked9 : input9.check 15 strip238Cell9 strip238Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip238Box2.domain 15)
  | 7 => some ⟨strip238Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip238Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip238Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip238Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip238
