module

public import Step15.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip239

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (239/840), (2/7), (-1/2), (-461352861/1000000000), (8748177653/5000000000), (-27500000000000000000000/61237243562439225831893), 3⟩],
   [⟨4, (239/840), (2/7), 0, (214324137/10000000000), (8748177653/5000000000), (-10000000000000000000000/61237243562439225831893), 2⟩],
   (-1914870362604023658827988994707692817/3653088237608637025475000000000000000)⟩

theorem checked7 : input7.check 15 strip239Cell7 strip239Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (239/840), (2/7), 0, (214324137/10000000000), (8748177653/5000000000), (-10000000000000000000000/61237243562439225831893), 2⟩],
   [⟨4, (239/840), (2/7), (1/4), (2735191163/10000000000), (8748177653/5000000000), (-1250000000000000000000/61237243562439225831893), 2⟩],
   (-5153146419531250000/146123529504345481019)⟩

theorem checked8 : input8.check 15 strip239Cell8 strip239Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨4, (239/840), (2/7), (1/4), (2735191163/10000000000), (8748177653/5000000000), (-1250000000000000000000/61237243562439225831893), 2⟩],
   [⟨4, (239/840), (2/7), (1/2), (5263408917/10000000000), (8748177653/5000000000), (31250000000000000000/255155181566710328883), 2⟩],
   (156986335913096737341/405050610075406250000)⟩

theorem checked9 : input9.check 15 strip239Cell9 strip239Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip239Box2.domain 15)
  | 7 => some ⟨strip239Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip239Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip239Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip239Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip239
