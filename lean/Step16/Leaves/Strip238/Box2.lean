module

public import Step16.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip238

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (17/60), (239/840), 0, (240620873/10000000000), (4511873351/2500000000), (-580000000/1894986807), 2⟩],
   [⟨4, (17/60), (239/840), (1/4), (1367204899/5000000000), (4511873351/2500000000), (-317500000/1894986807), 2⟩],
   (-218556763943441697851933916055736517/388075251468832702812500000000000000)⟩

theorem checked9 : input9.check 16 strip238Cell9 strip238Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(31/32),
   [0],
   [⟨4, (17/60), (239/840), (1/4), (1367204899/5000000000), (4511873351/2500000000), (-317500000/1894986807), 2⟩],
   [⟨4, (17/60), (239/840), (1/2), (264332993/500000000), (4511873351/2500000000), (-55000000/1894986807), 2⟩],
   (-1408855363312500000/21111293679904499033)⟩

theorem checked10 : input10.check 16 strip238Cell10 strip238Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨5, (17/60), (239/840), (-1/2), (-4428275147/10000000000), (4511873351/2500000000), (-55000000/1894986807), 2⟩],
   [⟨5, (17/60), (239/840), 0, (29063181/312500000), (4511873351/2500000000), (94000000000000000000000/378997361484094749340371), 3⟩],
   (8933083204949739/26060199799375000)⟩

theorem checked11 : input11.check 16 strip238Cell11 strip238Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip238Box2.domain 16)
  | 9 => some ⟨strip238Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip238Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip238Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip238Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip238
