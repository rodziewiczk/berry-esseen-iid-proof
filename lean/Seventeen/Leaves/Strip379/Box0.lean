module

public import Seventeen.CountPlacement.Strip379

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip379

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (379/840), (253/560), 0, 0, (5129864463/2500000000), (-3175000000000000000000/9575746996556537061111), 2⟩, ⟨7, (253/560), (19/42), 0, 0, (20521820697/10000000000), (-145000000000000000000000/430958234582343359319813), 2⟩],
   [⟨7, (379/840), (19/42), (1/2), (5091832553/10000000000), (20521820697/10000000000), (-40000000000000000000000/430958234582343359319813), 2⟩],
   (-261883042995593977051988382118805331387/981185196442145081919687500000000000000)⟩

theorem checked0 : input0.check 17 strip379Cell0 strip379Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (379/840), (19/42), (-1/2), (-2522601787/5000000000), (20521820697/10000000000), (-40000000000000000000000/430958234582343359319813), 2⟩],
   [⟨8, (379/840), (19/42), 0, (94497827/10000000000), (20521820697/10000000000), (3250000000000000000000/21547911733451655009129), 2⟩],
   (33152745000000/62101613102429)⟩

theorem checked1 : input1.check 17 strip379Cell1 strip379Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨8, (379/840), (19/42), 0, (94497827/10000000000), (20521820697/10000000000), (3250000000000000000000/21547911733451655009129), 2⟩],
   [⟨8, (379/840), (19/42), (1/2), (2521092903/5000000000), (20521820697/10000000000), (8500000000000000000000/21547911733451655009129), 3⟩],
   (42741731314325854629/77627016378036250000)⟩

theorem checked2 : input2.check 17 strip379Cell2 strip379Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip379Box0.domain 17)
  | 0 => some ⟨strip379Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip379Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip379Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip379Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip379
