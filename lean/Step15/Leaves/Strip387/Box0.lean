module

public import Step15.CountPlacement.Strip387

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip387

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (129/280), (97/210), (-1/2), (-2534058349/5000000000), (19308628363/10000000000), (-2000000000000000000000/9010693234498425248723), 2⟩],
   [⟨7, (129/280), (155/336), 0, 0, (1206678309/625000000), (3906250000000000000/93852757373223007313), 2⟩, ⟨7, (155/336), (97/210), 0, 0, (19308628363/10000000000), (78125000000000000000/2111881227259721256549), 2⟩],
   (436351562500/3034184438529)⟩

theorem checked0 : input0.check 15 strip387Cell0 strip387Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (129/280), (155/336), 0, 0, (1206678309/625000000), (3906250000000000000/93852757373223007313), 2⟩, ⟨7, (155/336), (97/210), 0, 0, (19308628363/10000000000), (78125000000000000000/2111881227259721256549), 2⟩],
   [⟨7, (129/280), (97/210), (1/2), (999458331/2000000000), (19308628363/10000000000), (625000000000000000000/2111881227259721256549), 3⟩],
   (25896833445416510633/48546951016464000000)⟩

theorem checked1 : input1.check 15 strip387Cell1 strip387Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip387Box0.domain 15)
  | 0 => some ⟨strip387Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip387Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip387Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip387
