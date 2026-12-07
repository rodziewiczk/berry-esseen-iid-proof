module

public import Step15.CountPlacement.Strip295

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip295

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (59/168), (37/105), (-1/2), (-493412271/1000000000), (18501700603/10000000000), (-55000000000000000000000/129511904190378373149297), 3⟩],
   [⟨5, (59/168), (197/560), 0, 0, (9247280523/5000000000), (-2421875000000000000000/16182740913762937709559), 2⟩, ⟨5, (197/560), (37/105), 0, 0, (18501700603/10000000000), (-20000000000000000000000/129511904190378373149297), 2⟩],
   (-305965666323003615081013604629020069525162369/520708379459373945312500000000000000000000000)⟩

theorem checked0 : input0.check 15 strip295Cell0 strip295Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip295Box0.domain 15)
  | 0 => some ⟨strip295Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip295Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip295
