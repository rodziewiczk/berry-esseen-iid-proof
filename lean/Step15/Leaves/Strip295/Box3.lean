module

public import Step15.CountPlacement.Strip295

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip295

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input18 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (59/168), (197/560), 0, 0, (9247280523/5000000000), (-2421875000000000000000/16182740913762937709559), 2⟩, ⟨5, (197/560), (37/105), 0, 0, (18501700603/10000000000), (-20000000000000000000000/129511904190378373149297), 2⟩],
   [⟨5, (59/168), (37/105), (1/2), (2501430853/5000000000), (18501700603/10000000000), (78125000000000000000/674541167799597377097), 2⟩],
   (816850125000/1918617935363)⟩

theorem checked18 : input18.check 15 strip295Cell18 strip295Box3.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (59/168), (37/105), (-1/2), (-445445499/1000000000), (18501700603/10000000000), (78125000000000000000/674541167799597377097), 2⟩],
   [⟨6, (59/168), (37/105), 0, (987361619/10000000000), (18501700603/10000000000), (781250000000000000000/2023623503398792131291), 3⟩],
   (75482176108461447591/76744717414520000000)⟩

theorem checked19 : input19.check 15 strip295Cell19 strip295Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip295Box3.domain 15)
  | 18 => some ⟨strip295Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip295Cell19, input19.certify checked19⟩
  | _ => none

theorem covers3 : strip295Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip295
