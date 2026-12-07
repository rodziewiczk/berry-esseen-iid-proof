module

public import Step15.CountPlacement.Strip294

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip294

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input18 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/20), (589/1680), 0, 0, (18480187383/10000000000), (-2265625000000000000000/16170163958055732330867), 2⟩, ⟨5, (589/1680), (59/168), 0, 0, (3697477997/2000000000), (-1171875000000000000000/8088233117674498777877), 2⟩],
   [⟨5, (7/20), (59/168), (1/2), (2503241007/5000000000), (3697477997/2000000000), (507812500000000000000/4044116559685508682327), 2⟩],
   (199475000000/434042336637)⟩

theorem checked18 : input18.check 15 strip294Cell18 strip294Box3.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (7/20), (59/168), (-1/2), (-4421348613/10000000000), (3697477997/2000000000), (507812500000000000000/4044116559685508682327), 2⟩],
   [⟨6, (7/20), (59/168), 0, (206370867/2000000000), (3697477997/2000000000), (1601562500000000000000/4044116559685508682327), 3⟩],
   (20192964038558531/20377574490000000)⟩

theorem checked19 : input19.check 15 strip294Cell19 strip294Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip294Box3.domain 15)
  | 18 => some ⟨strip294Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip294Cell19, input19.certify checked19⟩
  | _ => none

theorem covers3 : strip294Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip294
