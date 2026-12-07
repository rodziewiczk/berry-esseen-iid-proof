module

public import Eighteen.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip229

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (229/840), (23/84), 0, (117274511/2000000000), (1182403807/625000000), (-16250000000000000000/33107306594790441573), 3⟩],
   [⟨4, (229/840), (23/84), (1/4), (760150481/2500000000), (1182403807/625000000), (-11875000000000000000/33107306594790441573), 3⟩],
   (-258363352780397710528676208126862302093/201288157814114074023125000000000000000)⟩

theorem checked0 : input0.check 18 strip229Cell0 strip229Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨4, (229/840), (23/84), (1/4), (760150481/2500000000), (1182403807/625000000), (-11875000000000000000/33107306594790441573), 3⟩],
   [⟨4, (229/840), (23/84), (1/2), (5613781461/10000000000), (1182403807/625000000), (-2500000000000000000/11035768864930147191), 2⟩],
   (-260441526145500000000/322061052502582518437)⟩

theorem checked1 : input1.check 18 strip229Cell1 strip229Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (229/840), (23/84), (-1/2), (-4650623093/10000000000), (1182403807/625000000), (-2500000000000000000/11035768864930147191), 2⟩],
   [⟨5, (229/840), (23/84), 0, (216800137/5000000000), (1182403807/625000000), (62500000000000000000/1655365330111143312123), 2⟩],
   (-567028679056688782796373/805152631256456296092500)⟩

theorem checked2 : input2.check 18 strip229Cell2 strip229Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip229Box0.domain 18)
  | 0 => some ⟨strip229Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip229Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip229Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip229Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip229
