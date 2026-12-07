module

public import Seventeen.CountPlacement.Strip259

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip259

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(75/64),
   [0],
   [⟨4, (37/120), (328380559014217/1062500000000000), (1/4), (54346329/156250000), (9526592921/5000000000), (-33029241586430000000/62674953412392085853), 3⟩],
   [⟨4, (37/120), (328380559014217/1062500000000000), (1/2), (1528766163/2500000000), (9526592921/5000000000), (-471305590142170000000/1190824114835449631207), 3⟩],
   (-4726669162714784393313096063455462926000000/3625736108767774792918163788767647609681613)⟩

theorem checked0 : input0.check 17 strip259Cell0 strip259Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (37/120), (13/42), (-1/2), (-961411611/2000000000), (23826259/12500000), (-80000000000000000000000/200140575553469809360179), 3⟩],
   [⟨5, (37/120), (13/42), 0, (69400493/10000000000), (23826259/12500000), (-2500000000000000000000/18194597777588164487289), 2⟩],
   (-45135682924695748517753715760831332905388336482769/73568230593318327566833496093750000000000000000000)⟩

theorem checked1 : input1.check 17 strip259Cell1 strip259Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip259Box0.domain 17)
  | 0 => some ⟨strip259Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip259Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip259Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip259
