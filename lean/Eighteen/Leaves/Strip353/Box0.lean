module

public import Eighteen.CountPlacement.Strip353

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip353

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨7, (353/840), (471/1120), 0, 0, (10471792697/5000000000), (-19937500000000000000000/73302548876733381680097), 2⟩, ⟨7, (471/1120), (101/240), 0, 0, (209456141/100000000), (-1437500000000000000000/5236403524212438614493), 2⟩, ⟨7, (101/240), (283/672), 0, 0, (10473817499/5000000000), (-20312500000000000000000/73316722478608874479347), 2⟩, ⟨7, (283/672), (59/140), 0, 0, (20949648091/10000000000), (-41000000000000000000000/146647536620973651428697), 2⟩],
   [⟨7, (353/840), (59/140), (1/2), (496026273/1000000000), (20949648091/10000000000), (-2000000000000000000000/48882512206991217142899), 2⟩],
   (-24560006379253103356189905316717549017/242082613220799953016875000000000000000)⟩

theorem checked0 : input0.check 18 strip353Cell0 strip353Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨8, (353/840), (59/140), (-1/2), (-5023130673/10000000000), (20949648091/10000000000), (-2000000000000000000000/48882512206991217142899), 2⟩],
   [⟨8, (353/840), (59/140), 0, (162465199/10000000000), (20949648091/10000000000), (36250000000000000000/183309420813383376743), 3⟩],
   (351201679982510140539/530342255291166250000)⟩

theorem checked1 : input1.check 18 strip353Cell1 strip353Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip353Box0.domain 18)
  | 0 => some ⟨strip353Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip353Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip353Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip353
