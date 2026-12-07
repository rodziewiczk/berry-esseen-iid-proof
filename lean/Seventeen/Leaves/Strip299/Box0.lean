module

public import Seventeen.CountPlacement.Strip299

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip299

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [0],
   [⟨5, (299/840), (5/14), (1/4), (1426742313/5000000000), (3951233339/2000000000), (-57500000000000000000000/138293166844953291004603), 3⟩],
   [⟨5, (299/840), (5/14), (1/2), (548608167/1000000000), (3951233339/2000000000), (-40000000000000000000000/138293166844953291004603), 2⟩],
   (-4300505327941932430613120634595811/4861048472380363427734375000000000)⟩

theorem checked0 : input0.check 17 strip299Cell0 strip299Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (299/840), (5/14), (-1/2), (-1007688351/2000000000), (3951233339/2000000000), (-40000000000000000000000/138293166844953291004603), 2⟩],
   [⟨6, (299/840), (599/1680), 0, 0, (19748832991/10000000000), (-12875000000000000000000/414725492792721379105221), 2⟩, ⟨6, (599/1680), (5/14), 0, 0, (3951233339/2000000000), (-5000000000000000000000/138293166844953291004603), 2⟩],
   (-33766394815234375/398217090857399372)⟩

theorem checked1 : input1.check 17 strip299Cell1 strip299Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (299/840), (599/1680), 0, 0, (19748832991/10000000000), (-12875000000000000000000/414725492792721379105221), 2⟩, ⟨6, (599/1680), (5/14), 0, 0, (3951233339/2000000000), (-5000000000000000000000/138293166844953291004603), 2⟩],
   [⟨6, (299/840), (5/14), (1/4), (497666967/2000000000), (3951233339/2000000000), (3125000000000000000000/34573291718462142850897), 2⟩],
   (279823530000000/774503516611513)⟩

theorem checked2 : input2.check 17 strip299Cell2 strip299Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨6, (299/840), (5/14), (1/4), (497666967/2000000000), (3951233339/2000000000), (3125000000000000000000/34573291718462142850897), 2⟩],
   [⟨6, (299/840), (5/14), (1/2), (499275949/1000000000), (3951233339/2000000000), (7500000000000000000000/34573291718462142850897), 3⟩],
   (48592110000000/59577193585501)⟩

theorem checked3 : input3.check 17 strip299Cell3 strip299Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (299/840), (5/14), (-1/2), (-2125633903/5000000000), (3951233339/2000000000), (7500000000000000000000/34573291718462142850897), 3⟩],
   [⟨7, (299/840), (5/14), 0, (617412863/5000000000), (3951233339/2000000000), (16250000000000000000000/34573291718462142850897), 4⟩],
   (61611508653725617776/60508087235274453125)⟩

theorem checked4 : input4.check 17 strip299Cell4 strip299Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip299Box0.domain 17)
  | 0 => some ⟨strip299Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip299Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip299Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip299Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip299Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip299Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip299
