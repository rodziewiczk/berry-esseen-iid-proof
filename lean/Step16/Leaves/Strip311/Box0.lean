module

public import Step16.CountPlacement.Strip311

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip311

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨5, (311/840), (13/35), 0, (190592737/10000000000), (19327468029/10000000000), (-1500000000/3074824459), 3⟩],
   [⟨5, (311/840), (13/35), (1/4), (270198913/1000000000), (19327468029/10000000000), (-12125000000/33823069049), 3⟩],
   (-164782409224298084825183874677420841991/156286099153221727527500000000000000000)⟩

theorem checked0 : input0.check 16 strip311Cell0 strip311Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(35/32),
   [0],
   [⟨5, (311/840), (13/35), (1/4), (270198913/1000000000), (19327468029/10000000000), (-12125000000/33823069049), 3⟩],
   [⟨5, (311/840), (13/35), (1/2), (2666205137/5000000000), (19327468029/10000000000), (-7750000000/33823069049), 2⟩],
   (-41812750598500000000/62514439661288691011)⟩

theorem checked1 : input1.check 16 strip311Cell1 strip311Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (311/840), (13/35), (-1/2), (-5052595671/10000000000), (19327468029/10000000000), (-7750000000/33823069049), 2⟩],
   [⟨6, (311/840), (13/35), 0, (7637971/10000000000), (19327468029/10000000000), (31250000000000000000/1056970908000264242727), 2⟩],
   (265440000000/1966361853053)⟩

theorem checked2 : input2.check 16 strip311Cell2 strip311Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [(-3/8), (1163/1024)],
   [⟨6, (311/840), (13/35), 0, (7637971/10000000000), (19327468029/10000000000), (31250000000000000000/1056970908000264242727), 2⟩],
   [⟨6, (311/840), (13/35), (1/2), (5027823833/10000000000), (19327468029/10000000000), (101562500000000000000/352323636000088080909), 3⟩],
   (49479967963969641/151258604081000000)⟩

theorem checked3 : input3.check 16 strip311Cell3 strip311Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip311Box0.domain 16)
  | 0 => some ⟨strip311Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip311Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip311Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip311Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip311Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip311
