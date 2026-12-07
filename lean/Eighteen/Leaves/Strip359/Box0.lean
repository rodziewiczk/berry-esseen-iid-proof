module

public import Eighteen.CountPlacement.Strip359

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip359

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (359/840), (719/1680), 0, 0, (10495982893/5000000000), (-9850000000000000000000/29388752095019442853581), 2⟩, ⟨7, (719/1680), (3/7), 0, 0, (20995626367/10000000000), (-50000000000000000000000/146969384565379016658969), 2⟩],
   [⟨7, (359/840), (3/7), (1/2), (630130743/1250000000), (20995626367/10000000000), (-5000000000000000000000/48989794855126338886323), 2⟩],
   (-1583332707635621215171220202328384894377/5211893157066791524257500000000000000000)⟩

theorem checked0 : input0.check 18 strip359Cell0 strip359Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (359/840), (3/7), (-1/2), (-5087884327/10000000000), (20995626367/10000000000), (-5000000000000000000000/48989794855126338886323), 2⟩],
   [⟨8, (359/840), (3/7), 0, (11426383/2500000000), (20995626367/10000000000), (125000000000000000000/918558653719450890531), 2⟩],
   (216151110000000/427120096230607)⟩

theorem checked1 : input1.check 18 strip359Cell1 strip359Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨8, (359/840), (3/7), 0, (11426383/2500000000), (20995626367/10000000000), (125000000000000000000/918558653719450890531), 2⟩],
   [⟨8, (359/840), (3/7), (1/2), (500925951/1000000000), (20995626367/10000000000), (31250000000000000000/83505332156313717321), 3⟩],
   (270839867286808249353/427120096230607000000)⟩

theorem checked2 : input2.check 18 strip359Cell2 strip359Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip359Box0.domain 18)
  | 0 => some ⟨strip359Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip359Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip359Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip359Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip359
