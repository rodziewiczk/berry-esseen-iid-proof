module

public import Step15.CountPlacement.Strip308

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip308

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (11/30), (103/280), (-1/2), (-2415264859/5000000000), (9338193053/5000000000), (-17812500000000000000000/32683675678322224434011), 3⟩],
   [⟨5, (11/30), (617/1680), 0, 0, (3734010697/2000000000), (-35625000000000000000000/130690374385575301862369), 2⟩, ⟨5, (617/1680), (103/280), 0, 0, (9338193053/5000000000), (-9062500000000000000000/32683675678322224434011), 2⟩],
   (-430686734098879148203341990060834189/544150371590122248500000000000000000)⟩

theorem checked0 : input0.check 15 strip308Cell0 strip308Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (11/30), (617/1680), 0, 0, (3734010697/2000000000), (-35625000000000000000000/130690374385575301862369), 2⟩, ⟨5, (617/1680), (103/280), 0, 0, (9338193053/5000000000), (-9062500000000000000000/32683675678322224434011), 2⟩],
   [⟨5, (11/30), (103/280), (1/2), (5020302901/10000000000), (9338193053/5000000000), (-312500000000000000000/32683675678322224434011), 2⟩],
   (-1162355856526036747337523/1915409307997230314720000)⟩

theorem checked1 : input1.check 15 strip308Cell1 strip308Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip308Box0.domain 15)
  | 0 => some ⟨strip308Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip308Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip308Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip308
