module

public import Eighteen.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip240

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [(5/4)],
   [⟨5, (2/7), (241/840), (-3/4), (-7056771041/10000000000), (95950867/50000000), (-64000000000000000000000/134331213777363649139751), 3⟩],
   [⟨5, (2/7), (241/840), (-1/2), (-2366224949/5000000000), (95950867/50000000), (-15500000000000000000000/44777071259121216379917), 3⟩],
   (-16275345768019558493368983186214479291/14338447718133973120000000000000000000)⟩

theorem checked0 : input0.check 18 strip240Cell0 strip240Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨5, (2/7), (241/840), (-1/2), (-2366224949/5000000000), (95950867/50000000), (-15500000000000000000000/44777071259121216379917), 3⟩],
   [⟨5, (2/7), (241/840), (-3/8), (-110246277/312500000), (95950867/50000000), (-37750000000000000000000/134331213777363649139751), 2⟩],
   (-42817876452421875/44807649119168666)⟩

theorem checked1 : input1.check 18 strip240Cell1 strip240Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [(3/2)],
   [⟨5, (2/7), (481/1680), (-3/8), (-213502929/625000000), (9589127759/5000000000), (-1480000000000000000000/5369911543809676877391), 2⟩],
   [⟨5, (2/7), (481/1680), (-5/16), (-701038999/2500000000), (9589127759/5000000000), (-145000000000000000000/596656838201075208599), 2⟩],
   (-19266413035078125/22364628274228838)⟩

theorem checked2 : input2.check 18 strip240Cell2 strip240Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [(3/2)],
   [⟨5, (481/1680), (241/840), (-3/8), (-106857141/312500000), (95950867/50000000), (-37750000000000000000000/134331213777363649139751), 2⟩],
   [⟨5, (481/1680), (241/840), (-5/16), (-1404251571/5000000000), (95950867/50000000), (-11125000000000000000000/44777071259121216379917), 2⟩],
   (-104173592646375000000/118538635744760705903)⟩

theorem checked3 : input3.check 18 strip240Cell3 strip240Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (2/7), (241/840), (-5/16), (-1458477747/5000000000), (95950867/50000000), (-11125000000000000000000/44777071259121216379917), 2⟩],
   [⟨5, (2/7), (241/840), (-1/4), (-2301067017/10000000000), (95950867/50000000), (-29000000000000000000000/134331213777363649139751), 2⟩],
   (-267911191125703125/358461192953349328)⟩

theorem checked4 : input4.check 18 strip240Cell4 strip240Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (2/7), (241/840), (-1/4), (-2301067017/10000000000), (95950867/50000000), (-29000000000000000000000/134331213777363649139751), 2⟩],
   [⟨5, (2/7), (241/840), 0, (99694827/5000000000), (95950867/50000000), (-11500000000000000000000/134331213777363649139751), 2⟩],
   (-5895897839727228681186573/8961529823833733200000000)⟩

theorem checked5 : input5.check 18 strip240Cell5 strip240Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip240Box0.domain 18)
  | 0 => some ⟨strip240Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip240Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip240Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip240Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip240Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip240Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip240Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip240
