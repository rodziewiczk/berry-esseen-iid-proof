module

public import Step16.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip248

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input28 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (31/105), (592508259812303/2000000000000000), (-11/16), (-657034551/1000000000), (9132088927/5000000000), (-53445759812303/228302223150000), 2⟩],
   [⟨5, (31/105), (592508259812303/2000000000000000), (-5/8), (-148289769/250000000), (9132088927/5000000000), (-15211086604101/76100741050000), 2⟩],
   (-21898095146974281618061736934589586066750000/33823982332709735442834337584845270170524927)⟩

theorem checked28 : input28.check 16 strip248Cell28 strip248Box1.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (31/105), (83/280), (-5/8), (-5962166227/10000000000), (9133644913/5000000000), (-804687500/3995969649), 2⟩],
   [⟨5, (31/105), (83/280), (-1/2), (-7301211/15625000), (9133644913/5000000000), (-531250000/3995969649), 2⟩],
   (-98354584346137046448359200702798277351/236881037054067659175000000000000000000)⟩

theorem checked29 : input29.check 16 strip248Cell29 strip248Box1.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (31/105), (83/280), (-1/2), (-7301211/15625000), (9133644913/5000000000), (-531250000/3995969649), 2⟩],
   [⟨5, (31/105), (83/280), (-3/8), (-210725311/625000000), (9133644913/5000000000), (-85937500/1331989883), 2⟩],
   (-135128946410937500/728864729397131259)⟩

theorem checked30 : input30.check 16 strip248Cell30 strip248Box1.domain := by decide +kernel

def input31 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨5, (31/105), (83/280), (-3/8), (-210725311/625000000), (9133644913/5000000000), (-85937500/1331989883), 2⟩],
   [⟨5, (31/105), (83/280), (-5/16), (-2718481199/10000000000), (9133644913/5000000000), (-121093750/3995969649), 2⟩],
   (-5199488902833203125/75801931857301650936)⟩

theorem checked31 : input31.check 16 strip248Cell31 strip248Box1.domain := by decide +kernel

def input32 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (31/105), (83/280), (-5/16), (-2718481199/10000000000), (9133644913/5000000000), (-121093750/3995969649), 2⟩],
   [⟨5, (31/105), (83/280), (-1/4), (-1032339983/5000000000), (9133644913/5000000000), (500000000000000000000/127871028796031967757199), 2⟩],
   (143996015625/2616018614378)⟩

theorem checked32 : input32.check 16 strip248Cell32 strip248Box1.domain := by decide +kernel

def input33 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (31/105), (83/280), (-1/4), (-1032339983/5000000000), (9133644913/5000000000), (500000000000000000000/127871028796031967757199), 2⟩],
   [⟨5, (31/105), (83/280), 0, (108239317/2000000000), (9133644913/5000000000), (18000000000000000000000/127871028796031967757199), 2⟩],
   (299927975383505376747/837125956600960000000)⟩

theorem checked33 : input33.check 16 strip248Cell33 strip248Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip248Box1.domain 16)
  | 28 => some ⟨strip248Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip248Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip248Cell30, input30.certify checked30⟩
  | 31 => some ⟨strip248Cell31, input31.certify checked31⟩
  | 32 => some ⟨strip248Cell32, input32.certify checked32⟩
  | 33 => some ⟨strip248Cell33, input33.certify checked33⟩
  | _ => none

theorem covers1 : strip248Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip248
