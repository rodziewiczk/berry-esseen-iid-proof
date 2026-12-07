module

public import Eighteen.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip251

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [1],
   [⟨5, (251/840), (3/10), (-1/2), (-1176094437/2500000000), (1215138881/625000000), (-500000000000000000000/1080123449509277126977), 3⟩],
   [⟨5, (251/840), (3/10), (-3/8), (-886426929/2500000000), (1215138881/625000000), (-3875000000000000000000/9721111045583494142793), 3⟩],
   (-176415069667112484949719352027449/136224589199116432000000000000000)⟩

theorem checked0 : input0.check 18 strip251Cell0 strip251Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (251/840), (3/10), (-3/8), (-886426929/2500000000), (1215138881/625000000), (-3875000000000000000000/9721111045583494142793), 3⟩],
   [⟨5, (251/840), (3/10), (-1/4), (-2356969643/10000000000), (1215138881/625000000), (-3250000000000000000000/9721111045583494142793), 2⟩],
   (-303132139200000/274646349191767)⟩

theorem checked1 : input1.check 18 strip251Cell1 strip251Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (251/840), (3/10), (-1/4), (-2356969643/10000000000), (1215138881/625000000), (-3250000000000000000000/9721111045583494142793), 2⟩],
   [⟨5, (251/840), (3/10), 0, (93201501/10000000000), (1215138881/625000000), (-2000000000000000000000/9721111045583494142793), 2⟩],
   (-5804831275200000/8514036824944777)⟩

theorem checked2 : input2.check 18 strip251Cell2 strip251Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (251/840), (503/1680), 0, (102968667/5000000000), (19431180891/10000000000), (-13625000000000000000000/68009133116077177722957), 2⟩],
   [⟨5, (251/840), (503/1680), (1/16), (207482921/2500000000), (19431180891/10000000000), (-3812500000000000000000/22669711038692392574319), 2⟩],
   (-489365741133243458787303/756174220633457611353625)⟩

theorem checked3 : input3.check 18 strip251Cell3 strip251Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (503/1680), (3/10), 0, (101883507/5000000000), (1215138881/625000000), (-2000000000000000000000/9721111045583494142793), 2⟩],
   [⟨5, (503/1680), (3/10), (1/16), (413728281/5000000000), (1215138881/625000000), (-187500000000000000000/1080123449509277126977), 2⟩],
   (-1116311038462273345263/1729658101598550781250)⟩

theorem checked4 : input4.check 18 strip251Cell4 strip251Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip251Box0.domain 18)
  | 0 => some ⟨strip251Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip251Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip251Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip251Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip251Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip251Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip251
