module

public import Seventeen.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip254

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (127/420), (17/56), (-1/2), (-4808129481/10000000000), (9479014819/5000000000), (-46250000000000000000000/132706207445496852116873), 2⟩],
   [⟨5, (127/420), (17/56), 0, (63585471/5000000000), (9479014819/5000000000), (-11250000000000000000000/132706207445496852116873), 2⟩],
   (-133302880781893080372335619831828529603/506413280921443077730468750000000000000)⟩

theorem checked2 : input2.check 17 strip254Cell2 strip254Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (127/420), (17/56), 0, (63585471/5000000000), (9479014819/5000000000), (-11250000000000000000000/132706207445496852116873), 2⟩],
   [⟨5, (127/420), (17/56), (1/8), (278162101/2000000000), (9479014819/5000000000), (-2500000000000000000000/132706207445496852116873), 2⟩],
   (-103074069621250000/3503832430159173727)⟩

theorem checked3 : input3.check 17 strip254Cell3 strip254Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (127/420), (509/1680), (1/8), (1501303781/10000000000), (9473763131/5000000000), (-1343750000000000000000/99474512857160386189167), 2⟩],
   [⟨5, (127/420), (509/1680), (3/16), (533601387/2500000000), (9473763131/5000000000), (1000000000000000000/51341684066493324819), 2⟩],
   (2757741875000/28484360339649)⟩

theorem checked4 : input4.check 17 strip254Cell4 strip254Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (509/1680), (17/56), (1/8), (1493835503/10000000000), (9479014819/5000000000), (-2500000000000000000000/132706207445496852116873), 2⟩],
   [⟨5, (509/1680), (17/56), (3/16), (2126847359/10000000000), (9479014819/5000000000), (38146972656250000/2699914702848119659), 2⟩],
   (17314430000000/228255624704903)⟩

theorem checked5 : input5.check 17 strip254Cell5 strip254Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨6, (127/420), (17/56), (-13/16), (-76657329/100000000), (9479014819/5000000000), (38146972656250000/2699914702848119659), 2⟩],
   [⟨6, (127/420), (17/56), (-3/4), (-3468082913/5000000000), (9479014819/5000000000), (381469726562500000/8099744108544358977), 2⟩],
   (6423095000000/28484360339649)⟩

theorem checked6 : input6.check 17 strip254Cell6 strip254Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (127/420), (17/56), (-3/4), (-3468082913/5000000000), (9479014819/5000000000), (381469726562500000/8099744108544358977), 2⟩],
   [⟨6, (127/420), (17/56), (-1/2), (-32296511/80000000), (9479014819/5000000000), (76293945312500000/426302321502334683), 2⟩],
   (32602656292446755473/94947867798830000000)⟩

theorem checked7 : input7.check 17 strip254Cell7 strip254Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip254Box1.domain 17)
  | 2 => some ⟨strip254Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip254Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip254Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip254Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip254Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip254Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip254Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip254
