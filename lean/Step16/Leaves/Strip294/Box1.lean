module

public import Step16.CountPlacement.Strip294

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip294

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨6, (7/20), (589/1680), (-25/32), (-768693323/1000000000), (9543127729/5000000000), (-2564453125/12525355143), 2⟩],
   [⟨6, (7/20), (589/1680), (-3/4), (-460228291/625000000), (9543127729/5000000000), (-2359375000/12525355143), 2⟩],
   (-24539805927941041278049803881517/41943140461623948625000000000000)⟩

theorem checked2 : input2.check 16 strip294Cell2 strip294Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨6, (589/1680), (59/168), (-25/32), (-3845080373/5000000000), (9546847137/5000000000), (-2626953125/12530236866), 2⟩],
   [⟨6, (589/1680), (59/168), (-3/4), (-1841913841/2500000000), (9546847137/5000000000), (-1210937500/6265118433), 2⟩],
   (-77877864684045963767695928108290407/129724114597569333886281250000000000)⟩

theorem checked3 : input3.check 16 strip294Cell3 strip294Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨6, (7/20), (59/168), (-3/4), (-7466939939/10000000000), (9546847137/5000000000), (-1210937500/6265118433), 2⟩],
   [⟨6, (7/20), (59/168), (-1/2), (-970905629/2000000000), (9546847137/5000000000), (-390625000/6265118433), 2⟩],
   (-98189652925781250/587857468978510549)⟩

theorem checked4 : input4.check 16 strip294Cell4 strip294Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨6, (7/20), (59/168), (-1/2), (-970905629/2000000000), (9546847137/5000000000), (-390625000/6265118433), 2⟩],
   [⟨6, (7/20), (59/168), (-1/4), (-3553173/16000000), (9546847137/5000000000), (27500000000000000000000/400967579796100241894949), 2⟩],
   (39895000000/144680778879)⟩

theorem checked5 : input5.check 16 strip294Cell5 strip294Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (7/20), (59/168), (-1/4), (-3553173/16000000), (9546847137/5000000000), (27500000000000000000000/400967579796100241894949), 2⟩],
   [⟨6, (7/20), (59/168), 0, (38875537/1000000000), (9546847137/5000000000), (80000000000000000000000/400967579796100241894949), 2⟩],
   (22534994637483869/67819115099531250)⟩

theorem checked6 : input6.check 16 strip294Cell6 strip294Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip294Box1.domain 16)
  | 2 => some ⟨strip294Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip294Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip294Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip294Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip294Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip294Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip294
