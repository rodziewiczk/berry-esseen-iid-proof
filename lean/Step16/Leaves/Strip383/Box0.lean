module

public import Step16.CountPlacement.Strip383

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip383

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (383/840), (16/35), (-1/2), (-631408857/1250000000), (19926395171/10000000000), (-1781250000/4358898943), 3⟩],
   [⟨7, (383/840), (73/160), 0, 0, (19923290391/10000000000), (-250000000/1660274199), 2⟩, ⟨7, (73/160), (767/1680), 0, 0, (3984866497/2000000000), (-16000000000/104602745541), 2⟩, ⟨7, (767/1680), (307/672), 0, 0, (19925367411/10000000000), (-4062500000/26152044723), 2⟩, ⟨7, (307/672), (16/35), 0, 0, (19926395171/10000000000), (-687500000/4358898943), 2⟩],
   (-309231618632561579725231165050345634327/669649175429798500409882812500000000000)⟩

theorem checked0 : input0.check 16 strip383Cell0 strip383Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (383/840), (73/160), 0, 0, (19923290391/10000000000), (-250000000/1660274199), 2⟩, ⟨7, (73/160), (767/1680), 0, 0, (3984866497/2000000000), (-16000000000/104602745541), 2⟩, ⟨7, (767/1680), (307/672), 0, 0, (19925367411/10000000000), (-4062500000/26152044723), 2⟩, ⟨7, (307/672), (16/35), 0, 0, (19926395171/10000000000), (-687500000/4358898943), 2⟩],
   [⟨7, (383/840), (16/35), (1/2), (309841643/625000000), (19926395171/10000000000), (13000000000000000000000/139484766204034871191551), 2⟩],
   (144100740000000/435876223359371)⟩

theorem checked1 : input1.check 16 strip383Cell1 strip383Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (383/840), (16/35), (-1/2), (-4630811/9765625), (19926395171/10000000000), (13000000000000000000000/139484766204034871191551), 2⟩],
   [⟨8, (383/840), (16/35), 0, (540153467/10000000000), (19926395171/10000000000), (16000000000000000000000/46494922068011623730517), 3⟩],
   (1179480296227073247603/2179381116796855000000)⟩

theorem checked2 : input2.check 16 strip383Cell2 strip383Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip383Box0.domain 16)
  | 0 => some ⟨strip383Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip383Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip383Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip383Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip383
