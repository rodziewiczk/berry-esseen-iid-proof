module

public import Step16.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip278

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (139/420), (93/280), (-1/2), (-2433427827/5000000000), (4709819313/2500000000), (-890625000/2060545949), 3⟩],
   [⟨5, (139/420), (557/1680), 0, 0, (9415387307/5000000000), (-16000000000/98861566713), 2⟩, ⟨5, (557/1680), (93/280), 0, 0, (4709819313/2500000000), (-31250000/187322359), 2⟩],
   (-1105529502087773590572511562299389711007/2128389084573830825470000000000000000000)⟩

theorem checked1 : input1.check 16 strip278Cell1 strip278Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (139/420), (557/1680), 0, 0, (9415387307/5000000000), (-16000000000/98861566713), 2⟩, ⟨5, (557/1680), (93/280), 0, 0, (4709819313/2500000000), (-31250000/187322359), 2⟩],
   [⟨5, (139/420), (93/280), (1/8), (620596679/5000000000), (4709819313/2500000000), (-207031250/2060545949), 2⟩],
   (-64084748352625000000/212838908457383082547)⟩

theorem checked2 : input2.check 16 strip278Cell2 strip278Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (139/420), (557/1680), (1/8), (167928541/1250000000), (9415387307/5000000000), (-9437500000/98861566713), 2⟩],
   [⟨5, (139/420), (557/1680), (3/16), (988221619/5000000000), (9415387307/5000000000), (-6156250000/98861566713), 2⟩],
   (-736972714064056640625/3826126859453323077946)⟩

theorem checked3 : input3.check 16 strip278Cell3 strip278Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (557/1680), (93/280), (1/8), (335035573/2500000000), (4709819313/2500000000), (-207031250/2060545949), 2⟩],
   [⟨5, (557/1680), (93/280), (3/16), (986561599/5000000000), (4709819313/2500000000), (-138671875/2060545949), 2⟩],
   (-713289640587453125000/3408512211477153776263)⟩

theorem checked4 : input4.check 16 strip278Cell4 strip278Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(59/64),
   [0, (7481/4096)],
   [⟨5, (139/420), (93/280), (3/16), (1873664221/10000000000), (4709819313/2500000000), (-138671875/2060545949), 2⟩],
   [⟨5, (139/420), (93/280), (1/4), (2507548617/10000000000), (4709819313/2500000000), (-70312500/2060545949), 2⟩],
   (-34462177199146484375/425677816914766165094)⟩

theorem checked5 : input5.check 16 strip278Cell5 strip278Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨5, (139/420), (93/280), (1/4), (2507548617/10000000000), (4709819313/2500000000), (-70312500/2060545949), 2⟩],
   [⟨5, (139/420), (93/280), (1/2), (201731509/400000000), (4709819313/2500000000), (13000000000000000000000/131874940764032968735191), 2⟩],
   (77321513053024140537/229743060833420000000)⟩

theorem checked6 : input6.check 16 strip278Cell6 strip278Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip278Box1.domain 16)
  | 1 => some ⟨strip278Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip278Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip278Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip278Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip278Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip278Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip278Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip278
