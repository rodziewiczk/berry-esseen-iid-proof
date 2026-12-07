module

public import Step16.CountPlacement.Strip244

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip244

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (61/210), (7/24), (-1/2), (-540090287/1250000000), (9090593429/5000000000), (-625000000/973992153), 4⟩],
   [⟨4, (61/210), (7/24), 0, (265683429/10000000000), (9090593429/5000000000), (-2500000000/6817945071), 3⟩],
   (-43984671781408685219301745758363/38021349570043157500000000000000)⟩

theorem checked0 : input0.check 16 strip244Cell0 strip244Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (61/210), (7/24), 0, (265683429/10000000000), (9090593429/5000000000), (-2500000000/6817945071), 3⟩],
   [⟨4, (61/210), (7/24), (1/8), (748012863/5000000000), (9090593429/5000000000), (-2031250000/6817945071), 2⟩],
   (-14601924054000000/15208539828017263)⟩

theorem checked1 : input1.check 16 strip244Cell1 strip244Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (61/210), (7/24), (1/8), (748012863/5000000000), (9090593429/5000000000), (-2031250000/6817945071), 2⟩],
   [⟨4, (61/210), (7/24), (3/16), (424215677/2000000000), (9090593429/5000000000), (-1796875000/6817945071), 2⟩],
   (-52685490030609375/60834159312069052)⟩

theorem checked2 : input2.check 16 strip244Cell2 strip244Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (61/210), (7/24), (-13/16), (-784125219/1000000000), (9090593429/5000000000), (-1796875000/6817945071), 2⟩],
   [⟨5, (61/210), (7/24), (-3/4), (-1799827447/2500000000), (9090593429/5000000000), (-1562500000/6817945071), 2⟩],
   (-3537687917390625/4679550716313004)⟩

theorem checked3 : input3.check 16 strip244Cell3 strip244Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (61/210), (7/24), (-3/4), (-1799827447/2500000000), (9090593429/5000000000), (-1562500000/6817945071), 2⟩],
   [⟨5, (61/210), (7/24), (-1/2), (-2294072689/5000000000), (9090593429/5000000000), (-625000000/6817945071), 2⟩],
   (-1177180691336780057036307/1738118837487687200000000)⟩

theorem checked4 : input4.check 16 strip244Cell4 strip244Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip244Box0.domain 16)
  | 0 => some ⟨strip244Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip244Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip244Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip244Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip244Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip244Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip244
