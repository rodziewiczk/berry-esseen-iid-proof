module

public import Step15.CountPlacement.Strip407

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip407

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (407/840), (17/35), (-1/2), (-2494389683/5000000000), (1935701107/1000000000), (-55000000000000000000000/135499077487341902927383), 3⟩],
   [⟨7, (407/840), (163/336), 0, 0, (19356338391/10000000000), (-19375000000000000000000/135494368706443617764369), 2⟩, ⟨7, (163/336), (17/35), 0, 0, (1935701107/1000000000), (-20000000000000000000000/135499077487341902927383), 2⟩],
   (-124366052793915022356618450133498594803/294656607341665273390400000000000000000)⟩

theorem checked0 : input0.check 15 strip407Cell0 strip407Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (407/840), (163/336), 0, 0, (19356338391/10000000000), (-19375000000000000000000/135494368706443617764369), 2⟩, ⟨7, (163/336), (17/35), 0, 0, (1935701107/1000000000), (-20000000000000000000000/135499077487341902927383), 2⟩],
   [⟨7, (407/840), (17/35), (1/2), (5045787021/10000000000), (1935701107/1000000000), (9765625000000000000/88215545256827976603), 2⟩],
   (326740050000000/880732803569531)⟩

theorem checked1 : input1.check 15 strip407Cell1 strip407Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (407/840), (17/35), (-1/2), (-463187769/1000000000), (1935701107/1000000000), (9765625000000000000/88215545256827976603), 2⟩],
   [⟨8, (407/840), (17/35), 0, (324454031/5000000000), (1935701107/1000000000), (97656250000000000000/264646635770483929809), 3⟩],
   (86909089895029973907/200166546265802500000)⟩

theorem checked2 : input2.check 15 strip407Cell2 strip407Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip407Box0.domain 15)
  | 0 => some ⟨strip407Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip407Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip407Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip407Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip407
