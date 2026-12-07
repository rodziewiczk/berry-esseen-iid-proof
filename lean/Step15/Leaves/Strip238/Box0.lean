module

public import Step15.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip238

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (17/60), (239/840), (-3/4), (-6840571891/10000000000), (4368602587/2500000000), (-1425000000000000000000/2446417448264326163683), 3⟩],
   [⟨4, (17/60), (239/840), (-1/2), (-1153894429/2500000000), (4368602587/2500000000), (-1075000000000000000000/2446417448264326163683), 3⟩],
   (-144634250945547141872104384370564139279/108837451994680709371000000000000000000)⟩

theorem checked0 : input0.check 15 strip238Cell0 strip238Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [(5/4)],
   [⟨4, (17/60), (239/840), (-1/2), (-1153894429/2500000000), (4368602587/2500000000), (-1075000000000000000000/2446417448264326163683), 3⟩],
   [⟨4, (17/60), (239/840), (-1/4), (-1123235367/5000000000), (4368602587/2500000000), (-725000000000000000000/2446417448264326163683), 2⟩],
   (-2251143618750000000/2531103534760016497)⟩

theorem checked1 : input1.check 15 strip238Cell1 strip238Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (17/60), (239/840), (-1/4), (-1123235367/5000000000), (4368602587/2500000000), (-725000000000000000000/2446417448264326163683), 2⟩],
   [⟨4, (17/60), (239/840), 0, (224721723/10000000000), (4368602587/2500000000), (-375000000000000000000/2446417448264326163683), 2⟩],
   (-1176792829250151980835297/1741399231914891349936000)⟩

theorem checked2 : input2.check 15 strip238Cell2 strip238Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip238Box0.domain 15)
  | 0 => some ⟨strip238Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip238Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip238Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip238Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip238
