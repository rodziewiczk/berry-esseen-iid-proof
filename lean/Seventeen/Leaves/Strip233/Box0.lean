module

public import Seventeen.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip233

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (233/840), (39/140), (-1/2), (-260533401/625000000), (3696744293/2000000000), (-43250000000000000000000/64693025120111721020611), 4⟩],
   [⟨4, (233/840), (39/140), 0, (37503039/1000000000), (3696744293/2000000000), (-25750000000000000000000/64693025120111721020611), 3⟩],
   (-767248756187427665581113436708427666873/571720921241934772176950000000000000000)⟩

theorem checked0 : input0.check 17 strip233Cell0 strip233Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (233/840), (39/140), 0, (37503039/1000000000), (3696744293/2000000000), (-25750000000000000000000/64693025120111721020611), 3⟩],
   [⟨4, (233/840), (39/140), (1/8), (1598088747/10000000000), (3696744293/2000000000), (-1125000000000000000000/3404896058953248474769), 2⟩],
   (-12774064252180000000000/11434418424838695443539)⟩

theorem checked1 : input1.check 17 strip233Cell1 strip233Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨4, (233/840), (39/140), (1/8), (1598088747/10000000000), (3696744293/2000000000), (-1125000000000000000000/3404896058953248474769), 2⟩],
   [⟨4, (233/840), (39/140), (3/16), (222029527/1000000000), (3696744293/2000000000), (-19187500000000000000000/64693025120111721020611), 2⟩],
   (-11728385681930312500000/11434418424838695443539)⟩

theorem checked2 : input2.check 17 strip233Cell2 strip233Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (233/840), (39/140), (-13/16), (-3887653327/5000000000), (3696744293/2000000000), (-19187500000000000000000/64693025120111721020611), 2⟩],
   [⟨5, (233/840), (39/140), (-3/4), (-3572792199/5000000000), (3696744293/2000000000), (-17000000000000000000000/64693025120111721020611), 2⟩],
   (-454620933675781250000/497148627166899801893)⟩

theorem checked3 : input3.check 17 strip233Cell3 strip233Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (233/840), (39/140), (-3/4), (-3572792199/5000000000), (3696744293/2000000000), (-17000000000000000000000/64693025120111721020611), 2⟩],
   [⟨5, (233/840), (39/140), (-1/2), (-4577400921/10000000000), (3696744293/2000000000), (-750000000000000000000/5881184101828338274601), 2⟩],
   (-15823174063048909478640243/22868836849677390887078000)⟩

theorem checked4 : input4.check 17 strip233Cell4 strip233Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip233Box0.domain 17)
  | 0 => some ⟨strip233Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip233Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip233Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip233Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip233Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip233Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip233
