module

public import Step15.CountPlacement.Strip311

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip311

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (311/840), (13/35), (-1/2), (-599095999/1250000000), (18713740451/10000000000), (-75000000000000000000000/130996183144386433247143), 3⟩],
   [⟨5, (311/840), (89/240), 0, 0, (18707590929/10000000000), (-1875000000000000000000/6235863642080318139283), 2⟩, ⟨5, (89/240), (13/35), 0, 0, (18713740451/10000000000), (-40000000000000000000000/130996183144386433247143), 2⟩],
   (-3456694141519257897915573344881286309/3934413578099584373950000000000000000)⟩

theorem checked0 : input0.check 15 strip311Cell0 strip311Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨5, (311/840), (89/240), 0, 0, (18707590929/10000000000), (-1875000000000000000000/6235863642080318139283), 2⟩, ⟨5, (89/240), (13/35), 0, 0, (18713740451/10000000000), (-40000000000000000000000/130996183144386433247143), 2⟩],
   [⟨5, (311/840), (13/35), (1/2), (5040989029/10000000000), (18713740451/10000000000), (-5000000000000000000000/130996183144386433247143), 2⟩],
   (-364189346930143539810733/605294396630705288300000)⟩

theorem checked1 : input1.check 15 strip311Cell1 strip311Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip311Box0.domain 15)
  | 0 => some ⟨strip311Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip311Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip311Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip311
