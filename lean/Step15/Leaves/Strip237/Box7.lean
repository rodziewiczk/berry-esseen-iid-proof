module

public import Step15.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip237

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input42 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨5, (79/280), (17/60), (-3/4), (-3404041219/5000000000), (4363078997/2500000000), 0, 2⟩],
   [⟨5, (79/280), (17/60), (-1/2), (-972272669/2500000000), (4363078997/2500000000), (19531250000000000000/136346218667822022057), 2⟩],
   (176750000000/301528484983)⟩

theorem checked42 : input42.check 15 strip237Cell42 strip237Box7.domain := by decide +kernel

def input43 : CountLeafInput :=
  ⟨(43/64),
   [(7/4)],
   [⟨5, (79/280), (17/60), (-1/2), (-972272669/2500000000), (4363078997/2500000000), (19531250000000000000/136346218667822022057), 2⟩],
   [⟨5, (79/280), (17/60), 0, (213511949/1250000000), (4363078997/2500000000), (19531250000000000000/45448739555940674019), 3⟩],
   (60354587390984061/37691060622875000)⟩

theorem checked43 : input43.check 15 strip237Cell43 strip237Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip237Box7.domain 15)
  | 42 => some ⟨strip237Cell42, input42.certify checked42⟩
  | 43 => some ⟨strip237Cell43, input43.certify checked43⟩
  | _ => none

theorem covers7 : strip237Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip237
