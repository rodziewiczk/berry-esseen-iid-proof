module

public import Step15.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip237

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (79/280), (17/60), (-3/4), (-3426059627/5000000000), (4363078997/2500000000), (-10000000000000000000000/17452315985603729308477), 3⟩],
   [⟨4, (79/280), (17/60), (-1/2), (-4616887149/10000000000), (4363078997/2500000000), (-7500000000000000000000/17452315985603729308477), 3⟩],
   (-500910662412180241565919650527303233/387243640049062968500000000000000000)⟩

theorem checked4 : input4.check 15 strip237Cell4 strip237Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (79/280), (17/60), (-1/2), (-4616887149/10000000000), (4363078997/2500000000), (-7500000000000000000000/17452315985603729308477), 3⟩],
   [⟨4, (79/280), (17/60), (-3/8), (-860917219/2500000000), (4363078997/2500000000), (-6250000000000000000000/17452315985603729308477), 3⟩],
   (-49440881250000000/45558075299889761)⟩

theorem checked5 : input5.check 15 strip237Cell5 strip237Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (17/60), (-3/8), (-860917219/2500000000), (4363078997/2500000000), (-6250000000000000000000/17452315985603729308477), 3⟩],
   [⟨4, (79/280), (17/60), (-1/4), (-2239981737/10000000000), (4363078997/2500000000), (-5000000000000000000000/17452315985603729308477), 2⟩],
   (-688258139062500000/774487280098125937)⟩

theorem checked6 : input6.check 15 strip237Cell6 strip237Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (17/60), (-1/4), (-2239981737/10000000000), (4363078997/2500000000), (-5000000000000000000000/17452315985603729308477), 2⟩],
   [⟨4, (79/280), (17/60), 0, (117996277/5000000000), (4363078997/2500000000), (-2500000000000000000000/17452315985603729308477), 2⟩],
   (-599301331520479810629/885128320112143928000)⟩

theorem checked7 : input7.check 15 strip237Cell7 strip237Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip237Box1.domain 15)
  | 4 => some ⟨strip237Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip237Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip237Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip237Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip237Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip237
