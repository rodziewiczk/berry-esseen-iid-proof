module

public import Step15.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip237

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (17/60), (-1/2), (-4616887149/10000000000), (4363078997/2500000000), (-7500000000000000000000/17452315985603729308477), 3⟩],
   [⟨4, (79/280), (17/60), 0, (117996277/5000000000), (4363078997/2500000000), (-2500000000000000000000/17452315985603729308477), 2⟩],
   (-43680712054228682701010640155119147/95469520768212623812500000000000000)⟩

theorem checked8 : input8.check 15 strip237Cell8 strip237Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (79/280), (17/60), 0, (117996277/5000000000), (4363078997/2500000000), (-2500000000000000000000/17452315985603729308477), 2⟩],
   [⟨4, (79/280), (17/60), (1/4), (2759976479/10000000000), (4363078997/2500000000), 0, 2⟩],
   (35350000000/904585454949)⟩

theorem checked9 : input9.check 15 strip237Cell9 strip237Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨4, (79/280), (17/60), (1/4), (2759976479/10000000000), (4363078997/2500000000), 0, 2⟩],
   [⟨4, (79/280), (17/60), (1/2), (13209901/25000000), (4363078997/2500000000), (19531250000000000000/136346218667822022057), 2⟩],
   (73424110823158599/188455303114375000)⟩

theorem checked10 : input10.check 15 strip237Cell10 strip237Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip237Box2.domain 15)
  | 8 => some ⟨strip237Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip237Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip237Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip237Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip237
