module

public import Step15.CountPlacement.Strip289

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip289

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (289/840), (193/560), 0, 0, (18406418371/10000000000), (-11875000000000000000000/128844928580341401938363), 2⟩, ⟨5, (193/560), (29/84), 0, 0, (18413938451/10000000000), (-12500000000000000000000/128897569132023510698887), 2⟩],
   [⟨5, (289/840), (29/84), (1/2), (2517788379/5000000000), (18413938451/10000000000), (2441406250000000000/13986281375777742549), 2⟩],
   (25133850000000/39814500845279)⟩

theorem checked16 : input16.check 15 strip289Cell16 strip289Box3.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (289/840), (29/84), (-1/2), (-132486843/312500000), (18413938451/10000000000), (2441406250000000000/13986281375777742549), 2⟩],
   [⟨6, (289/840), (29/84), 0, (1271188361/10000000000), (18413938451/10000000000), (56152343750000000000/125876532381999682941), 3⟩],
   (488035883758234124313/472797197537688125000)⟩

theorem checked17 : input17.check 15 strip289Cell17 strip289Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip289Box3.domain 15)
  | 16 => some ⟨strip289Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip289Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip289Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip289
