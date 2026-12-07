module

public import Eighteen.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip231

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (11/40), (29/105), 0, (38070187/1000000000), (3793872611/2000000000), (25000000000000000000/1659819267562734035373), 2⟩],
   [⟨5, (11/40), (29/105), (1/2), (2707140367/5000000000), (3793872611/2000000000), (462500000000000000000/1659819267562734035373), 3⟩],
   (79790000000/64744570223)⟩

theorem checked9 : input9.check 18 strip231Cell9 strip231Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨6, (11/40), (29/105), (-1/2), (-3410450381/10000000000), (3793872611/2000000000), (462500000000000000000/1659819267562734035373), 3⟩],
   [⟨6, (11/40), (29/105), 0, (1135120819/5000000000), (3793872611/2000000000), (300000000000000000000/553273089187578011791), 4⟩],
   (107727921850563441/80930712778750000)⟩

theorem checked10 : input10.check 18 strip231Cell10 strip231Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip231Box2.domain 18)
  | 9 => some ⟨strip231Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip231Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip231Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip231
