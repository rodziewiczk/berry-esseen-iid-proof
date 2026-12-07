module

public import Seventeen.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip231

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (11/40), (29/105), (-1/2), (-2104199167/5000000000), (9217453621/5000000000), (-1004000000000000000000/1548532208180456173059), 3⟩],
   [⟨4, (11/40), (29/105), 0, (357252203/10000000000), (9217453621/5000000000), (-584000000000000000000/1548532208180456173059), 3⟩],
   (-22918529111342304902803282113160200471/18019442699542443176875000000000000000)⟩

theorem checked0 : input0.check 17 strip231Cell0 strip231Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (11/40), (29/105), 0, (357252203/10000000000), (9217453621/5000000000), (-584000000000000000000/1548532208180456173059), 3⟩],
   [⟨4, (11/40), (29/105), (1/8), (316499331/2000000000), (9217453621/5000000000), (-479000000000000000000/1548532208180456173059), 2⟩],
   (-2768911637812500000/2621009847206173553)⟩

theorem checked1 : input1.check 17 strip231Cell1 strip231Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (11/40), (29/105), (1/8), (316499331/2000000000), (9217453621/5000000000), (-479000000000000000000/1548532208180456173059), 2⟩],
   [⟨4, (11/40), (29/105), (3/16), (441035651/2000000000), (9217453621/5000000000), (-426500000000000000000/1548532208180456173059), 2⟩],
   (-2128864612851562500/2217777563020608391)⟩

theorem checked2 : input2.check 17 strip231Cell2 strip231Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (11/40), (29/105), (-13/16), (-7763980091/10000000000), (9217453621/5000000000), (-426500000000000000000/1548532208180456173059), 2⟩],
   [⟨5, (11/40), (29/105), (-3/4), (-3563333457/5000000000), (9217453621/5000000000), (-34000000000000000000/140775655289132379369), 2⟩],
   (-24379012631894531250/28831108319267909083)⟩

theorem checked3 : input3.check 17 strip231Cell3 strip231Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (11/40), (29/105), (-3/4), (-3563333457/5000000000), (9217453621/5000000000), (-34000000000000000000/140775655289132379369), 2⟩],
   [⟨5, (11/40), (29/105), (-1/2), (-283256599/625000000), (9217453621/5000000000), (-4000000000000000000/37769078248303809099), 2⟩],
   (-194196430716442168569/278091230472803560000)⟩

theorem checked4 : input4.check 17 strip231Cell4 strip231Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip231Box0.domain 17)
  | 0 => some ⟨strip231Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip231Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip231Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip231Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip231Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip231Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip231
