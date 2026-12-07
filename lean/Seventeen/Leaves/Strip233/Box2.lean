module

public import Seventeen.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip233

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (233/840), (39/140), (-1/2), (-4577400921/10000000000), (3696744293/2000000000), (-750000000000000000000/5881184101828338274601), 2⟩],
   [⟨5, (233/840), (39/140), 0, (161103871/2500000000), (3696744293/2000000000), (9250000000000000000000/64693025134558281073557), 2⟩],
   (3813962000000/6030430726787)⟩

theorem checked8 : input8.check 17 strip233Cell8 strip233Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (233/840), (39/140), 0, (161103871/2500000000), (3696744293/2000000000), (9250000000000000000000/64693025134558281073557), 2⟩],
   [⟨5, (233/840), (39/140), (1/2), (5662136577/10000000000), (3696744293/2000000000), (26750000000000000000000/64693025134558281073557), 3⟩],
   (2754746849158741521/1884509602120937500)⟩

theorem checked9 : input9.check 17 strip233Cell9 strip233Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip233Box2.domain 17)
  | 8 => some ⟨strip233Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip233Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip233Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip233
