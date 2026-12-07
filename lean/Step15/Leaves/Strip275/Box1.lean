module

public import Step15.CountPlacement.Strip275

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip275

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (55/168), (23/70), (-1/2), (-244538313/500000000), (18191161793/10000000000), (-30000000000000000000000/127338132519440695732873), 2⟩],
   [⟨5, (55/168), (23/70), (-3/8), (-908994743/2500000000), (18191161793/10000000000), (-21250000000000000000000/127338132519440695732873), 2⟩],
   (-2175733990996053324441697576473010413/4427198406231794617187500000000000000)⟩

theorem checked7 : input7.check 15 strip275Cell7 strip275Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (55/168), (23/70), (-3/8), (-908994743/2500000000), (18191161793/10000000000), (-21250000000000000000000/127338132519440695732873), 2⟩],
   [⟨5, (55/168), (23/70), (-1/4), (-2366725943/10000000000), (18191161793/10000000000), (-12500000000000000000000/127338132519440695732873), 2⟩],
   (-157811385375000000/566681395997669711)⟩

theorem checked8 : input8.check 15 strip275Cell8 strip275Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (55/168), (23/70), (-1/4), (-2366725943/10000000000), (18191161793/10000000000), (-12500000000000000000000/127338132519440695732873), 2⟩],
   [⟨5, (55/168), (23/70), 0, (47864623/2500000000), (18191161793/10000000000), (78125000000000000000/1989658321040382151887), 2⟩],
   (125669250000/729108945037)⟩

theorem checked9 : input9.check 15 strip275Cell9 strip275Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (55/168), (23/70), 0, (47864623/2500000000), (18191161793/10000000000), (78125000000000000000/1989658321040382151887), 2⟩],
   [⟨5, (55/168), (23/70), (1/8), (1467883103/10000000000), (18191161793/10000000000), (214843750000000000000/1989658321040382151887), 2⟩],
   (341442020957016569877/911386181296250000000)⟩

theorem checked10 : input10.check 15 strip275Cell10 strip275Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip275Box1.domain 15)
  | 7 => some ⟨strip275Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip275Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip275Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip275Cell10, input10.certify checked10⟩
  | _ => none

theorem covers1 : strip275Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip275
