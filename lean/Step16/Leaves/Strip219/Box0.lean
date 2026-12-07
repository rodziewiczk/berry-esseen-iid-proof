module

public import Step16.CountPlacement.Strip219

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip219

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨4, (73/280), (11/42), (-3/4), (-6792317059/10000000000), (3517368631/2000000000), (-12343750000/23082731637), 3⟩],
   [⟨4, (73/280), (11/42), (-1/2), (-282426429/625000000), (3517368631/2000000000), (-9062500000/23082731637), 3⟩],
   (-444459096909559362157338520439468648757/352679404243377334672187500000000000000)⟩

theorem checked0 : input0.check 16 strip219Cell0 strip219Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨4, (73/280), (11/42), (-1/2), (-282426429/625000000), (3517368631/2000000000), (-9062500000/23082731637), 3⟩],
   [⟨4, (73/280), (11/42), (-3/8), (-3330669973/10000000000), (3517368631/2000000000), (-7421875000/23082731637), 3⟩],
   (-1191465706578000000000/1128574093578807470951)⟩

theorem checked1 : input1.check 16 strip219Cell1 strip219Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨4, (73/280), (11/42), (-3/8), (-3330669973/10000000000), (3517368631/2000000000), (-7421875000/23082731637), 3⟩],
   [⟨4, (73/280), (11/42), (-5/16), (-2725954871/10000000000), (3517368631/2000000000), (-6601562500/23082731637), 2⟩],
   (-3252887224342437500000/3385722280736422412853)⟩

theorem checked2 : input2.check 16 strip219Cell2 strip219Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (73/280), (11/42), (-5/16), (-2725954871/10000000000), (3517368631/2000000000), (-6601562500/23082731637), 2⟩],
   [⟨4, (73/280), (11/42), (-1/4), (-2115062941/10000000000), (3517368631/2000000000), (-5781250000/23082731637), 2⟩],
   (-2865120095896187500000/3385722280736422412853)⟩

theorem checked3 : input3.check 16 strip219Cell3 strip219Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨4, (73/280), (11/42), (-1/4), (-2115062941/10000000000), (3517368631/2000000000), (-5781250000/23082731637), 2⟩],
   [⟨4, (73/280), (11/42), 0, (375251543/10000000000), (3517368631/2000000000), (-2500000000/23082731637), 2⟩],
   (-2637689235859649360389/3665471029725037256250)⟩

theorem checked4 : input4.check 16 strip219Cell4 strip219Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip219Box0.domain 16)
  | 0 => some ⟨strip219Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip219Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip219Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip219Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip219Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip219Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip219
