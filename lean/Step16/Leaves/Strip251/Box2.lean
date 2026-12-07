module

public import Step16.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip251

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (251/840), (3/10), (-1/2), (-1181409731/2500000000), (916515139/500000000), (-375000000/2291287847), 2⟩],
   [⟨5, (251/840), (3/10), 0, (55871153/1250000000), (916515139/500000000), (400000000000000000000/3666060556000916515139), 2⟩],
   (308308560000000/676712561730239)⟩

theorem checked12 : input12.check 16 strip251Cell12 strip251Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (251/840), (3/10), 0, (55871153/1250000000), (916515139/500000000), (400000000000000000000/3666060556000916515139), 2⟩],
   [⟨5, (251/840), (3/10), (1/4), (2997091049/10000000000), (916515139/500000000), (900000000000000000000/3666060556000916515139), 3⟩],
   (660182460000000/676712561730239)⟩

theorem checked13 : input13.check 16 strip251Cell13 strip251Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(51/64),
   [0],
   [⟨5, (251/840), (3/10), (1/4), (2997091049/10000000000), (916515139/500000000), (900000000000000000000/3666060556000916515139), 3⟩],
   [⟨5, (251/840), (3/10), (1/2), (1365842711/2500000000), (916515139/500000000), (1400000000000000000000/3666060556000916515139), 3⟩],
   (59156526012037981821/42294535108139937500)⟩

theorem checked14 : input14.check 16 strip251Cell14 strip251Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip251Box2.domain 16)
  | 12 => some ⟨strip251Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip251Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip251Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip251Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip251
