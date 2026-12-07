module

public import Step16.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip251

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (251/840), (3/10), (-5/8), (-239921863/400000000), (916515139/500000000), (-531250000/2291287847), 2⟩],
   [⟨5, (251/840), (3/10), (-1/2), (-1181409731/2500000000), (916515139/500000000), (-375000000/2291287847), 2⟩],
   (-3739339962342270134501457164544560111/7221783724017628619218750000000000000)⟩

theorem checked8 : input8.check 16 strip251Cell8 strip251Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (251/840), (3/10), (-1/2), (-1181409731/2500000000), (916515139/500000000), (-375000000/2291287847), 2⟩],
   [⟨5, (251/840), (3/10), (-3/8), (-343895631/1000000000), (916515139/500000000), (-218750000/2291287847), 2⟩],
   (-23098552861000000000/79833536440049421827)⟩

theorem checked9 : input9.check 16 strip251Cell9 strip251Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (251/840), (3/10), (-3/8), (-343895631/1000000000), (916515139/500000000), (-218750000/2291287847), 2⟩],
   [⟨5, (251/840), (3/10), (-1/4), (-2143872803/10000000000), (916515139/500000000), (-62500000/2291287847), 2⟩],
   (-50881561430375000000/878168900840543640097)⟩

theorem checked10 : input10.check 16 strip251Cell10 strip251Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (251/840), (3/10), (-1/4), (-2143872803/10000000000), (916515139/500000000), (-62500000/2291287847), 2⟩],
   [⟨5, (251/840), (3/10), 0, (55871153/1250000000), (916515139/500000000), (400000000000000000000/3666060556000916515139), 2⟩],
   (601188096124664514081/1691781404325597500000)⟩

theorem checked11 : input11.check 16 strip251Cell11 strip251Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip251Box1.domain 16)
  | 8 => some ⟨strip251Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip251Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip251Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip251Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip251Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip251
