module

public import Step16.CountPlacement.Strip291

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip291

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (97/280), (73/210), (-1/2), (-4751985331/10000000000), (3809714281/2000000000), (-55750000000/100004999871), 3⟩],
   [⟨5, (97/280), (583/1680), 0, 0, (2380117041/1250000000), (-29000000000/99964915701), 2⟩, ⟨5, (583/1680), (73/210), 0, 0, (3809714281/2000000000), (-29500000000/100004999871), 2⟩],
   (-2688248103358972923322134985172427687/3025115595474546839140625000000000000)⟩

theorem checked0 : input0.check 16 strip291Cell0 strip291Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (97/280), (583/1680), 0, 0, (2380117041/1250000000), (-29000000000/99964915701), 2⟩, ⟨5, (583/1680), (73/210), 0, 0, (3809714281/2000000000), (-29500000000/100004999871), 2⟩],
   [⟨5, (97/280), (73/210), (1/4), (2487182011/10000000000), (3809714281/2000000000), (-16375000000/100004999871), 2⟩],
   (-62812147852530085464/102982658569346275375)⟩

theorem checked1 : input1.check 16 strip291Cell1 strip291Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip291Box0.domain 16)
  | 0 => some ⟨strip291Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip291Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip291Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip291
