module

public import Step16.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip280

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (1/3), (281/840), (-1/2), (-121409231/250000000), (4718237281/2500000000), (-279687500/619268643), 3⟩],
   [⟨5, (1/3), (187/560), 0, 0, (18864581867/10000000000), (-3000000000/16506509131), 2⟩, ⟨5, (187/560), (281/840), 0, 0, (4718237281/2500000000), (-115625000/619268643), 2⟩],
   (-613578263949170362178340570116872797/1049459774148976360000000000000000000)⟩

theorem checked1 : input1.check 16 strip280Cell1 strip280Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (1/3), (187/560), 0, 0, (18864581867/10000000000), (-3000000000/16506509131), 2⟩, ⟨5, (187/560), (281/840), 0, 0, (4718237281/2500000000), (-115625000/619268643), 2⟩],
   [⟨5, (1/3), (281/840), (1/8), (614768299/5000000000), (4718237281/2500000000), (-74609375/619268643), 2⟩],
   (-9603358481250000/26236494353724409)⟩

theorem checked2 : input2.check 16 strip280Cell2 strip280Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (1/3), (281/840), (1/8), (614768299/5000000000), (4718237281/2500000000), (-74609375/619268643), 2⟩],
   [⟨5, (1/3), (281/840), (3/16), (23272773/125000000), (4718237281/2500000000), (-108203125/1238537286), 2⟩],
   (-54336614441484375/209891954829795272)⟩

theorem checked3 : input3.check 16 strip280Cell3 strip280Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(59/64),
   [(-1/4), (2763/2048)],
   [⟨5, (1/3), (281/840), (3/16), (23272773/125000000), (4718237281/2500000000), (-108203125/1238537286), 2⟩],
   [⟨5, (1/3), (281/840), (1/4), (2495938861/10000000000), (4718237281/2500000000), (-33593750/619268643), 2⟩],
   (-31157324643515625/209891954829795272)⟩

theorem checked4 : input4.check 16 strip280Cell4 strip280Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨5, (1/3), (281/840), (1/4), (2495938861/10000000000), (4718237281/2500000000), (-33593750/619268643), 2⟩],
   [⟨5, (1/3), (281/840), (1/2), (5036848523/10000000000), (4718237281/2500000000), (31000000000000000000000/396331931604099082982901), 2⟩],
   (1496062500/4714045207)⟩

theorem checked5 : input5.check 16 strip280Cell5 strip280Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (1/3), (281/840), (-1/2), (-1126314039/2500000000), (4718237281/2500000000), (31000000000000000000000/396331931604099082982901), 2⟩],
   [⟨6, (1/3), (281/840), 0, (451455463/5000000000), (4718237281/2500000000), (136000000000000000000000/396331931604099082982901), 3⟩],
   (315921474594274419/942809041400000000)⟩

theorem checked6 : input6.check 16 strip280Cell6 strip280Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip280Box1.domain 16)
  | 1 => some ⟨strip280Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip280Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip280Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip280Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip280Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip280Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip280Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip280
