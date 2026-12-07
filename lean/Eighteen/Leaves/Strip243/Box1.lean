module

public import Eighteen.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip243

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (81/280), (61/210), (-1/2), (-947051401/2000000000), (4815207627/2500000000), (-1000000000000000000000/2643643402575019614021), 3⟩],
   [⟨5, (81/280), (61/210), 0, (79211663/5000000000), (4815207627/2500000000), (-16000000000000000000000/134825813531326000315071), 2⟩],
   (-9009136190864718126207013690993847/22166977873401815625000000000000000)⟩

theorem checked4 : input4.check 18 strip243Cell4 strip243Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (81/280), (61/210), 0, (79211663/5000000000), (4815207627/2500000000), (-16000000000000000000000/134825813531326000315071), 2⟩],
   [⟨5, (81/280), (61/210), (1/4), (2680122627/10000000000), (4815207627/2500000000), (2343750000000000000/210665333689150412303), 2⟩],
   (2234120000000/24362836846389)⟩

theorem checked5 : input5.check 18 strip243Cell5 strip243Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨5, (81/280), (61/210), (1/4), (2680122627/10000000000), (4815207627/2500000000), (2343750000000000000/210665333689150412303), 2⟩],
   [⟨5, (81/280), (61/210), (1/2), (5198188183/10000000000), (4815207627/2500000000), (29687500000000000000/210665333689150412303), 2⟩],
   (18447135938525329/57459520864125000)⟩

theorem checked6 : input6.check 18 strip243Cell6 strip243Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip243Box1.domain 18)
  | 4 => some ⟨strip243Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip243Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip243Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip243Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip243
