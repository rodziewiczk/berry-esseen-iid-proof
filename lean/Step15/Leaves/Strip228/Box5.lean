module

public import Step15.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip228

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input57 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (19/70), (510263653797923/1875000000000000), (-25/32), (-6726833697/10000000000), (17237173529/10000000000), (10675060126298125000/134665418208435705423), 2⟩],
   [⟨5, (19/70), (510263653797923/1875000000000000), (-3/4), (-6340431853/10000000000), (17237173529/10000000000), (13116466376298125000/134665418208435705423), 2⟩],
   (436351562500/1077277611369)⟩

theorem checked57 : input57.check 15 strip228Cell57 strip228Box5.domain := by decide +kernel

def input58 : CountLeafInput :=
  ⟨(5/8),
   [(5/4)],
   [⟨5, (19/70), (229/840), (-3/4), (-100624729/156250000), (17246647609/10000000000), (7812500000000000000/83837870330872361011), 2⟩],
   [⟨5, (19/70), (229/840), (-1/2), (-1691609949/5000000000), (17246647609/10000000000), (179687500000000000000/754540832977851249099), 3⟩],
   (349081250000/359092537123)⟩

theorem checked58 : input58.check 15 strip228Cell58 strip228Box5.domain := by decide +kernel

def input59 : CountLeafInput :=
  ⟨(5/8),
   [(3/2)],
   [⟨5, (19/70), (229/840), (-1/2), (-1691609949/5000000000), (17246647609/10000000000), (179687500000000000000/754540832977851249099), 3⟩],
   [⟨5, (19/70), (229/840), 0, (1175467173/5000000000), (17246647609/10000000000), (132812500000000000000/251513610992617083033), 4⟩],
   (73571385415171959/44886567140375000)⟩

theorem checked59 : input59.check 15 strip228Cell59 strip228Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip228Box5.domain 15)
  | 57 => some ⟨strip228Cell57, input57.certify checked57⟩
  | 58 => some ⟨strip228Cell58, input58.certify checked58⟩
  | 59 => some ⟨strip228Cell59, input59.certify checked59⟩
  | _ => none

theorem covers5 : strip228Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip228
