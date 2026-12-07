module

public import Eighteen.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip228

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨5, (19/70), (229/840), (-1/2), (-4637365683/10000000000), (9446377937/5000000000), (-31250000000000000000/145010187609757651251), 2⟩],
   [⟨5, (19/70), (229/840), (-3/8), (-1687874983/5000000000), (9446377937/5000000000), (-1234375000000000000000/8265580693756186121307), 2⟩],
   (-25251432818021388835405046509205249/48221174089226480000000000000000000)⟩

theorem checked3 : input3.check 18 strip228Cell3 strip228Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨5, (19/70), (229/840), (-3/8), (-1687874983/5000000000), (9446377937/5000000000), (-1234375000000000000000/8265580693756186121307), 2⟩],
   [⟨5, (19/70), (229/840), (-5/16), (-1369952819/5000000000), (9446377937/5000000000), (-320312500000000000000/2755193564585395373769), 2⟩],
   (-4347314060546875/10849764170075958)⟩

theorem checked4 : input4.check 18 strip228Cell4 strip228Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (19/70), (229/840), (-5/16), (-1369952819/5000000000), (9446377937/5000000000), (-320312500000000000000/2755193564585395373769), 2⟩],
   [⟨5, (19/70), (229/840), (-1/4), (-1050805693/5000000000), (9446377937/5000000000), (-687500000000000000000/8265580693756186121307), 2⟩],
   (-52452630859375/190346739825894)⟩

theorem checked5 : input5.check 18 strip228Cell5 strip228Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (19/70), (229/840), (-1/4), (-1050805693/5000000000), (9446377937/5000000000), (-687500000000000000000/8265580693756186121307), 2⟩],
   [⟨5, (19/70), (229/840), 0, (115469417/2500000000), (9446377937/5000000000), (16250000000000000000/330623227824571585519), 2⟩],
   (279265000000/1077277611369)⟩

theorem checked6 : input6.check 18 strip228Cell6 strip228Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (19/70), (229/840), 0, (115469417/2500000000), (9446377937/5000000000), (16250000000000000000/330623227824571585519), 2⟩],
   [⟨5, (19/70), (229/840), (1/8), (1739528851/10000000000), (9446377937/5000000000), (38125000000000000000/330623227824571585519), 2⟩],
   (955759239334406493/2872740296984000000)⟩

theorem checked7 : input7.check 18 strip228Cell7 strip228Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip228Box1.domain 18)
  | 3 => some ⟨strip228Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip228Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip228Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip228Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip228Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip228Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip228
