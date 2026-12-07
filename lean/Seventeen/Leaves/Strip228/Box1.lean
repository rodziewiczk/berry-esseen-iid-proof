module

public import Seventeen.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip228

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (19/70), (457/1680), (-3/4), (-1744238091/2500000000), (4586976511/2500000000), (-3931250000000000000000/19265301344077950389151), 2⟩],
   [⟨5, (19/70), (457/1680), (-11/16), (-632217451/1000000000), (4586976511/2500000000), (-3275000000000000000000/19265301344077950389151), 2⟩],
   (-1099883378202818767143459237890147349/1810603982639886027687500000000000000)⟩

theorem checked6 : input6.check 17 strip228Cell6 strip228Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (457/1680), (229/840), (-3/4), (-349206521/500000000), (4590114611/2500000000), (-265625000000000000000/1268321142322365383637), 2⟩],
   [⟨5, (457/1680), (229/840), (-11/16), (-316560803/500000000), (4590114611/2500000000), (-4226562500000000000000/24098101704124942289103), 2⟩],
   (-305476173591720626005560677834035221/487476770057591376664062500000000000)⟩

theorem checked7 : input7.check 17 strip228Cell7 strip228Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (19/70), (229/840), (-11/16), (-6436605043/10000000000), (4590114611/2500000000), (-4226562500000000000000/24098101704124942289103), 2⟩],
   [⟨5, (19/70), (229/840), (-5/8), (-1155805757/2000000000), (4590114611/2500000000), (-3406250000000000000000/24098101704124942289103), 2⟩],
   (-208803401146484375/432718044510007308)⟩

theorem checked8 : input8.check 17 strip228Cell8 strip228Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (19/70), (229/840), (-5/8), (-1155805757/2000000000), (4590114611/2500000000), (-3406250000000000000000/24098101704124942289103), 2⟩],
   [⟨5, (19/70), (229/840), (-1/2), (-556889481/1250000000), (4590114611/2500000000), (-1765625000000000000000/24098101704124942289103), 2⟩],
   (-25068636250000000/108179511127501827)⟩

theorem checked9 : input9.check 17 strip228Cell9 strip228Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨5, (19/70), (229/840), (-1/2), (-556889481/1250000000), (4590114611/2500000000), (-1765625000000000000000/24098101704124942289103), 2⟩],
   [⟨5, (19/70), (229/840), (-1/4), (-896792251/5000000000), (4590114611/2500000000), (2425000000000000000000/38556962735267780913417), 2⟩],
   (17454062500/56698821651)⟩

theorem checked10 : input10.check 17 strip228Cell10 strip228Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (19/70), (229/840), (-1/4), (-896792251/5000000000), (4590114611/2500000000), (2425000000000000000000/38556962735267780913417), 2⟩],
   [⟨5, (19/70), (229/840), 0, (421689899/5000000000), (4590114611/2500000000), (7675000000000000000000/38556962735267780913417), 2⟩],
   (2545220161087753331/7181850742460000000)⟩

theorem checked11 : input11.check 17 strip228Cell11 strip228Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip228Box1.domain 17)
  | 6 => some ⟨strip228Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip228Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip228Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip228Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip228Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip228Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip228Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip228
