module

public import Eighteen.CountPlacement.Strip252

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip252

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (3/10), (253/840), 0, (89374317/10000000000), (9732093709/5000000000), (-29500000000000000000000/136249311920509715763843), 2⟩],
   [⟨5, (3/10), (253/840), (1/8), (1337813401/10000000000), (9732093709/5000000000), (-20750000000000000000000/136249311920509715763843), 2⟩],
   (-152261617694028470290459696756788547/289628129049691945600000000000000000)⟩

theorem checked6 : input6.check 18 strip252Cell6 strip252Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (3/10), (101/336), (1/8), (1452201347/10000000000), (19453224249/10000000000), (-20000000000000000000000/136172569729027775659191), 2⟩],
   [⟨5, (3/10), (101/336), (3/16), (130134299/625000000), (19453224249/10000000000), (-15625000000000000000000/136172569729027775659191), 2⟩],
   (-517747656500000000/1265068189882284459)⟩

theorem checked7 : input7.check 18 strip252Cell7 strip252Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (101/336), (253/840), (1/8), (181250693/1250000000), (9732093709/5000000000), (-20750000000000000000000/136249311920509715763843), 2⟩],
   [⟨5, (101/336), (253/840), (3/16), (2079864711/10000000000), (9732093709/5000000000), (-16375000000000000000000/136249311920509715763843), 2⟩],
   (-1450815124500000000/3383033288875215713)⟩

theorem checked8 : input8.check 18 strip252Cell8 strip252Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(15/16),
   [0, (14893/8192)],
   [⟨5, (3/10), (253/840), (3/16), (245868713/1250000000), (9732093709/5000000000), (-16375000000000000000000/136249311920509715763843), 2⟩],
   [⟨5, (3/10), (253/840), (1/4), (2598518411/10000000000), (9732093709/5000000000), (-4000000000000000000000/45416437306836571921281), 2⟩],
   (-183392016738281250/633561532296201131)⟩

theorem checked9 : input9.check 18 strip252Cell9 strip252Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨5, (3/10), (253/840), (1/4), (2598518411/10000000000), (9732093709/5000000000), (-4000000000000000000000/45416437306836571921281), 2⟩],
   [⟨5, (3/10), (253/840), (1/2), (5136168391/10000000000), (9732093709/5000000000), (1562500000000000000/38707190894954634899), 2⟩],
   (9973750000/48117044787)⟩

theorem checked10 : input10.check 18 strip252Cell10 strip252Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (3/10), (253/840), (-1/2), (-4468741733/10000000000), (9732093709/5000000000), (1562500000000000000/38707190894954634899), 2⟩],
   [⟨6, (3/10), (253/840), 0, (90747247/1000000000), (9732093709/5000000000), (126562500000000000000/425779099844500983889), 3⟩],
   (406316992651797223/1283121194320000000)⟩

theorem checked11 : input11.check 18 strip252Cell11 strip252Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip252Box1.domain 18)
  | 6 => some ⟨strip252Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip252Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip252Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip252Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip252Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip252Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip252Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip252
