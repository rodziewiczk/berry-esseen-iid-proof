module

public import Step16.CountPlacement.Strip239

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip239

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (239/840), (2/7), (-1/2), (-2199167601/5000000000), (18070158059/10000000000), (-9375000000/15811388299), 3⟩],
   [⟨4, (239/840), (2/7), 0, (121329893/5000000000), (18070158059/10000000000), (-5000000000/15811388299), 2⟩],
   (-29527356020609891480408204921199937/29761471128868620880126953125000000)⟩

theorem checked4 : input4.check 16 strip239Cell4 strip239Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (239/840), (2/7), 0, (121329893/5000000000), (18070158059/10000000000), (-5000000000/15811388299), 2⟩],
   [⟨4, (239/840), (2/7), (1/8), (739112871/5000000000), (18070158059/10000000000), (-3906250000/15811388299), 2⟩],
   (-22797506553430000000/28281492692572242101)⟩

theorem checked5 : input5.check 16 strip239Cell5 strip239Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (239/840), (479/1680), (1/8), (394972743/2500000000), (18058844983/10000000000), (-4587500000/18961787229), 2⟩],
   [⟨4, (239/840), (479/1680), (3/16), (2207132143/10000000000), (18058844983/10000000000), (-3931250000/18961787229), 2⟩],
   (-954733626907357500000/1355105215596987453479)⟩

theorem checked6 : input6.check 16 strip239Cell6 strip239Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (479/1680), (2/7), (1/8), (197573881/1250000000), (18070158059/10000000000), (-3906250000/15811388299), 2⟩],
   [⟨4, (479/1680), (2/7), (3/16), (551932419/2500000000), (18070158059/10000000000), (-3359375000/15811388299), 2⟩],
   (-81634990890018125000/113268324303916532861)⟩

theorem checked7 : input7.check 16 strip239Cell7 strip239Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (239/840), (479/1680), (-13/16), (-768743651/1000000000), (18058844983/10000000000), (-3931250000/18961787229), 2⟩],
   [⟨5, (239/840), (479/1680), (-3/4), (-1756375211/2500000000), (18058844983/10000000000), (-3275000000/18961787229), 2⟩],
   (-382298395946883198391211589/542042086238794981391600000)⟩

theorem checked8 : input8.check 16 strip239Cell8 strip239Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (479/1680), (2/7), (-13/16), (-7693560073/10000000000), (18070158059/10000000000), (-3359375000/15811388299), 2⟩],
   [⟨5, (479/1680), (2/7), (-3/4), (-7033549403/10000000000), (18070158059/10000000000), (-2812500000/15811388299), 2⟩],
   (-127452292374271206153908439/181229318886266452577600000)⟩

theorem checked9 : input9.check 16 strip239Cell9 strip239Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip239Box1.domain 16)
  | 4 => some ⟨strip239Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip239Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip239Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip239Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip239Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip239Cell9, input9.certify checked9⟩
  | _ => none

theorem covers1 : strip239Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip239
