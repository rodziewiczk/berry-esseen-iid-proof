module

public import Step16.CountPlacement.Strip297

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip297

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (99/280), (149/420), (-1/2), (-932518863/2000000000), (19137644399/10000000000), (-4750000000/7728664083), 3⟩],
   [⟨5, (99/280), (149/420), 0, (1437031/2000000000), (19137644399/10000000000), (-35500000000/100472633079), 3⟩],
   (-104103415041403367808072382220522613/102055413438369764312500000000000000)⟩

theorem checked0 : input0.check 16 strip297Cell0 strip297Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (99/280), (149/420), 0, (1437031/2000000000), (19137644399/10000000000), (-35500000000/100472633079), 3⟩],
   [⟨5, (99/280), (149/420), (1/8), (1252096901/10000000000), (19137644399/10000000000), (-28937500000/100472633079), 2⟩],
   (-4193926617692000000/4898659845041748687)⟩

theorem checked1 : input1.check 16 strip297Cell1 strip297Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (99/280), (17/48), (1/8), (675928163/5000000000), (19130400473/10000000000), (-2031250000/7173900177), 2⟩],
   [⟨5, (99/280), (17/48), (5/32), (833757651/5000000000), (19130400473/10000000000), (-1914062500/7173900177), 2⟩],
   (-874883720860937500/1059159195927269283)⟩

theorem checked2 : input2.check 16 strip297Cell2 strip297Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨6, (99/280), (17/48), (-27/32), (-2084269601/2500000000), (19130400473/10000000000), (-1914062500/7173900177), 2⟩],
   [⟨6, (99/280), (17/48), (-13/16), (-8020914069/10000000000), (19130400473/10000000000), (-1796875000/7173900177), 2⟩],
   (-54393405734784765625/69904506931199772678)⟩

theorem checked3 : input3.check 16 strip297Cell3 strip297Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (17/48), (149/420), (1/8), (1355679651/10000000000), (19137644399/10000000000), (-28937500000/100472633079), 2⟩],
   [⟨5, (17/48), (149/420), (5/32), (4178341/25000000), (19137644399/10000000000), (-27296875000/100472633079), 2⟩],
   (-32988890659725000/39291870056724983)⟩

theorem checked4 : input4.check 16 strip297Cell4 strip297Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨6, (17/48), (149/420), (-27/32), (-2084400307/2500000000), (19137644399/10000000000), (-27296875000/100472633079), 2⟩],
   [⟨6, (17/48), (149/420), (-13/16), (-1604447309/2000000000), (19137644399/10000000000), (-25656250000/100472633079), 2⟩],
   (-342286142817853125/432210570623974813)⟩

theorem checked5 : input5.check 16 strip297Cell5 strip297Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (99/280), (149/420), (-13/16), (-1015183101/1250000000), (19137644399/10000000000), (-25656250000/100472633079), 2⟩],
   [⟨6, (99/280), (149/420), (-3/4), (-1497260563/2000000000), (19137644399/10000000000), (-22375000000/100472633079), 2⟩],
   (-1103663375568687500/1632886615013916229)⟩

theorem checked6 : input6.check 16 strip297Cell6 strip297Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (99/280), (149/420), (-3/4), (-1497260563/2000000000), (19137644399/10000000000), (-22375000000/100472633079), 2⟩],
   [⟨6, (99/280), (149/420), (-1/2), (-153308993/312500000), (19137644399/10000000000), (-9250000000/100472633079), 2⟩],
   (-18622435477308201075277559/30616624031510929293750000)⟩

theorem checked7 : input7.check 16 strip297Cell7 strip297Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip297Box0.domain 16)
  | 0 => some ⟨strip297Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip297Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip297Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip297Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip297Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip297Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip297Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip297Cell7, input7.certify checked7⟩
  | _ => none

theorem covers0 : strip297Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip297
