module

public import Step16.CountPlacement.Strip264

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip264

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [(5/4)],
   [⟨5, (11/35), (53/168), (-1/2), (-151934963/312500000), (18588209757/10000000000), (-28750000000/97588101219), 2⟩],
   [⟨5, (11/35), (53/168), (-1/4), (-596569387/2500000000), (18588209757/10000000000), (-15625000000/97588101219), 2⟩],
   (-16705984715669488284229679413123726703/33440899917245736960000000000000000000)⟩

theorem checked2 : input2.check 16 strip264Cell2 strip264Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (11/35), (53/168), (-1/4), (-596569387/2500000000), (18588209757/10000000000), (-15625000000/97588101219), 2⟩],
   [⟨5, (11/35), (53/168), 0, (143140277/10000000000), (18588209757/10000000000), (-2500000000/97588101219), 2⟩],
   (-109165788361328125/2116181947888206792)⟩

theorem checked3 : input3.check 16 strip264Cell3 strip264Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (11/35), (53/168), 0, (143140277/10000000000), (18588209757/10000000000), (-2500000000/97588101219), 2⟩],
   [⟨5, (11/35), (53/168), (1/8), (1413731273/10000000000), (18588209757/10000000000), (406250000000000000000/9758810124002439702531), 2⟩],
   (39271640625/204261536996)⟩

theorem checked4 : input4.check 16 strip264Cell4 strip264Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (11/35), (529/1680), (1/8), (759268157/5000000000), (9289368939/5000000000), (1825000000000000000000/39015349548009753837387), 2⟩],
   [⟨5, (11/35), (529/1680), (3/16), (1076490829/5000000000), (9289368939/5000000000), (3137500000000000000000/39015349548009753837387), 2⟩],
   (388352890625/1225569221976)⟩

theorem checked5 : input5.check 16 strip264Cell5 strip264Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (529/1680), (53/168), (1/8), (377348387/2500000000), (18588209757/10000000000), (406250000000000000000/9758810124002439702531), 2⟩],
   [⟨5, (529/1680), (53/168), (3/16), (428754703/2000000000), (18588209757/10000000000), (734375000000000000000/9758810124002439702531), 2⟩],
   (3351180000000/11267134800001)⟩

theorem checked6 : input6.check 16 strip264Cell6 strip264Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨6, (11/35), (53/168), (-13/16), (-3781323913/5000000000), (18588209757/10000000000), (734375000000000000000/9758810124002439702531), 2⟩],
   [⟨6, (11/35), (53/168), (-3/4), (-6809660183/10000000000), (18588209757/10000000000), (1062500000000000000000/9758810124002439702531), 2⟩],
   (11342500532731322451/32681845919360000000)⟩

theorem checked7 : input7.check 16 strip264Cell7 strip264Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip264Box1.domain 16)
  | 2 => some ⟨strip264Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip264Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip264Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip264Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip264Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip264Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip264Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip264
