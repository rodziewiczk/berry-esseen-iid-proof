module

public import Step16.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip260

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (13/42), (87/280), (-1/2), (-2417250587/5000000000), (18511441581/10000000000), (-1650000000/6479004553), 2⟩],
   [⟨5, (13/42), (87/280), (-1/4), (-465565633/2000000000), (18511441581/10000000000), (-775000000/6479004553), 2⟩],
   (-34406899929866687899058206907813301313/93983042863241496900000000000000000000)⟩

theorem checked4 : input4.check 16 strip260Cell4 strip260Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (13/42), (87/280), (-1/4), (-465565633/2000000000), (18511441581/10000000000), (-775000000/6479004553), 2⟩],
   [⟨5, (13/42), (87/280), 0, (109779323/5000000000), (18511441581/10000000000), (500000000000000000000/32395022772008098755693), 2⟩],
   (27926500000/290476821973)⟩

theorem checked5 : input5.check 16 strip260Cell5 strip260Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (13/42), (87/280), 0, (109779323/5000000000), (18511441581/10000000000), (500000000000000000000/32395022772008098755693), 2⟩],
   [⟨5, (13/42), (87/280), (1/8), (298783161/2000000000), (18511441581/10000000000), (2687500000000000000000/32395022772008098755693), 2⟩],
   (3490812500/10016442137)⟩

theorem checked6 : input6.check 16 strip260Cell6 strip260Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (13/42), (87/280), (1/8), (298783161/2000000000), (18511441581/10000000000), (2687500000000000000000/32395022772008098755693), 2⟩],
   [⟨5, (13/42), (87/280), (3/16), (2128784663/10000000000), (18511441581/10000000000), (3781250000000000000000/32395022772008098755693), 2⟩],
   (101785927874868065913/290476821973000000000)⟩

theorem checked7 : input7.check 16 strip260Cell7 strip260Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip260Box1.domain 16)
  | 4 => some ⟨strip260Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip260Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip260Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip260Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip260Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip260
