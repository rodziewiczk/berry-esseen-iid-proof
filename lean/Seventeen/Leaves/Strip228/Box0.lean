module

public import Seventeen.CountPlacement.Strip228

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip228

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (19/70), (229/840), (-1/2), (-2131113141/5000000000), (4590114611/2500000000), (-14890625000000000000000/24098101704124942289103), 3⟩],
   [⟨4, (19/70), (229/840), 0, (42202159/1250000000), (4590114611/2500000000), (-8328125000000000000000/24098101704124942289103), 3⟩],
   (-12046677108030915911424906743517656157/10355967898032196717187500000000000000)⟩

theorem checked0 : input0.check 17 strip228Cell0 strip228Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (19/70), (229/840), 0, (42202159/1250000000), (4590114611/2500000000), (-8328125000000000000000/24098101704124942289103), 3⟩],
   [⟨4, (19/70), (229/840), (1/8), (391579797/2500000000), (4590114611/2500000000), (-6687500000000000000000/24098101704124942289103), 2⟩],
   (-6348117114460937500/6627819454740605899)⟩

theorem checked1 : input1.check 17 strip228Cell1 strip228Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (19/70), (229/840), (1/8), (391579797/2500000000), (4590114611/2500000000), (-6687500000000000000000/24098101704124942289103), 2⟩],
   [⟨4, (19/70), (229/840), (3/16), (54744723/250000000), (4590114611/2500000000), (-5867187500000000000000/24098101704124942289103), 2⟩],
   (-5662499090187500000/6627819454740605899)⟩

theorem checked2 : input2.check 17 strip228Cell2 strip228Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (19/70), (457/1680), (-13/16), (-1906798767/2500000000), (4586976511/2500000000), (-4587500000000000000000/19265301344077950389151), 2⟩],
   [⟨5, (19/70), (457/1680), (-3/4), (-1744238091/2500000000), (4586976511/2500000000), (-3931250000000000000000/19265301344077950389151), 2⟩],
   (-16090619062875000000/21790432809739098683)⟩

theorem checked3 : input3.check 17 strip228Cell3 strip228Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (457/1680), (229/840), (-13/16), (-7632407071/10000000000), (4590114611/2500000000), (-5867187500000000000000/24098101704124942289103), 2⟩],
   [⟨5, (457/1680), (229/840), (-3/4), (-349206521/500000000), (4590114611/2500000000), (-265625000000000000000/1268321142322365383637), 2⟩],
   (-8675534261141212500000/11468610524051166512743)⟩

theorem checked4 : input4.check 17 strip228Cell4 strip228Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (19/70), (229/840), (-3/4), (-1772566851/2500000000), (4590114611/2500000000), (-265625000000000000000/1268321142322365383637), 2⟩],
   [⟨5, (19/70), (229/840), (-1/2), (-556889481/1250000000), (4590114611/2500000000), (-1765625000000000000000/24098101704124942289103), 2⟩],
   (-5789857388598873777733/8207825950143165200000)⟩

theorem checked5 : input5.check 17 strip228Cell5 strip228Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip228Box0.domain 17)
  | 0 => some ⟨strip228Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip228Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip228Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip228Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip228Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip228Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip228Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip228
