module

public import Step16.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip229

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (229/840), (2183334569604433/8000000000000000), (-1/2), (-2177592831/5000000000), (8909168983/5000000000), (-20634979504973/42424614200000), 3⟩],
   [⟨4, (229/840), (2183334569604433/8000000000000000), 0, (207463267/5000000000), (8909168983/5000000000), (-183334569604433/890916898200000), 2⟩],
   (-179320163380260577300901875442006283776000000/240791506525099556820547520974954683605917549)⟩

theorem checked5 : input5.check 16 strip229Cell5 strip229Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (229/840), (23/84), 0, (262078541/10000000000), (17836496001/10000000000), (-5000000/23410401), 2⟩],
   [⟨4, (229/840), (23/84), (1/4), (2769813899/10000000000), (17836496001/10000000000), (-1718750/23410401), 2⟩],
   (-22064785728430500722571910454778116949/96099998287095043895000000000000000000)⟩

theorem checked6 : input6.check 16 strip229Cell6 strip229Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨4, (229/840), (23/84), (1/4), (2769813899/10000000000), (17836496001/10000000000), (-1718750/23410401), 2⟩],
   [⟨4, (229/840), (23/84), (1/2), (1060689111/2000000000), (17836496001/10000000000), (25000000000000000000000/374566416084093641604021), 2⟩],
   (4049342500000/12980592472367)⟩

theorem checked7 : input7.check 16 strip229Cell7 strip229Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (229/840), (23/84), (-1/2), (-513008271/1250000000), (17836496001/10000000000), (25000000000000000000000/374566416084093641604021), 2⟩],
   [⟨5, (229/840), (23/84), 0, (696020257/5000000000), (17836496001/10000000000), (130000000000000000000000/374566416084093641604021), 3⟩],
   (91241623755635451483/259611849447340000000)⟩

theorem checked8 : input8.check 16 strip229Cell8 strip229Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip229Box1.domain 16)
  | 5 => some ⟨strip229Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip229Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip229Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip229Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip229Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip229
