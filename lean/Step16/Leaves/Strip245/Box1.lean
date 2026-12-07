module

public import Step16.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip245

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (7/24), (41/140), (-1/2), (-860609261/2000000000), (9101468821/5000000000), (-2075000000/3185514087), 4⟩],
   [⟨4, (7/24), (41/140), 0, (272823117/10000000000), (9101468821/5000000000), (-400000000/1061838029), 3⟩],
   (-25101062497088107642481336015268073/21303874454579034093750000000000000)⟩

theorem checked5 : input5.check 16 strip245Cell5 strip245Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (7/24), (41/140), 0, (272823117/10000000000), (9101468821/5000000000), (-400000000/1061838029), 3⟩],
   [⟨4, (7/24), (41/140), (1/8), (1502183223/10000000000), (9101468821/5000000000), (-981250000/3185514087), 2⟩],
   (-360128457200000000/367082144448131049)⟩

theorem checked6 : input6.check 16 strip245Cell6 strip245Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (7/24), (491/1680), (1/8), (1602754653/10000000000), (9096040541/5000000000), (-2893750000/9550842567), 2⟩],
   [⟨4, (7/24), (491/1680), (3/16), (2228906503/10000000000), (9096040541/5000000000), (-2565625000/9550842567), 2⟩],
   (-957081180286406250/1071897429970759847)⟩

theorem checked7 : input7.check 16 strip245Cell7 strip245Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨1,
   [],
   [⟨4, (491/1680), (41/140), (1/8), (50189711/312500000), (9101468821/5000000000), (-981250000/3185514087), 2⟩],
   [⟨4, (491/1680), (41/140), (3/16), (139509119/625000000), (9101468821/5000000000), (-290625000/1061838029), 2⟩],
   (-21248394305931625000000/23411163487451831576277)⟩

theorem checked8 : input8.check 16 strip245Cell8 strip245Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (7/24), (491/1680), (-13/16), (-484034931/625000000), (9096040541/5000000000), (-2565625000/9550842567), 2⟩],
   [⟨5, (7/24), (491/1680), (-3/4), (-710507889/1000000000), (9096040541/5000000000), (-2237500000/9550842567), 2⟩],
   (-840820234155468750/1071897429970759847)⟩

theorem checked9 : input9.check 16 strip245Cell9 strip245Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(49/64),
   [(5/4)],
   [⟨5, (491/1680), (41/140), (-13/16), (-7747775391/10000000000), (9101468821/5000000000), (-290625000/1061838029), 2⟩],
   [⟨5, (491/1680), (41/140), (-3/4), (-1422020933/2000000000), (9101468821/5000000000), (-762500000/3185514087), 2⟩],
   (-18725405615725375000000/23411163487451831576277)⟩

theorem checked10 : input10.check 16 strip245Cell10 strip245Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨5, (7/24), (41/140), (-3/4), (-7209354539/10000000000), (9101468821/5000000000), (-762500000/3185514087), 2⟩],
   [⟨5, (7/24), (41/140), (-1/2), (-922175033/2000000000), (9101468821/5000000000), (-325000000/3185514087), 2⟩],
   (-188989893619663501999199/284051659394387121250000)⟩

theorem checked11 : input11.check 16 strip245Cell11 strip245Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip245Box1.domain 16)
  | 5 => some ⟨strip245Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip245Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip245Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip245Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip245Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip245Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip245Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip245Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip245
