module

public import Eighteen.CountPlacement.Strip222

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip222

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (37/140), (223/840), (-5/8), (-2907171897/5000000000), (9367462957/5000000000), (-14125000000000000000000/65572240694951763653769), 2⟩],
   [⟨5, (37/140), (223/840), (-1/2), (-226685341/500000000), (9367462957/5000000000), (-3250000000000000000000/21857413564983921217923), 2⟩],
   (-16921805288200877418010120177829605539/32232938373053849701300000000000000000)⟩

theorem checked0 : input0.check 18 strip222Cell0 strip222Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (37/140), (223/840), (-1/2), (-226685341/500000000), (9367462957/5000000000), (-3250000000000000000000/21857413564983921217923), 2⟩],
   [⟨5, (37/140), (223/840), (-3/8), (-3240306557/10000000000), (9367462957/5000000000), (-5375000000000000000000/65572240694951763653769), 2⟩],
   (-2368020571875000000/8711604965690229649)⟩

theorem checked1 : input1.check 18 strip222Cell1 strip222Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨5, (37/140), (89/336), (-3/8), (-3119427399/10000000000), (9360745967/5000000000), (-5000000000000000000000/65525221756815987949839), 2⟩],
   [⟨5, (37/140), (89/336), (-5/16), (-2469012531/10000000000), (9360745967/5000000000), (-312500000000000000000/7280580195201776438871), 2⟩],
   (-14325516513000000000/98979833202849846041)⟩

theorem checked2 : input2.check 18 strip222Cell2 strip222Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨5, (89/336), (223/840), (-3/8), (-3132770541/10000000000), (9367462957/5000000000), (-5375000000000000000000/65572240694951763653769), 2⟩],
   [⟨5, (89/336), (223/840), (-5/16), (-99340969/400000000), (9367462957/5000000000), (-1062500000000000000000/21857413564983921217923), 2⟩],
   (-309737656298700000000/1859293320007459401689)⟩

theorem checked3 : input3.check 18 strip222Cell3 strip222Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (37/140), (89/336), (-5/16), (-2469012531/10000000000), (9360745967/5000000000), (-312500000000000000000/7280580195201776438871), 2⟩],
   [⟨5, (37/140), (89/336), (-1/4), (-363533017/2000000000), (9360745967/5000000000), (-625000000000000000000/65525221756815987949839), 2⟩],
   (-19138868488687500000/1286737831637047998533)⟩

theorem checked4 : input4.check 18 strip222Cell4 strip222Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (89/336), (223/840), (-5/16), (-99340969/400000000), (9367462957/5000000000), (-1062500000000000000000/21857413564983921217923), 2⟩],
   [⟨5, (89/336), (223/840), (-1/4), (-1833224301/10000000000), (9367462957/5000000000), (-1000000000000000000000/65572240694951763653769), 2⟩],
   (-68981232525975000000/1859293320007459401689)⟩

theorem checked5 : input5.check 18 strip222Cell5 strip222Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (37/140), (223/840), (-1/4), (-1939815799/10000000000), (9367462957/5000000000), (-1000000000000000000000/65572240694951763653769), 2⟩],
   [⟨5, (37/140), (223/840), 0, (329208099/5000000000), (9367462957/5000000000), (193750000000000000000/1639306017745411539601), 2⟩],
   (10932314700441653099/33609370876036000000)⟩

theorem checked6 : input6.check 18 strip222Cell6 strip222Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip222Box0.domain 18)
  | 0 => some ⟨strip222Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip222Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip222Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip222Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip222Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip222Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip222Cell6, input6.certify checked6⟩
  | _ => none

theorem covers0 : strip222Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip222
