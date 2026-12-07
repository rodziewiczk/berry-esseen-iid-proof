module

public import Step15.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip280

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨5, (1/3), (281/840), (-1/2), (-985055781/2000000000), (18273654413/10000000000), (-226562500000000000000/799472380389069362367), 2⟩],
   [⟨5, (1/3), (281/840), (-1/4), (-2438428127/10000000000), (18273654413/10000000000), (-39062500000000000000/266490793463023120789), 2⟩],
   (-10763755376903328995634002219367683391/25217060723197508600000000000000000000)⟩

theorem checked3 : input3.check 15 strip280Cell3 strip280Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (1/3), (281/840), (-1/4), (-2438428127/10000000000), (18273654413/10000000000), (-39062500000000000000/266490793463023120789), 2⟩],
   [⟨5, (1/3), (281/840), 0, (12339043/1250000000), (18273654413/10000000000), (-7812500000000000000/799472380389069362367), 2⟩],
   0⟩

theorem checked4 : input4.check 15 strip280Cell4 strip280Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (1/3), (187/560), 0, (39266173/2000000000), (18265552851/10000000000), (-312500000000000000000/63929434968376779716117), 2⟩],
   [⟨5, (1/3), (187/560), (1/16), (8332249/100000000), (18265552851/10000000000), (39062500000000000000/1331863228790598498687), 2⟩],
   (1122046875/9428090414)⟩

theorem checked5 : input5.check 15 strip280Cell5 strip280Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (187/560), (281/840), 0, (188039833/10000000000), (18273654413/10000000000), (-7812500000000000000/799472380389069362367), 2⟩],
   [⟨5, (187/560), (281/840), (1/16), (824689577/10000000000), (18273654413/10000000000), (97656250000000000000/3997361902793594033223), 2⟩],
   (16755900000000/164477931199483)⟩

theorem checked6 : input6.check 15 strip280Cell6 strip280Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (1/3), (187/560), (1/16), (8332249/100000000), (18265552851/10000000000), (39062500000000000000/1331863228790598498687), 2⟩],
   [⟨5, (1/3), (187/560), (1/8), (1469480151/10000000000), (18265552851/10000000000), (253906250000000000000/3995589686371795496061), 2⟩],
   (1122046875/4714045207)⟩

theorem checked7 : input7.check 15 strip280Cell7 strip280Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (187/560), (281/840), (1/16), (824689577/10000000000), (18273654413/10000000000), (97656250000000000000/3997361902793594033223), 2⟩],
   [⟨5, (187/560), (281/840), (1/8), (365201907/2500000000), (18273654413/10000000000), (78125000000000000000/1332453967597864677741), 2⟩],
   (36304450000000/164477931199483)⟩

theorem checked8 : input8.check 15 strip280Cell8 strip280Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (1/3), (187/560), (1/8), (1469480151/10000000000), (18265552851/10000000000), (253906250000000000000/3995589686371795496061), 2⟩],
   [⟨5, (1/3), (187/560), (3/16), (2104353563/10000000000), (18265552851/10000000000), (390625000000000000000/3995589686371795496061), 2⟩],
   (3366140625/9428090414)⟩

theorem checked9 : input9.check 15 strip280Cell9 strip280Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (187/560), (281/840), (1/8), (365201907/2500000000), (18273654413/10000000000), (78125000000000000000/1332453967597864677741), 2⟩],
   [⟨5, (187/560), (281/840), (3/16), (2095651437/10000000000), (18273654413/10000000000), (371093750000000000000/3997361902793594033223), 2⟩],
   (55853000000000/164477931199483)⟩

theorem checked10 : input10.check 15 strip280Cell10 strip280Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨6, (1/3), (281/840), (-13/16), (-7592438619/10000000000), (18273654413/10000000000), (371093750000000000000/3997361902793594033223), 2⟩],
   [⟨6, (1/3), (281/840), (-3/4), (-1708262481/2500000000), (18273654413/10000000000), (507812500000000000000/3997361902793594033223), 2⟩],
   (1746407795934584727/4714045207000000000)⟩

theorem checked11 : input11.check 15 strip280Cell11 strip280Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip280Box1.domain 15)
  | 3 => some ⟨strip280Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip280Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip280Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip280Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip280Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip280Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip280Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip280Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip280Cell11, input11.certify checked11⟩
  | _ => none

theorem covers1 : strip280Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip280
