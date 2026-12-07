module

public import Step16.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip241

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (241/840), (121/420), (-1/2), (-2184727319/5000000000), (9057513387/5000000000), (-58250000000/95103890553), 4⟩],
   [⟨4, (241/840), (121/420), 0, (249317707/10000000000), (9057513387/5000000000), (-32000000000/95103890553), 2⟩],
   (-2119597262870267067593363105975181159687/2012690337487835965395605468750000000000)⟩

theorem checked5 : input5.check 16 strip241Cell5 strip241Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (241/840), (121/420), 0, (249317707/10000000000), (9057513387/5000000000), (-32000000000/95103890553), 2⟩],
   [⟨4, (241/840), (121/420), (1/8), (185341463/1250000000), (9057513387/5000000000), (-25437500000/95103890553), 2⟩],
   (-17841669741151200000000/20609949055875440285651)⟩

theorem checked6 : input6.check 16 strip241Cell6 strip241Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨4, (241/840), (23/80), (1/8), (396003799/2500000000), (18103866991/10000000000), (-1187500000/4525966747), 2⟩],
   [⟨4, (241/840), (23/80), (3/16), (2210858923/10000000000), (18103866991/10000000000), (-1031250000/4525966747), 2⟩],
   (-8654058393987500000/11261077899773437323)⟩

theorem checked7 : input7.check 16 strip241Cell7 strip241Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (23/80), (121/420), (1/8), (79279793/500000000), (9057513387/5000000000), (-25437500000/95103890553), 2⟩],
   [⟨4, (23/80), (121/420), (5/32), (1898294377/10000000000), (9057513387/5000000000), (-23796875000/95103890553), 2⟩],
   (-52631603829025000000/62389928840027759993)⟩

theorem checked8 : input8.check 16 strip241Cell8 strip241Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (23/80), (967/3360), (5/32), (1949292139/10000000000), (3621890331/2000000000), (-23546875000/95074621173), 2⟩],
   [⟨4, (23/80), (967/3360), (3/16), (452726589/2000000000), (3621890331/2000000000), (-21906250000/95074621173), 2⟩],
   (-3934820365335750000/4986842470335866803)⟩

theorem checked9 : input9.check 16 strip241Cell9 strip241Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨4, (967/3360), (121/420), (5/32), (390022747/2000000000), (9057513387/5000000000), (-23796875000/95103890553), 2⟩],
   [⟨4, (967/3360), (121/420), (3/16), (2264439801/10000000000), (9057513387/5000000000), (-22156250000/95103890553), 2⟩],
   (-263282802961804762500000/330371234378989193328059)⟩

theorem checked10 : input10.check 16 strip241Cell10 strip241Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (241/840), (23/80), (-13/16), (-7710400251/10000000000), (18103866991/10000000000), (-1031250000/4525966747), 2⟩],
   [⟨5, (241/840), (23/80), (-3/4), (-1764026277/2500000000), (18103866991/10000000000), (-875000000/4525966747), 2⟩],
   (-42777316529164136140960279/62204049351129463308000000)⟩

theorem checked11 : input11.check 16 strip241Cell11 strip241Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (23/80), (121/420), (-13/16), (-1928878187/2500000000), (9057513387/5000000000), (-22156250000/95103890553), 2⟩],
   [⟨5, (23/80), (121/420), (-3/4), (-882887893/1250000000), (9057513387/5000000000), (-18875000000/95103890553), 2⟩],
   (-42778381344924517648144343/62389928840027759993000000)⟩

theorem checked12 : input12.check 16 strip241Cell12 strip241Box1.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (4607470430697657/16000000000000000), (121/420), (-3/4), (-1746163833/2500000000), (9057513387/5000000000), (-18875000000/95103890553), 2⟩],
   [⟨5, (4607470430697657/16000000000000000), (121/420), (-1/2), (-2170102977/5000000000), (9057513387/5000000000), (-5750000000/95103890553), 2⟩],
   (-1147569468532422911601312104050382171008120458667529/1660912232067094054133837300178854096295442796218750)⟩

theorem checked13 : input13.check 16 strip241Cell13 strip241Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip241Box1.domain 16)
  | 5 => some ⟨strip241Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip241Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip241Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip241Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip241Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip241Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip241Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip241Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip241Cell13, input13.certify checked13⟩
  | _ => none

theorem covers1 : strip241Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip241
