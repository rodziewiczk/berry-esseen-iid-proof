module

public import Step16.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip250

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (25/84), (2388449184203899/8000000000000000), (-1/2), (-4165137121/10000000000), (1830498837/1000000000), (-638449184203899/915249418400000), 4⟩],
   [⟨4, (25/84), (2388449184203899/8000000000000000), 0, (362132321/10000000000), (1830498837/1000000000), (-388449184203899/915249418400000), 3⟩],
   (-18273027545323543734252864179916832731136000/13767545574692193147989031317072608380345219)⟩

theorem checked0 : input0.check 16 strip250Cell0 strip250Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (25/84), (251/840), 0, (16050547/500000000), (9154723203/5000000000), (-41000000000/96124593621), 3⟩],
   [⟨4, (25/84), (251/840), (1/8), (1545772767/10000000000), (9154723203/5000000000), (-34437500000/96124593621), 3⟩],
   (-492997881511854861650705035847925883071/444649050146607466250000000000000000000)⟩

theorem checked1 : input1.check 16 strip250Cell1 strip250Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (25/84), (167/560), (1/8), (1645547199/10000000000), (3659792567/2000000000), (-2828125000/8005796239), 3⟩],
   [⟨4, (25/84), (167/560), (5/32), (1957391507/10000000000), (3659792567/2000000000), (-2691406250/8005796239), 3⟩],
   (-1309775622158609375/1203535319916077024)⟩

theorem checked2 : input2.check 16 strip250Cell2 strip250Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (25/84), (143/480), (5/32), (2007745789/10000000000), (2286713397/1250000000), (-4578125000/13720280379), 3⟩],
   [⟨4, (25/84), (143/480), (3/16), (1160866327/5000000000), (2286713397/1250000000), (-4343750000/13720280379), 3⟩],
   (-4289691490337953125/4123044753491746082)⟩

theorem checked3 : input3.check 16 strip250Cell3 strip250Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (143/480), (167/560), (5/32), (2010407889/10000000000), (3659792567/2000000000), (-2691406250/8005796239), 3⟩],
   [⟨4, (143/480), (167/560), (3/16), (290548627/1250000000), (3659792567/2000000000), (-2554687500/8005796239), 3⟩],
   (-9899027265142578125/9452342014679867644)⟩

theorem checked4 : input4.check 16 strip250Cell4 strip250Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (167/560), (251/840), (1/8), (825499147/5000000000), (9154723203/5000000000), (-34437500000/96124593621), 3⟩],
   [⟨4, (167/560), (251/840), (5/32), (1962802543/10000000000), (9154723203/5000000000), (-32796875000/96124593621), 3⟩],
   (-145286719344812500000/131899488407557037819)⟩

theorem checked5 : input5.check 16 strip250Cell5 strip250Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (167/560), (1003/3360), (5/32), (2013123449/10000000000), (9152104621/5000000000), (-3254687500/9609709851), 3⟩],
   [⟨4, (167/560), (1003/3360), (3/16), (72721847/312500000), (9152104621/5000000000), (-3090625000/9609709851), 2⟩],
   (-16947937865592234375000/16078679376701871552131)⟩

theorem checked6 : input6.check 16 strip250Cell6 strip250Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (1003/3360), (251/840), (5/32), (2015892447/10000000000), (9154723203/5000000000), (-32796875000/96124593621), 3⟩],
   [⟨4, (1003/3360), (251/840), (3/16), (291232863/1250000000), (9154723203/5000000000), (-31156250000/96124593621), 2⟩],
   (-15120443398471031250000/14253314232259531652137)⟩

theorem checked7 : input7.check 16 strip250Cell7 strip250Box0.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (25/84), (167/560), (-13/16), (-7766819257/10000000000), (3659792567/2000000000), (-2554687500/8005796239), 3⟩],
   [⟨5, (25/84), (167/560), (-3/4), (-714502039/1000000000), (3659792567/2000000000), (-2281250000/8005796239), 2⟩],
   (-560303888984546875/601767659958038512)⟩

theorem checked8 : input8.check 16 strip250Cell8 strip250Box0.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (167/560), (251/840), (-13/16), (-242746061/312500000), (9154723203/5000000000), (-31156250000/96124593621), 2⟩],
   [⟨5, (167/560), (251/840), (-3/4), (-1786948461/2500000000), (9154723203/5000000000), (-27875000000/96124593621), 2⟩],
   (-124680255072625000000/131899488407557037819)⟩

theorem checked9 : input9.check 16 strip250Cell9 strip250Box0.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (25/84), (251/840), (-3/4), (-3622916401/5000000000), (9154723203/5000000000), (-27875000000/96124593621), 2⟩],
   [⟨5, (25/84), (251/840), (-1/2), (-2354495783/5000000000), (9154723203/5000000000), (-14750000000/96124593621), 2⟩],
   (-14399737857152792969541507/22232452507330373312500000)⟩

theorem checked10 : input10.check 16 strip250Cell10 strip250Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip250Box0.domain 16)
  | 0 => some ⟨strip250Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip250Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip250Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip250Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip250Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip250Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip250Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip250Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip250Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip250Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip250Cell10, input10.certify checked10⟩
  | _ => none

theorem covers0 : strip250Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip250
