module

public import Step16.CountPlacement.Strip303

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip303

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (101/280), (38/105), (-1/2), (-4550554959/10000000000), (961102919/500000000), (-33875000000/50457903237), 3⟩],
   [⟨5, (101/280), (38/105), 0, (686863/100000000), (961102919/500000000), (-20750000000/50457903237), 3⟩],
   (-495711053529086199543192894994141833/417399439423530615736750000000000000)⟩

theorem checked0 : input0.check 16 strip303Cell0 strip303Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (101/280), (38/105), 0, (686863/100000000), (961102919/500000000), (-20750000000/50457903237), 3⟩],
   [⟨5, (101/280), (38/105), (1/8), (655262609/5000000000), (961102919/500000000), (-17468750000/50457903237), 2⟩],
   (-5018614960156000000000/5008793273082367388841)⟩

theorem checked1 : input1.check 16 strip303Cell1 strip303Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (101/280), (1213/3360), (1/8), (91213071/625000000), (1921175929/1000000000), (-17093750000/50430868131), 2⟩],
   [⟨5, (101/280), (1213/3360), (5/32), (1775403397/10000000000), (1921175929/1000000000), (-16273437500/50430868131), 2⟩],
   (-4917991005686281250000/5001060106199458931951)⟩

theorem checked2 : input2.check 16 strip303Cell2 strip303Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (1213/3360), (607/1680), (1/8), (1462377451/10000000000), (19215200309/10000000000), (-1812500000/5309463243), 2⟩],
   [⟨5, (1213/3360), (607/1680), (5/32), (1778376859/10000000000), (19215200309/10000000000), (-32796875000/100879801617), 2⟩],
   (-112627236167869500000000/113807898413887797881269)⟩

theorem checked3 : input3.check 16 strip303Cell3 strip303Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨6, (101/280), (607/1680), (-27/32), (-1666411311/2000000000), (19215200309/10000000000), (-32796875000/100879801617), 2⟩],
   [⟨6, (101/280), (607/1680), (-13/16), (-1003158511/1250000000), (19215200309/10000000000), (-31156250000/100879801617), 2⟩],
   (-14072546692272550781250/15010928768902359380279)⟩

theorem checked4 : input4.check 16 strip303Cell4 strip303Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (607/1680), (81/224), (1/8), (732695667/5000000000), (9609316669/5000000000), (-5781250000/16816304169), 2⟩],
   [⟨5, (607/1680), (81/224), (5/32), (222674511/1250000000), (9609316669/5000000000), (-1835937500/5605434723), 3⟩],
   (-809020319296437500000/812402069083357983381)⟩

theorem checked5 : input5.check 16 strip303Cell5 strip303Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (81/224), (38/105), (1/8), (734225399/5000000000), (961102919/500000000), (-17468750000/50457903237), 2⟩],
   [⟨5, (81/224), (38/105), (5/32), (1784461091/10000000000), (961102919/500000000), (-16648437500/50457903237), 2⟩],
   (-82450510267300000000/82283953874963389263)⟩

theorem checked6 : input6.check 16 strip303Cell6 strip303Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(13/16),
   [(5/4)],
   [⟨6, (607/1680), (38/105), (-27/32), (-208263997/250000000), (961102919/500000000), (-16648437500/50457903237), 2⟩],
   [⟨6, (607/1680), (38/105), (-13/16), (-8024531517/10000000000), (961102919/500000000), (-15828125000/50457903237), 2⟩],
   (-57153471022297453125000/60148646781432413046323)⟩

theorem checked7 : input7.check 16 strip303Cell7 strip303Box0.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨6, (101/280), (38/105), (-13/16), (-2030586853/2500000000), (961102919/500000000), (-15828125000/50457903237), 2⟩],
   [⟨6, (101/280), (38/105), (-3/4), (-234541071/312500000), (961102919/500000000), (-14187500000/50457903237), 2⟩],
   (-4204756426195062500000/5008793273082367388841)⟩

theorem checked8 : input8.check 16 strip303Cell8 strip303Box0.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨6, (101/280), (38/105), (-3/4), (-234541071/312500000), (961102919/500000000), (-14187500000/50457903237), 2⟩],
   [⟨6, (101/280), (38/105), (-1/2), (-4986712669/10000000000), (961102919/500000000), (-7625000000/50457903237), 2⟩],
   (-2211073712806000000000/5008793273082367388841)⟩

theorem checked9 : input9.check 16 strip303Cell9 strip303Box0.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (101/280), (38/105), (-1/2), (-4986712669/10000000000), (961102919/500000000), (-7625000000/50457903237), 2⟩],
   [⟨6, (101/280), (38/105), 0, (157185039/10000000000), (961102919/500000000), (8800000000000000000000/80732645196020183161299), 2⟩],
   (236177431064637153/716309904042500000)⟩

theorem checked10 : input10.check 16 strip303Cell10 strip303Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip303Box0.domain 16)
  | 0 => some ⟨strip303Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip303Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip303Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip303Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip303Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip303Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip303Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip303Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip303Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip303Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip303Cell10, input10.certify checked10⟩
  | _ => none

theorem covers0 : strip303Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip303
