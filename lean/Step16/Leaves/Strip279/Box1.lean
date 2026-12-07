module

public import Step16.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip279

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (93/280), (1/3), (-1/2), (-4861947007/10000000000), (589255651/312500000), (-6250000000/14142135621), 3⟩],
   [⟨5, (93/280), (559/1680), 0, 0, (2355968247/1250000000), (-17000000000/98950666353), 2⟩, ⟨5, (559/1680), (1/3), 0, 0, (589255651/312500000), (-2500000000/14142135621), 2⟩],
   (-1172762069848665432169321306852623/2125899544931942910156250000000000)⟩

theorem checked1 : input1.check 16 strip279Cell1 strip279Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (93/280), (559/1680), 0, 0, (2355968247/1250000000), (-17000000000/98950666353), 2⟩, ⟨5, (559/1680), (1/3), 0, 0, (589255651/312500000), (-2500000000/14142135621), 2⟩],
   [⟨5, (93/280), (1/3), (1/8), (617487829/5000000000), (589255651/312500000), (-1562500000/14142135621), 2⟩],
   (-6786681674125000000/20354212602996394199)⟩

theorem checked2 : input2.check 16 strip279Cell2 strip279Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (93/280), (559/1680), (1/8), (334263107/2500000000), (2355968247/1250000000), (-10437500000/98950666353), 2⟩],
   [⟨5, (93/280), (559/1680), (3/16), (1970000611/10000000000), (2355968247/1250000000), (-7156250000/98950666353), 2⟩],
   (-514345309800218750000/2276737850340976669933)⟩

theorem checked3 : input3.check 16 strip279Cell3 strip279Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (559/1680), (1/3), (1/8), (1334158033/10000000000), (589255651/312500000), (-1562500000/14142135621), 2⟩],
   [⟨5, (559/1680), (1/3), (3/16), (245884349/1250000000), (589255651/312500000), (-1093750000/14142135621), 2⟩],
   (-533421515983148437500/2200231745959816709413)⟩

theorem checked4 : input4.check 16 strip279Cell4 strip279Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(59/64),
   [0, (7481/4096)],
   [⟨5, (93/280), (1/3), (3/16), (466837759/2500000000), (589255651/312500000), (-1093750000/14142135621), 2⟩],
   [⟨5, (93/280), (1/3), (1/4), (2501349427/10000000000), (589255651/312500000), (-625000000/14142135621), 2⟩],
   (-2334547830638671875/20354212602996394199)⟩

theorem checked5 : input5.check 16 strip279Cell5 strip279Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨5, (93/280), (1/3), (1/4), (2501349427/10000000000), (589255651/312500000), (-625000000/14142135621), 2⟩],
   [⟨5, (93/280), (1/3), (1/2), (1007933369/2000000000), (589255651/312500000), (625000000000000000000/7071067812001767766953), 2⟩],
   (31609998375468331/94104397581562500)⟩

theorem checked6 : input6.check 16 strip279Cell6 strip279Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (41594300303263/125000000000000), (1/3), (-1/2), (-4372715707/10000000000), (589255651/312500000), (625000000000000000000/7071067812001767766953), 2⟩],
   [⟨6, (41594300303263/125000000000000), (1/3), 0, (259779581/2500000000), (589255651/312500000), (2500000000000000000000/7071067812001767766953), 3⟩],
   (5483367065132261500000000000000000000/16346858998213302957833680399650431287)⟩

theorem checked7 : input7.check 16 strip279Cell7 strip279Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip279Box1.domain 16)
  | 1 => some ⟨strip279Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip279Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip279Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip279Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip279Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip279Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip279Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip279Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip279
