module

public import Eighteen.Cover.Strip228

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip228Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(19/70), (229/840)⟩, ⟨0, (1/4)⟩, strip228From0.certified 0 (by decide +kernel)⟩

def strip228Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(19/70), (229/840)⟩, ⟨(1/4), (1/2)⟩, strip228From0.certified 1 (by decide +kernel)⟩

def strip228Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From0.certified 2 (by decide +kernel)⟩

def strip228Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/2), (-3/8)⟩, strip228From0.certified 3 (by decide +kernel)⟩

def strip228Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(19/70), (229/840)⟩, ⟨(-3/8), (-5/16)⟩, strip228From0.certified 4 (by decide +kernel)⟩

def strip228Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(19/70), (229/840)⟩, ⟨(-5/16), (-1/4)⟩, strip228From0.certified 5 (by decide +kernel)⟩

def strip228Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(19/70), (229/840)⟩, ⟨(-1/4), 0⟩, strip228From0.certified 6 (by decide +kernel)⟩

def strip228Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(19/70), (229/840)⟩, ⟨0, (1/8)⟩, strip228From0.certified 7 (by decide +kernel)⟩

def strip228Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(19/70), (229/840)⟩, ⟨0, (1/2)⟩, strip228From0.certified 8 (by decide +kernel)⟩

def strip228Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(4898761542966611/18000000000000000), (229/840)⟩, ⟨(-1/2), 0⟩, strip228From0.certified 9 (by decide +kernel)⟩

def strip228Box0 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-167407/100000), (-76661/100000)⟩, (442/3125), (11641/12500), (43521/100000), (3509/5000), (442/3125), (8481/100000), (488001835910266788237480619592706435242201280333829/364116746703233373279731814247860640073600000000000), ⟨(1111741601/2500000000), (4540436987/10000000000)⟩, ⟨(-760100934682709/1000000000000000), (-85227222874261/250000000000000)⟩⟩,
   [⟨⟨(19/70), (229/840)⟩, [strip228Cell0, strip228Cell1, strip228Cell2]⟩]⟩

theorem strip228Box0_checked : strip228Box0.check 18 = true := by decide +kernel

def strip228Box1 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(-38331/50000), (1593/5000)⟩, (24561/100000), (87939/100000), (26121/50000), (38491/50000), (24561/100000), (14567/100000), (6713451161925788678222670444231680730567940117745031195055571/5073317240968094681009584039415773878147842922418400000000000), ⟨(1111741601/2500000000), (4603725693/10000000000)⟩, ⟨(-176465409538383/500000000000000), (7333735028949/50000000000000)⟩⟩,
   [⟨⟨(19/70), (229/840)⟩, [strip228Cell3, strip228Cell4, strip228Cell5, strip228Cell6, strip228Cell7]⟩]⟩

theorem strip228Box1_checked : strip228Box1.check 18 = true := by decide +kernel

def strip228Box2 : CountCover :=
  ⟨⟨⟨(19/70), (229/840)⟩, ⟨(31859/100000), (132823/100000)⟩, (743/6250), (47091/50000), (2049/5000), (2707/4000), (743/6250), (359/5000), (574049758983762832534116472282002873568791686491/427302422212633097276769680174753955720000000000), ⟨(1111741601/2500000000), (4526614043/10000000000)⟩, ⟨(35418975666259/250000000000000), (601238457033389/1000000000000000)⟩⟩,
   [⟨⟨(19/70), (4898761542966611/18000000000000000)⟩, [strip228Cell8]⟩,
    ⟨⟨(4898761542966611/18000000000000000), (229/840)⟩, [strip228Cell8, strip228Cell9]⟩]⟩

theorem strip228Box2_checked : strip228Box2.check 18 = true := by decide +kernel

def strip228Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip228Box0, strip228Box0_checked⟩,
   ⟨strip228Box1, strip228Box1_checked⟩,
   ⟨strip228Box2, strip228Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
