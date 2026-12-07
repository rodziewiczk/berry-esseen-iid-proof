module

public import Step15.Cover.Strip251

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip251Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From0.certified 0 (by decide +kernel)⟩

def strip251Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(251/840), (3/10)⟩, ⟨0, (1/16)⟩, strip251From0.certified 1 (by decide +kernel)⟩

def strip251Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(251/840), (503/1680)⟩, ⟨(1/16), (1/8)⟩, strip251From0.certified 2 (by decide +kernel)⟩

def strip251Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(503/1680), (3/10)⟩, ⟨(1/16), (1/8)⟩, strip251From0.certified 3 (by decide +kernel)⟩

def strip251Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(1121364517838887/3750000000000000), (2246364517838887/7500000000000000)⟩, ⟨(1/8), (5/32)⟩, strip251From0.certified 4 (by decide +kernel)⟩

def strip251Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(2246364517838887/7500000000000000), (3/10)⟩, ⟨(1/8), (5/32)⟩, strip251From0.certified 5 (by decide +kernel)⟩

def strip251Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From0.certified 6 (by decide +kernel)⟩

def strip251Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(251/840), (3/10)⟩, ⟨0, (1/16)⟩, strip251From0.certified 7 (by decide +kernel)⟩

def strip251Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(251/840), (503/1680)⟩, ⟨(1/16), (1/8)⟩, strip251From0.certified 8 (by decide +kernel)⟩

def strip251Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(503/1680), (3/10)⟩, ⟨(1/16), (1/8)⟩, strip251From0.certified 9 (by decide +kernel)⟩

def strip251Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(1121364517838887/3750000000000000), (2246364517838887/7500000000000000)⟩, ⟨(1/8), (5/32)⟩, strip251From0.certified 10 (by decide +kernel)⟩

def strip251Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(2246364517838887/7500000000000000), (3/10)⟩, ⟨(1/8), (5/32)⟩, strip251From0.certified 11 (by decide +kernel)⟩

def strip251Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(251/840), (224748222235207/750000000000000)⟩, ⟨0, (1/8)⟩, strip251From0.certified 12 (by decide +kernel)⟩

def strip251Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(251/840), (503/1680)⟩, ⟨(1/8), (3/16)⟩, strip251From0.certified 13 (by decide +kernel)⟩

def strip251Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(503/1680), (3/10)⟩, ⟨(1/8), (3/16)⟩, strip251From0.certified 14 (by decide +kernel)⟩

def strip251Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(251/840), (3/10)⟩, ⟨(-13/16), (-3/4)⟩, strip251From0.certified 15 (by decide +kernel)⟩

def strip251Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(251/840), (3/10)⟩, ⟨(-3/4), (-1/2)⟩, strip251From16.certified 0 (by decide +kernel)⟩

def strip251Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From16.certified 1 (by decide +kernel)⟩

def strip251Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(251/840), (62862027210238061/210000000000000000)⟩, ⟨(1/16), (1/8)⟩, strip251From16.certified 2 (by decide +kernel)⟩

def strip251Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(62862027210238061/210000000000000000), (4498146744319723/15000000000000000)⟩, ⟨(1/16), (1/8)⟩, strip251From16.certified 3 (by decide +kernel)⟩

def strip251Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(251/840), (67/224)⟩, ⟨(1/8), (5/32)⟩, strip251From16.certified 4 (by decide +kernel)⟩

def strip251Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(67/224), (503/1680)⟩, ⟨(1/8), (5/32)⟩, strip251From16.certified 5 (by decide +kernel)⟩

def strip251Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(251/840), (503/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip251From16.certified 6 (by decide +kernel)⟩

def strip251Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(503/1680), (3/10)⟩, ⟨(1/8), (5/32)⟩, strip251From16.certified 7 (by decide +kernel)⟩

def strip251Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(503/1680), (3/10)⟩, ⟨(-27/32), (-13/16)⟩, strip251From16.certified 8 (by decide +kernel)⟩

def strip251Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(251/840), (3/10)⟩, ⟨(-13/16), (-3/4)⟩, strip251From16.certified 9 (by decide +kernel)⟩

def strip251Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(251/840), (3/10)⟩, ⟨(-3/4), (-1/2)⟩, strip251From16.certified 10 (by decide +kernel)⟩

def strip251Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From16.certified 11 (by decide +kernel)⟩

def strip251Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(251/840), (561955057478089/1875000000000000)⟩, ⟨0, (1/8)⟩, strip251From16.certified 12 (by decide +kernel)⟩

def strip251Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(251/840), (503/1680)⟩, ⟨(1/8), (3/16)⟩, strip251From16.certified 13 (by decide +kernel)⟩

def strip251Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(503/1680), (3/10)⟩, ⟨(1/8), (3/16)⟩, strip251From16.certified 14 (by decide +kernel)⟩

def strip251Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(251/840), (3/10)⟩, ⟨(-13/16), (-3/4)⟩, strip251From16.certified 15 (by decide +kernel)⟩

def strip251Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(251/840), (3/10)⟩, ⟨(-3/4), (-1/2)⟩, strip251From32.certified 0 (by decide +kernel)⟩

def strip251Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From32.certified 1 (by decide +kernel)⟩

def strip251Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(251/840), (31429488733304603/105000000000000000)⟩, ⟨(3/32), (1/8)⟩, strip251From32.certified 2 (by decide +kernel)⟩

def strip251Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(31429488733304603/105000000000000000), (749618511109743/2500000000000000)⟩, ⟨(3/32), (1/8)⟩, strip251From32.certified 3 (by decide +kernel)⟩

def strip251Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(251/840), (67/224)⟩, ⟨(1/8), (9/64)⟩, strip251From32.certified 4 (by decide +kernel)⟩

def strip251Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(251/840), (1339/4480)⟩, ⟨(9/64), (5/32)⟩, strip251From32.certified 5 (by decide +kernel)⟩

def strip251Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(1339/4480), (287/960)⟩, ⟨(9/64), (5/32)⟩, strip251From32.certified 6 (by decide +kernel)⟩

def strip251Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(287/960), (4019/13440)⟩, ⟨(9/64), (5/32)⟩, strip251From32.certified 7 (by decide +kernel)⟩

def strip251Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(4019/13440), (67/224)⟩, ⟨(9/64), (5/32)⟩, strip251From32.certified 8 (by decide +kernel)⟩

def strip251Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(67/224), (503/1680)⟩, ⟨(1/8), (9/64)⟩, strip251From32.certified 9 (by decide +kernel)⟩

def strip251Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(67/224), (4021/13440)⟩, ⟨(9/64), (5/32)⟩, strip251From32.certified 10 (by decide +kernel)⟩

def strip251Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(4021/13440), (2011/6720)⟩, ⟨(9/64), (5/32)⟩, strip251From32.certified 11 (by decide +kernel)⟩

def strip251Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(2011/6720), (1341/4480)⟩, ⟨(9/64), (5/32)⟩, strip251From32.certified 12 (by decide +kernel)⟩

def strip251Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(1341/4480), (503/1680)⟩, ⟨(9/64), (5/32)⟩, strip251From32.certified 13 (by decide +kernel)⟩

def strip251Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(251/840), (67/224)⟩, ⟨(-27/32), (-13/16)⟩, strip251From32.certified 14 (by decide +kernel)⟩

def strip251Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(67/224), (503/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip251From32.certified 15 (by decide +kernel)⟩

def strip251Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(503/1680), (1007/3360)⟩, ⟨(1/8), (9/64)⟩, strip251From48.certified 0 (by decide +kernel)⟩

def strip251Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(503/1680), (115/384)⟩, ⟨(9/64), (5/32)⟩, strip251From48.certified 1 (by decide +kernel)⟩

def strip251Cell50 : CountRectangle :=
  ⟨50, 4, ⟨(115/384), (671/2240)⟩, ⟨(9/64), (5/32)⟩, strip251From48.certified 2 (by decide +kernel)⟩

def strip251Cell51 : CountRectangle :=
  ⟨51, 4, ⟨(671/2240), (4027/13440)⟩, ⟨(9/64), (5/32)⟩, strip251From48.certified 3 (by decide +kernel)⟩

def strip251Cell52 : CountRectangle :=
  ⟨52, 4, ⟨(4027/13440), (1007/3360)⟩, ⟨(9/64), (5/32)⟩, strip251From48.certified 4 (by decide +kernel)⟩

def strip251Cell53 : CountRectangle :=
  ⟨53, 4, ⟨(1007/3360), (3/10)⟩, ⟨(1/8), (9/64)⟩, strip251From48.certified 5 (by decide +kernel)⟩

def strip251Cell54 : CountRectangle :=
  ⟨54, 4, ⟨(1007/3360), (1343/4480)⟩, ⟨(9/64), (5/32)⟩, strip251From48.certified 6 (by decide +kernel)⟩

def strip251Cell55 : CountRectangle :=
  ⟨55, 4, ⟨(1343/4480), (403/1344)⟩, ⟨(9/64), (5/32)⟩, strip251From48.certified 7 (by decide +kernel)⟩

def strip251Cell56 : CountRectangle :=
  ⟨56, 4, ⟨(403/1344), (4031/13440)⟩, ⟨(9/64), (5/32)⟩, strip251From48.certified 8 (by decide +kernel)⟩

def strip251Cell57 : CountRectangle :=
  ⟨57, 4, ⟨(4031/13440), (3/10)⟩, ⟨(9/64), (5/32)⟩, strip251From48.certified 9 (by decide +kernel)⟩

def strip251Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(503/1680), (1007/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip251From48.certified 10 (by decide +kernel)⟩

def strip251Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(1007/3360), (3/10)⟩, ⟨(-27/32), (-13/16)⟩, strip251From48.certified 11 (by decide +kernel)⟩

def strip251Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(251/840), (3/10)⟩, ⟨(-13/16), (-3/4)⟩, strip251From48.certified 12 (by decide +kernel)⟩

def strip251Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(251/840), (3/10)⟩, ⟨(-3/4), (-1/2)⟩, strip251From48.certified 13 (by decide +kernel)⟩

def strip251Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), 0⟩, strip251From48.certified 14 (by decide +kernel)⟩

def strip251Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), (-1/4)⟩, strip251From48.certified 15 (by decide +kernel)⟩

def strip251Cell64 : CountRectangle :=
  ⟨64, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/4), 0⟩, strip251From64.certified 0 (by decide +kernel)⟩

def strip251Cell65 : CountRectangle :=
  ⟨65, 5, ⟨(251/840), (3/10)⟩, ⟨0, (1/2)⟩, strip251From64.certified 1 (by decide +kernel)⟩

def strip251Cell66 : CountRectangle :=
  ⟨66, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/2), (-1/4)⟩, strip251From64.certified 2 (by decide +kernel)⟩

def strip251Cell67 : CountRectangle :=
  ⟨67, 5, ⟨(251/840), (3/10)⟩, ⟨(-1/4), 0⟩, strip251From64.certified 3 (by decide +kernel)⟩

def strip251Cell68 : CountRectangle :=
  ⟨68, 5, ⟨(251/840), (3/10)⟩, ⟨0, (1/2)⟩, strip251From64.certified 4 (by decide +kernel)⟩

def strip251Box0 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-167689/100000), (-19687/25000)⟩, (3799/20000), (44077/50000), (49903/100000), (4781/6250), (3799/20000), (6717/50000), (6196122066661282129619795375565350763892433470331202514721/4925008227780066801990907883778847566947302388400000000000), ⟨(4577361601/10000000000), (4718721579/10000000000)⟩, ⟨(-791277702860931/1000000000000000), (-90114517838887/250000000000000)⟩⟩,
   [⟨⟨(251/840), (1121364517838887/3750000000000000)⟩, [strip251Cell0, strip251Cell1, strip251Cell2]⟩,
    ⟨⟨(1121364517838887/3750000000000000), (503/1680)⟩, [strip251Cell0, strip251Cell1, strip251Cell2, strip251Cell4]⟩,
    ⟨⟨(503/1680), (2246364517838887/7500000000000000)⟩, [strip251Cell0, strip251Cell1, strip251Cell3, strip251Cell4]⟩,
    ⟨⟨(2246364517838887/7500000000000000), (3/10)⟩, [strip251Cell0, strip251Cell1, strip251Cell3, strip251Cell5]⟩]⟩

theorem strip251Box0_checked : strip251Box0.check 15 = true := by decide +kernel

def strip251Box1 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-162641/100000), (-19687/25000)⟩, (17971/100000), (88923/100000), (11993/25000), (36937/50000), (17971/100000), (3021/25000), (299456517178911190091887479057956725836781673415669100823949/238791432005749928071857033064111506599985726247550000000000), ⟨(4577361601/10000000000), (1177870607/2500000000)⟩, ⟨(-191570053393087/250000000000000), (-90114517838887/250000000000000)⟩⟩,
   [⟨⟨(251/840), (1121364517838887/3750000000000000)⟩, [strip251Cell6, strip251Cell7, strip251Cell8]⟩,
    ⟨⟨(1121364517838887/3750000000000000), (503/1680)⟩, [strip251Cell6, strip251Cell7, strip251Cell8, strip251Cell10]⟩,
    ⟨⟨(503/1680), (2246364517838887/7500000000000000)⟩, [strip251Cell6, strip251Cell7, strip251Cell9, strip251Cell10]⟩,
    ⟨⟨(2246364517838887/7500000000000000), (3/10)⟩, [strip251Cell6, strip251Cell7, strip251Cell9, strip251Cell11]⟩]⟩

theorem strip251Box1_checked : strip251Box1.check 15 = true := by decide +kernel

def strip251Box2 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-78749/100000), (39097/100000)⟩, (16071/100000), (22491/25000), (10963/25000), (34303/50000), (16071/100000), (1389/12500), (635277850700088966906217938858455102326346369702165374212491/504399329577704416746859961459098706404913976933825000000000), ⟨(4577361601/10000000000), (234901043/500000000)⟩, ⟨(-18498222235207/50000000000000), (9183926078171/50000000000000)⟩⟩,
   [⟨⟨(251/840), (503/1680)⟩, [strip251Cell12, strip251Cell13, strip251Cell15, strip251Cell16, strip251Cell17]⟩,
    ⟨⟨(503/1680), (224748222235207/750000000000000)⟩, [strip251Cell12, strip251Cell14, strip251Cell15, strip251Cell16, strip251Cell17]⟩,
    ⟨⟨(224748222235207/750000000000000), (3/10)⟩, [strip251Cell14, strip251Cell15, strip251Cell16, strip251Cell17]⟩]⟩

theorem strip251Box2_checked : strip251Box2.check 15 = true := by decide +kernel

def strip251Box3 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-78749/100000), (39097/100000)⟩, (21791/100000), (86309/100000), (52111/100000), (3883/5000), (21791/100000), (779/5000), (12961/9600), ⟨(4577361601/10000000000), (4738431527/10000000000)⟩, ⟨(-373146744319723/1000000000000000), (185258457411119/1000000000000000)⟩⟩,
   [⟨⟨(251/840), (67/224)⟩, [strip251Cell18, strip251Cell20, strip251Cell22, strip251Cell25, strip251Cell26, strip251Cell27]⟩,
    ⟨⟨(67/224), (62862027210238061/210000000000000000)⟩, [strip251Cell18, strip251Cell21, strip251Cell22, strip251Cell25, strip251Cell26, strip251Cell27]⟩,
    ⟨⟨(62862027210238061/210000000000000000), (503/1680)⟩, [strip251Cell19, strip251Cell21, strip251Cell22, strip251Cell25, strip251Cell26, strip251Cell27]⟩,
    ⟨⟨(503/1680), (4498146744319723/15000000000000000)⟩, [strip251Cell19, strip251Cell23, strip251Cell24, strip251Cell25, strip251Cell26, strip251Cell27]⟩,
    ⟨⟨(4498146744319723/15000000000000000), (3/10)⟩, [strip251Cell23, strip251Cell24, strip251Cell25, strip251Cell26, strip251Cell27]⟩]⟩

theorem strip251Box3_checked : strip251Box3.check 15 = true := by decide +kernel

def strip251Box4 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-78749/100000), (39097/100000)⟩, (8641/50000), (89131/100000), (42033/100000), (6587/10000), (8641/50000), (5839/50000), (5522420587931441565326087183815667272810282413942913951593711/4396936122380888495670496608414396446264458078706200000000000), ⟨(4577361601/10000000000), (588325661/1250000000)⟩, ⟨(-46330057478089/125000000000000), (23001768368117/125000000000000)⟩⟩,
   [⟨⟨(251/840), (503/1680)⟩, [strip251Cell28, strip251Cell29, strip251Cell31, strip251Cell32, strip251Cell33]⟩,
    ⟨⟨(503/1680), (561955057478089/1875000000000000)⟩, [strip251Cell28, strip251Cell30, strip251Cell31, strip251Cell32, strip251Cell33]⟩,
    ⟨⟨(561955057478089/1875000000000000), (3/10)⟩, [strip251Cell30, strip251Cell31, strip251Cell32, strip251Cell33]⟩]⟩

theorem strip251Box4_checked : strip251Box4.check 15 = true := by decide +kernel

def strip251Box5 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(-78749/100000), (39097/100000)⟩, (4201/20000), (43429/50000), (12113/25000), (36517/50000), (4201/20000), (89/625), (42083/32000), ⟨(4577361601/10000000000), (2366449521/5000000000)⟩, ⟨(-186355533329229/500000000000000), (92521076922537/500000000000000)⟩⟩,
   [⟨⟨(251/840), (1339/4480)⟩, [strip251Cell34, strip251Cell36, strip251Cell37, strip251Cell46, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(1339/4480), (287/960)⟩, [strip251Cell34, strip251Cell36, strip251Cell38, strip251Cell46, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(287/960), (4019/13440)⟩, [strip251Cell34, strip251Cell36, strip251Cell39, strip251Cell46, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(4019/13440), (67/224)⟩, [strip251Cell34, strip251Cell36, strip251Cell40, strip251Cell46, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(67/224), (4021/13440)⟩, [strip251Cell34, strip251Cell41, strip251Cell42, strip251Cell47, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(4021/13440), (2011/6720)⟩, [strip251Cell34, strip251Cell41, strip251Cell43, strip251Cell47, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(2011/6720), (31429488733304603/105000000000000000)⟩, [strip251Cell34, strip251Cell41, strip251Cell44, strip251Cell47, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(31429488733304603/105000000000000000), (1341/4480)⟩, [strip251Cell35, strip251Cell41, strip251Cell44, strip251Cell47, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(1341/4480), (503/1680)⟩, [strip251Cell35, strip251Cell41, strip251Cell45, strip251Cell47, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(503/1680), (115/384)⟩, [strip251Cell35, strip251Cell48, strip251Cell49, strip251Cell58, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(115/384), (671/2240)⟩, [strip251Cell35, strip251Cell48, strip251Cell50, strip251Cell58, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(671/2240), (4027/13440)⟩, [strip251Cell35, strip251Cell48, strip251Cell51, strip251Cell58, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(4027/13440), (1007/3360)⟩, [strip251Cell35, strip251Cell48, strip251Cell52, strip251Cell58, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(1007/3360), (1343/4480)⟩, [strip251Cell35, strip251Cell53, strip251Cell54, strip251Cell59, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(1343/4480), (749618511109743/2500000000000000)⟩, [strip251Cell35, strip251Cell53, strip251Cell55, strip251Cell59, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(749618511109743/2500000000000000), (403/1344)⟩, [strip251Cell53, strip251Cell55, strip251Cell59, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(403/1344), (4031/13440)⟩, [strip251Cell53, strip251Cell56, strip251Cell59, strip251Cell60, strip251Cell61, strip251Cell62]⟩,
    ⟨⟨(4031/13440), (3/10)⟩, [strip251Cell53, strip251Cell57, strip251Cell59, strip251Cell60, strip251Cell61, strip251Cell62]⟩]⟩

theorem strip251Box5_checked : strip251Box5.check 15 = true := by decide +kernel

def strip251Box6 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(4887/12500), (156941/100000)⟩, (4881/25000), (43901/50000), (25267/50000), (76999/100000), (4881/25000), (1731/12500), (54466885942823859583836141587333970802126790256736010585191/43303672458537340506364624060270909484501923058200000000000), ⟨(4577361601/10000000000), (1180614247/2500000000)⟩, ⟨(22369566144087/125000000000000), (185286780538427/250000000000000)⟩⟩,
   [⟨⟨(251/840), (3/10)⟩, [strip251Cell63, strip251Cell64, strip251Cell65]⟩]⟩

theorem strip251Box6_checked : strip251Box6.check 15 = true := by decide +kernel

def strip251Box7 : CountCover :=
  ⟨⟨⟨(251/840), (3/10)⟩, ⟨(4887/12500), (156941/100000)⟩, (2507/10000), (84171/100000), (56003/100000), (82809/100000), (2507/10000), (859/5000), (295811067627551067985696316260335240154204416087122476086468356068747/237398975055839997149334753873133121107036838228827098818850000000000), ⟨(4577361601/10000000000), (4761442359/10000000000)⟩, ⟨(22369566144087/125000000000000), (747265525263819/1000000000000000)⟩⟩,
   [⟨⟨(251/840), (3/10)⟩, [strip251Cell66, strip251Cell67, strip251Cell68]⟩]⟩

theorem strip251Box7_checked : strip251Box7.check 15 = true := by decide +kernel

def strip251Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip251Box0, strip251Box0_checked⟩,
   ⟨strip251Box1, strip251Box1_checked⟩,
   ⟨strip251Box2, strip251Box2_checked⟩,
   ⟨strip251Box3, strip251Box3_checked⟩,
   ⟨strip251Box4, strip251Box4_checked⟩,
   ⟨strip251Box5, strip251Box5_checked⟩,
   ⟨strip251Box6, strip251Box6_checked⟩,
   ⟨strip251Box7, strip251Box7_checked⟩]

end Sharp.Step15.CountPlacement
