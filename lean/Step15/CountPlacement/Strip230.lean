module

public import Step15.Cover.Strip230

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip230Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(23/84), (11/40)⟩, ⟨(-3/4), (-1/2)⟩, strip230From0.certified 0 (by decide +kernel)⟩

def strip230Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(23/84), (11/40)⟩, ⟨(-1/2), (-3/8)⟩, strip230From0.certified 1 (by decide +kernel)⟩

def strip230Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(23/84), (11/40)⟩, ⟨(-3/8), (-5/16)⟩, strip230From0.certified 2 (by decide +kernel)⟩

def strip230Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(23/84), (11/40)⟩, ⟨(-5/16), (-1/4)⟩, strip230From0.certified 3 (by decide +kernel)⟩

def strip230Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(1027530828341/3750000000000), (11/40)⟩, ⟨(-1/4), 0⟩, strip230From0.certified 4 (by decide +kernel)⟩

def strip230Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(23/84), (11/40)⟩, ⟨(-3/4), (-1/2)⟩, strip230From0.certified 5 (by decide +kernel)⟩

def strip230Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(23/84), (11/40)⟩, ⟨(-1/2), (-3/8)⟩, strip230From0.certified 6 (by decide +kernel)⟩

def strip230Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(23/84), (11/40)⟩, ⟨(-3/8), (-1/4)⟩, strip230From0.certified 7 (by decide +kernel)⟩

def strip230Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(1027530828341/3750000000000), (11/40)⟩, ⟨(-1/4), 0⟩, strip230From0.certified 8 (by decide +kernel)⟩

def strip230Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From0.certified 9 (by decide +kernel)⟩

def strip230Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(23/84), (11/40)⟩, ⟨0, (1/4)⟩, strip230From0.certified 10 (by decide +kernel)⟩

def strip230Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(23/84), (11/40)⟩, ⟨(1/4), (1/2)⟩, strip230From0.certified 11 (by decide +kernel)⟩

def strip230Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(23/84), (8588733019749/31250000000000)⟩, ⟨(-1/2), (-1/4)⟩, strip230From0.certified 12 (by decide +kernel)⟩

def strip230Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(23/84), (11/40)⟩, ⟨(-1/4), 0⟩, strip230From0.certified 13 (by decide +kernel)⟩

def strip230Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(23/84), (11/40)⟩, ⟨0, (1/8)⟩, strip230From0.certified 14 (by decide +kernel)⟩

def strip230Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(23/84), (11/40)⟩, ⟨(1/8), (3/16)⟩, strip230From0.certified 15 (by decide +kernel)⟩

def strip230Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(23/84), (11/40)⟩, ⟨(-13/16), (-3/4)⟩, strip230From16.certified 0 (by decide +kernel)⟩

def strip230Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(23/84), (11/40)⟩, ⟨(-3/4), (-1/2)⟩, strip230From16.certified 1 (by decide +kernel)⟩

def strip230Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(23/84), (11/40)⟩, ⟨(-3/4), (-1/2)⟩, strip230From16.certified 2 (by decide +kernel)⟩

def strip230Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From16.certified 3 (by decide +kernel)⟩

def strip230Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(23/84), (461/1680)⟩, ⟨(-3/4), (-11/16)⟩, strip230From16.certified 4 (by decide +kernel)⟩

def strip230Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(461/1680), (11/40)⟩, ⟨(-3/4), (-11/16)⟩, strip230From16.certified 5 (by decide +kernel)⟩

def strip230Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(23/84), (11/40)⟩, ⟨(-11/16), (-5/8)⟩, strip230From16.certified 6 (by decide +kernel)⟩

def strip230Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(23/84), (11/40)⟩, ⟨(-5/8), (-1/2)⟩, strip230From16.certified 7 (by decide +kernel)⟩

def strip230Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(23/84), (11/40)⟩, ⟨(-1/2), 0⟩, strip230From16.certified 8 (by decide +kernel)⟩

def strip230Box0 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-85437/50000), (-80761/100000)⟩, (22537/100000), (86331/100000), (356/625), (85397/100000), (22537/100000), (2907/20000), (48533196771388613476941647870599434408573042583/36791629868923206889310155346836378350000000000), ⟨(1114781/2500000), (2315165581/5000000000)⟩, ⟨(-197800801743897/250000000000000), (-90030828341/250000000000)⟩⟩,
   [⟨⟨(23/84), (1027530828341/3750000000000)⟩, [strip230Cell0, strip230Cell1, strip230Cell2, strip230Cell3]⟩,
    ⟨⟨(1027530828341/3750000000000), (11/40)⟩, [strip230Cell0, strip230Cell1, strip230Cell2, strip230Cell3, strip230Cell4]⟩]⟩

theorem strip230Box0_checked : strip230Box0.check 15 = true := by decide +kernel

def strip230Box1 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-34409/20000), (-80761/100000)⟩, (2801/12500), (21647/25000), (2717/5000), (82017/100000), (2801/12500), (13687/100000), (342951509107835975571392266129030793031827150564418061607399/261115129738653096330139647634695331372922751724000000000000), ⟨(1114781/2500000), (462940241/1000000000)⟩, ⟨(-15929310752569/20000000000000), (-90030828341/250000000000)⟩⟩,
   [⟨⟨(23/84), (1027530828341/3750000000000)⟩, [strip230Cell5, strip230Cell6, strip230Cell7]⟩,
    ⟨⟨(1027530828341/3750000000000), (11/40)⟩, [strip230Cell5, strip230Cell6, strip230Cell7, strip230Cell8]⟩]⟩

theorem strip230Box1_checked : strip230Box1.check 15 = true := by decide +kernel

def strip230Box2 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-40381/50000), (7551/20000)⟩, (3891/25000), (5669/6250), (42877/100000), (67329/100000), (3891/25000), (4731/50000), (159794684136641205292284744376501825162011116741541906543197/120333331888153724113351537951471122498938168282400000000000), ⟨(1114781/2500000), (4579858077/10000000000)⟩, ⟨(-184939249007337/500000000000000), (34582508339427/200000000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell9, strip230Cell10, strip230Cell11]⟩]⟩

theorem strip230Box2_checked : strip230Box2.check 15 = true := by decide +kernel

def strip230Box3 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(-40381/50000), (7551/20000)⟩, (20197/100000), (87921/100000), (4763/10000), (72483/100000), (20197/100000), (6127/50000), (37643885511572314456082353470681670988846076320634435389393/28541101108716643907762486452218342492327906152250000000000), ⟨(1114781/2500000), (57668187/125000000)⟩, ⟨(-2328699059247/6250000000000), (435452480037/2500000000000)⟩⟩,
   [⟨⟨(23/84), (8588733019749/31250000000000)⟩, [strip230Cell12, strip230Cell13, strip230Cell14, strip230Cell15, strip230Cell16, strip230Cell17]⟩,
    ⟨⟨(8588733019749/31250000000000), (11/40)⟩, [strip230Cell13, strip230Cell14, strip230Cell15, strip230Cell16, strip230Cell17]⟩]⟩

theorem strip230Box3_checked : strip230Box3.check 15 = true := by decide +kernel

def strip230Box4 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(18877/50000), (15627/10000)⟩, (4621/20000), (17187/20000), (56987/100000), (17017/20000), (4621/20000), (14931/100000), (19363995242139196068563268360839269057362305993/14687270214808088803084299708012575580000000000), ⟨(1114781/2500000), (4634418339/10000000000)⟩, ⟨(21043720937/125000000000), (72422055383553/100000000000000)⟩⟩,
   [⟨⟨(23/84), (11/40)⟩, [strip230Cell18, strip230Cell19]⟩]⟩

theorem strip230Box4_checked : strip230Box4.check 15 = true := by decide +kernel

def strip230Box5 : CountCover :=
  ⟨⟨⟨(23/84), (11/40)⟩, ⟨(18877/50000), (15627/10000)⟩, (25199/100000), (8463/10000), (55513/100000), (2573/3125), (25199/100000), (15603/100000), (14776687786163471333817591423682998886957535489/11286732845774492712701000753850187587500000000), ⟨(1114781/2500000), (2324727583/5000000000)⟩, ⟨(21043720937/125000000000), (36328517939541/50000000000000)⟩⟩,
   [⟨⟨(23/84), (461/1680)⟩, [strip230Cell20, strip230Cell22, strip230Cell23, strip230Cell24]⟩,
    ⟨⟨(461/1680), (11/40)⟩, [strip230Cell21, strip230Cell22, strip230Cell23, strip230Cell24]⟩]⟩

theorem strip230Box5_checked : strip230Box5.check 15 = true := by decide +kernel

def strip230Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip230Box0, strip230Box0_checked⟩,
   ⟨strip230Box1, strip230Box1_checked⟩,
   ⟨strip230Box2, strip230Box2_checked⟩,
   ⟨strip230Box3, strip230Box3_checked⟩,
   ⟨strip230Box4, strip230Box4_checked⟩,
   ⟨strip230Box5, strip230Box5_checked⟩]

end Sharp.Step15.CountPlacement
