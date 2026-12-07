module

public import Step15.Cover.Strip271

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip271Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(271/840), (34/105)⟩, ⟨0, (1/8)⟩, strip271From0.certified 0 (by decide +kernel)⟩

def strip271Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(271/840), (181/560)⟩, ⟨(1/8), (3/16)⟩, strip271From0.certified 1 (by decide +kernel)⟩

def strip271Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(181/560), (34/105)⟩, ⟨(1/8), (3/16)⟩, strip271From0.certified 2 (by decide +kernel)⟩

def strip271Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(271/840), (34/105)⟩, ⟨(-13/16), (-3/4)⟩, strip271From0.certified 3 (by decide +kernel)⟩

def strip271Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(271/840), (34/105)⟩, ⟨(-3/4), (-1/2)⟩, strip271From0.certified 4 (by decide +kernel)⟩

def strip271Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(271/840), (34/105)⟩, ⟨0, (1/8)⟩, strip271From0.certified 5 (by decide +kernel)⟩

def strip271Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(271/840), (181/560)⟩, ⟨(1/8), (3/16)⟩, strip271From0.certified 6 (by decide +kernel)⟩

def strip271Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(181/560), (34/105)⟩, ⟨(1/8), (3/16)⟩, strip271From0.certified 7 (by decide +kernel)⟩

def strip271Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(271/840), (34/105)⟩, ⟨(-13/16), (-3/4)⟩, strip271From0.certified 8 (by decide +kernel)⟩

def strip271Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(271/840), (34/105)⟩, ⟨(-3/4), (-1/2)⟩, strip271From0.certified 9 (by decide +kernel)⟩

def strip271Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(271/840), (34/105)⟩, ⟨(-5/8), (-1/2)⟩, strip271From0.certified 10 (by decide +kernel)⟩

def strip271Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(271/840), (34/105)⟩, ⟨(-1/2), (-3/8)⟩, strip271From0.certified 11 (by decide +kernel)⟩

def strip271Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(271/840), (34/105)⟩, ⟨(-3/8), (-5/16)⟩, strip271From0.certified 12 (by decide +kernel)⟩

def strip271Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(271/840), (34/105)⟩, ⟨(-5/16), (-1/4)⟩, strip271From0.certified 13 (by decide +kernel)⟩

def strip271Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(271/840), (34/105)⟩, ⟨(-1/4), 0⟩, strip271From0.certified 14 (by decide +kernel)⟩

def strip271Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(271/840), (34/105)⟩, ⟨0, (1/8)⟩, strip271From0.certified 15 (by decide +kernel)⟩

def strip271Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(271/840), (34/105)⟩, ⟨0, (1/4)⟩, strip271From16.certified 0 (by decide +kernel)⟩

def strip271Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(271/840), (34/105)⟩, ⟨(1/4), (1/2)⟩, strip271From16.certified 1 (by decide +kernel)⟩

def strip271Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(1213171724276989/3750000000000000), (34/105)⟩, ⟨(-1/2), 0⟩, strip271From16.certified 2 (by decide +kernel)⟩

def strip271Box0 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(-40357/25000), (-77343/100000)⟩, (3931/25000), (44911/50000), (44503/100000), (13689/20000), (3931/25000), (6041/50000), (630641966177/525000000000), ⟨(4674783393/10000000000), (4789985207/10000000000)⟩, ⟨(-193309432998899/250000000000000), (-361561771964799/1000000000000000)⟩⟩,
   [⟨⟨(271/840), (181/560)⟩, [strip271Cell0, strip271Cell1, strip271Cell3, strip271Cell4]⟩,
    ⟨⟨(181/560), (34/105)⟩, [strip271Cell0, strip271Cell2, strip271Cell3, strip271Cell4]⟩]⟩

theorem strip271Box0_checked : strip271Box0.check 15 = true := by decide +kernel

def strip271Box1 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(-161159/100000), (-77343/100000)⟩, (431/2500), (1111/1250), (2849/6250), (69511/100000), (431/2500), (12761/100000), (1900032050894993858345213013147407758377961649111917734697003/1582360079077274220189465595533154592303345979570084375000000), ⟨(4674783393/10000000000), (1200130851/2500000000)⟩, ⟨(-193411887816309/250000000000000), (-361561771964799/1000000000000000)⟩⟩,
   [⟨⟨(271/840), (181/560)⟩, [strip271Cell5, strip271Cell6, strip271Cell8, strip271Cell9]⟩,
    ⟨⟨(181/560), (34/105)⟩, [strip271Cell5, strip271Cell7, strip271Cell8, strip271Cell9]⟩]⟩

theorem strip271Box1_checked : strip271Box1.check 15 = true := by decide +kernel

def strip271Box2 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(-2417/3125), (40033/100000)⟩, (11009/50000), (42871/50000), (49549/100000), (73433/100000), (11009/50000), (4097/25000), (407261314087073809194692407387198752290403800813194458349147265651949193/339677603108473153279591880050277279185260454195477579982054568750000000), ⟨(4674783393/10000000000), (2416793241/5000000000)⟩, ⟨(-5841389263497/15625000000000), (96751483816953/500000000000000)⟩⟩,
   [⟨⟨(271/840), (34/105)⟩, [strip271Cell10, strip271Cell11, strip271Cell12, strip271Cell13, strip271Cell14, strip271Cell15]⟩]⟩

theorem strip271Box2_checked : strip271Box2.check 15 = true := by decide +kernel

def strip271Box3 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(1251/3125), (135309/100000)⟩, (14859/100000), (2261/2500), (43153/100000), (66719/100000), (14859/100000), (1103/10000), (630641966177/525000000000), ⟨(4674783393/10000000000), (1195990479/2500000000)⟩, ⟨(5848154024643/31250000000000), (161828275723011/250000000000000)⟩⟩,
   [⟨⟨(271/840), (1213171724276989/3750000000000000)⟩, [strip271Cell16, strip271Cell17]⟩,
    ⟨⟨(1213171724276989/3750000000000000), (34/105)⟩, [strip271Cell16, strip271Cell17, strip271Cell18]⟩]⟩

theorem strip271Box3_checked : strip271Box3.check 15 = true := by decide +kernel

def strip271Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip271Box0, strip271Box0_checked⟩,
   ⟨strip271Box1, strip271Box1_checked⟩,
   ⟨strip271Box2, strip271Box2_checked⟩,
   ⟨strip271Box3, strip271Box3_checked⟩]

end Sharp.Step15.CountPlacement
