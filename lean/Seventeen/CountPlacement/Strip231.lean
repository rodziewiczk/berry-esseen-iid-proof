module

public import Seventeen.Cover.Strip231

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip231Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From0.certified 0 (by decide +kernel)⟩

def strip231Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(11/40), (29/105)⟩, ⟨0, (1/8)⟩, strip231From0.certified 1 (by decide +kernel)⟩

def strip231Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(11/40), (29/105)⟩, ⟨(1/8), (3/16)⟩, strip231From0.certified 2 (by decide +kernel)⟩

def strip231Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(11/40), (29/105)⟩, ⟨(-13/16), (-3/4)⟩, strip231From0.certified 3 (by decide +kernel)⟩

def strip231Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(11/40), (29/105)⟩, ⟨(-3/4), (-1/2)⟩, strip231From0.certified 4 (by decide +kernel)⟩

def strip231Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(11/40), (29/105)⟩, ⟨(-3/4), (-5/8)⟩, strip231From0.certified 5 (by decide +kernel)⟩

def strip231Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(11/40), (29/105)⟩, ⟨(-5/8), (-1/2)⟩, strip231From0.certified 6 (by decide +kernel)⟩

def strip231Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), (-1/4)⟩, strip231From0.certified 7 (by decide +kernel)⟩

def strip231Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/4), 0⟩, strip231From0.certified 8 (by decide +kernel)⟩

def strip231Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From0.certified 9 (by decide +kernel)⟩

def strip231Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(11/40), (29/105)⟩, ⟨0, (1/2)⟩, strip231From0.certified 10 (by decide +kernel)⟩

def strip231Box0 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-21167/12500), (-38947/50000)⟩, (2209/12500), (5679/6250), (47673/100000), (74187/100000), (2209/12500), (1071/10000), (92223281575732927169334403608759861440576385233542859778367799/69735069749537633474435419134527867979306150278618100000000000), ⟨(2232571387/5000000000), (4585897853/10000000000)⟩, ⟨(-97069699854451/125000000000000), (-86951957809489/250000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell0, strip231Cell1, strip231Cell2, strip231Cell3, strip231Cell4]⟩]⟩

theorem strip231Box0_checked : strip231Box0.check 17 = true := by decide +kernel

def strip231Box1 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-15579/20000), (33959/100000)⟩, (21627/100000), (44333/50000), (25373/50000), (75889/100000), (21627/100000), (1661/12500), (95605466108981634471526826965771704117920339776412323543498159/72543618744949561755782577732227116986386446327517100000000000), ⟨(2232571387/5000000000), (2305596787/5000000000)⟩, ⟨(-35918892344673/100000000000000), (78295761289733/500000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell5, strip231Cell6, strip231Cell7, strip231Cell8]⟩]⟩

theorem strip231Box1_checked : strip231Box1.check 17 = true := by decide +kernel

def strip231Box2 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(16979/50000), (36453/25000)⟩, (7921/50000), (45909/50000), (45649/100000), (4497/6250), (7921/50000), (4793/50000), (17294846156195223008074417104205971931667582796257191/13052128855728306943121950819571136192200400000000000), ⟨(2232571387/5000000000), (4574146047/10000000000)⟩, ⟨(37906829579873/250000000000000), (166741345851291/250000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell9, strip231Cell10]⟩]⟩

theorem strip231Box2_checked : strip231Box2.check 17 = true := by decide +kernel

def strip231Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip231Box0, strip231Box0_checked⟩,
   ⟨strip231Box1, strip231Box1_checked⟩,
   ⟨strip231Box2, strip231Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
