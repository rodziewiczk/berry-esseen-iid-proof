module

public import Step15.Cover.Strip233

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip233Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From0.certified 0 (by decide +kernel)⟩

def strip233Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(233/840), (39/140)⟩, ⟨(-1/2), (-3/8)⟩, strip233From0.certified 1 (by decide +kernel)⟩

def strip233Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(233/840), (39/140)⟩, ⟨(-3/8), (-5/16)⟩, strip233From0.certified 2 (by decide +kernel)⟩

def strip233Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(233/840), (39/140)⟩, ⟨(-5/16), (-1/4)⟩, strip233From0.certified 3 (by decide +kernel)⟩

def strip233Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(233/840), (39/140)⟩, ⟨(-1/4), 0⟩, strip233From0.certified 4 (by decide +kernel)⟩

def strip233Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From0.certified 5 (by decide +kernel)⟩

def strip233Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(233/840), (39/140)⟩, ⟨(-1/2), (-3/8)⟩, strip233From0.certified 6 (by decide +kernel)⟩

def strip233Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(233/840), (39/140)⟩, ⟨(-3/8), (-5/16)⟩, strip233From0.certified 7 (by decide +kernel)⟩

def strip233Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(233/840), (39/140)⟩, ⟨(-5/16), (-1/4)⟩, strip233From0.certified 8 (by decide +kernel)⟩

def strip233Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(233/840), (39/140)⟩, ⟨(-1/4), 0⟩, strip233From0.certified 9 (by decide +kernel)⟩

def strip233Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From0.certified 10 (by decide +kernel)⟩

def strip233Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(233/840), (39/140)⟩, ⟨0, (1/4)⟩, strip233From0.certified 11 (by decide +kernel)⟩

def strip233Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(233/840), (39/140)⟩, ⟨(1/4), (1/2)⟩, strip233From0.certified 12 (by decide +kernel)⟩

def strip233Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(233/840), (39/140)⟩, ⟨(-1/4), 0⟩, strip233From0.certified 13 (by decide +kernel)⟩

def strip233Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(233/840), (39/140)⟩, ⟨0, (1/8)⟩, strip233From0.certified 14 (by decide +kernel)⟩

def strip233Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(233/840), (39/140)⟩, ⟨(1/8), (3/16)⟩, strip233From0.certified 15 (by decide +kernel)⟩

def strip233Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(233/840), (467/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip233From16.certified 0 (by decide +kernel)⟩

def strip233Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(467/1680), (39/140)⟩, ⟨(-13/16), (-3/4)⟩, strip233From16.certified 1 (by decide +kernel)⟩

def strip233Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From16.certified 2 (by decide +kernel)⟩

def strip233Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From16.certified 3 (by decide +kernel)⟩

def strip233Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From16.certified 4 (by decide +kernel)⟩

def strip233Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(233/840), (39/140)⟩, ⟨(-11/16), (-5/8)⟩, strip233From16.certified 5 (by decide +kernel)⟩

def strip233Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(233/840), (39/140)⟩, ⟨(-5/8), (-1/2)⟩, strip233From16.certified 6 (by decide +kernel)⟩

def strip233Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From16.certified 7 (by decide +kernel)⟩

def strip233Box0 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-170191/100000), (-15931/20000)⟩, (22649/100000), (43087/50000), (56773/100000), (85131/100000), (22649/100000), (3709/25000), (8586393746975465317029996071059851906767133183013/6559364913451025905950923434551649201635000000000), ⟨(895412217/2000000000), (2324159639/5000000000)⟩, ⟨(-395551053121049/500000000000000), (-14264812029027/40000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell0, strip233Cell1, strip233Cell2, strip233Cell3, strip233Cell4]⟩]⟩

theorem strip233Box0_checked : strip233Box0.check 15 = true := by decide +kernel

def strip233Box1 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-85297/50000), (-15931/20000)⟩, (5673/25000), (8631/10000), (27447/50000), (16507/20000), (5673/25000), (2819/20000), (1048980628374894985110514805661955278727057714767/805146943836540908257747128857302829465000000000), ⟨(895412217/2000000000), (4648627623/10000000000)⟩, ⟨(-396513990359031/500000000000000), (-14264812029027/40000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell5, strip233Cell6, strip233Cell7, strip233Cell8, strip233Cell9]⟩]⟩

theorem strip233Box1_checked : strip233Box1.check 15 = true := by decide +kernel

def strip233Box2 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-9957/12500), (9623/25000)⟩, (502/3125), (5647/6250), (43573/100000), (34123/50000), (502/3125), (311/3125), (4684345690631378474525708153051743416320937311367253386251233/3557931731771609811561309768463314495514468946696160000000000), ⟨(895412217/2000000000), (920171117/2000000000)⟩, ⟨(-9162143811969/25000000000000), (8854806658891/50000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell10, strip233Cell11, strip233Cell12]⟩]⟩

theorem strip233Box2_checked : strip233Box2.check 15 = true := by decide +kernel

def strip233Box3 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-9957/12500), (9623/25000)⟩, (5203/25000), (21863/25000), (24167/50000), (36589/50000), (5203/25000), (12857/100000), (1101179457853704274041830292105745049353727923386978917537533/842048368141113634165861593184117852640431920173722500000000), ⟨(895412217/2000000000), (4635127339/10000000000)⟩, ⟨(-46151962914423/125000000000000), (44603830383197/250000000000000)⟩⟩,
   [⟨⟨(233/840), (467/1680)⟩, [strip233Cell13, strip233Cell14, strip233Cell15, strip233Cell16, strip233Cell18]⟩,
    ⟨⟨(467/1680), (39/140)⟩, [strip233Cell13, strip233Cell14, strip233Cell15, strip233Cell17, strip233Cell18]⟩]⟩

theorem strip233Box3_checked : strip233Box3.check 15 = true := by decide +kernel

def strip233Box4 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(38491/100000), (156639/100000)⟩, (22649/100000), (43087/50000), (56529/100000), (84583/100000), (22649/100000), (14821/100000), (8586393746975465317029996071059851906767133183013/6559364913451025905950923434551649201635000000000), ⟨(895412217/2000000000), (2324159639/5000000000)⟩, ⟨(34465311644547/200000000000000), (364054041693321/500000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell19, strip233Cell20]⟩]⟩

theorem strip233Box4_checked : strip233Box4.check 15 = true := by decide +kernel

def strip233Box5 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(38491/100000), (156639/100000)⟩, (25451/100000), (84399/100000), (5597/10000), (10367/12500), (25451/100000), (3201/20000), (518014419170046393297821060206653411883316621337/398795062781578342217217010962067827302500000000), ⟨(895412217/2000000000), (4668369321/10000000000)⟩, ⟨(34465311644547/200000000000000), (731248702072119/1000000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell21, strip233Cell22, strip233Cell23]⟩]⟩

theorem strip233Box5_checked : strip233Box5.check 15 = true := by decide +kernel

def strip233Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip233Box0, strip233Box0_checked⟩,
   ⟨strip233Box1, strip233Box1_checked⟩,
   ⟨strip233Box2, strip233Box2_checked⟩,
   ⟨strip233Box3, strip233Box3_checked⟩,
   ⟨strip233Box4, strip233Box4_checked⟩,
   ⟨strip233Box5, strip233Box5_checked⟩]

end Sharp.Step15.CountPlacement
