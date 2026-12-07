module

public import Seventeen.Cover.Strip245

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip245Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(7/24), (41/140)⟩, ⟨(-13/16), (-3/4)⟩, strip245From0.certified 0 (by decide +kernel)⟩

def strip245Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From0.certified 1 (by decide +kernel)⟩

def strip245Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 2 (by decide +kernel)⟩

def strip245Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 3 (by decide +kernel)⟩

def strip245Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(7/24), (41/140)⟩, ⟨0, (1/4)⟩, strip245From0.certified 4 (by decide +kernel)⟩

def strip245Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(7/24), (41/140)⟩, ⟨0, (1/2)⟩, strip245From0.certified 5 (by decide +kernel)⟩

def strip245Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 6 (by decide +kernel)⟩

def strip245Box0 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-32727/20000), (-76129/100000)⟩, (16319/100000), (3651/4000), (44489/100000), (70019/100000), (16319/100000), (133/1250), (65987584396198629023030507245314460579539127319207/51681319366097213070354329751614655073550000000000), ⟨(2272648357/5000000000), (2327505363/5000000000)⟩, ⟨(-76172268014901/100000000000000), (-173014446770053/500000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell0, strip245Cell1, strip245Cell2]⟩]⟩

theorem strip245Box0_checked : strip245Box0.check 17 = true := by decide +kernel

def strip245Box1 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-7613/10000), (7027/20000)⟩, (4843/25000), (17913/20000), (46651/100000), (17841/25000), (4843/25000), (6369/50000), (2506812568540425958968611479201979746924023600589192726737817/1966616917630651191601922231876381949913061939349050000000000), ⟨(2272648357/5000000000), (46742607/100000000)⟩, ⟨(-355851467091/1000000000000), (328460299389/2000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell3, strip245Cell4]⟩]⟩

theorem strip245Box1_checked : strip245Box1.check 17 = true := by decide +kernel

def strip245Box2 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(17567/50000), (65251/50000)⟩, (1569/12500), (18647/20000), (40537/100000), (66139/100000), (1569/12500), (8281/100000), (1610203802008936621337094143305306404828321526499733/1257084113988765071089412335351548559130950000000000), ⟨(2272648357/5000000000), (4631148521/10000000000)⟩, ⟨(39923613687419/250000000000000), (302187072143771/500000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell5, strip245Cell6]⟩]⟩

theorem strip245Box2_checked : strip245Box2.check 17 = true := by decide +kernel

def strip245Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip245Box0, strip245Box0_checked⟩,
   ⟨strip245Box1, strip245Box1_checked⟩,
   ⟨strip245Box2, strip245Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
