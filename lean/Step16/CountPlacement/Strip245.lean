module

public import Step16.Cover.Strip245

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip245Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 0 (by decide +kernel)⟩

def strip245Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/8)⟩, strip245From0.certified 1 (by decide +kernel)⟩

def strip245Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(7/24), (41/140)⟩, ⟨(1/8), (3/16)⟩, strip245From0.certified 2 (by decide +kernel)⟩

def strip245Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(7/24), (41/140)⟩, ⟨(-13/16), (-3/4)⟩, strip245From0.certified 3 (by decide +kernel)⟩

def strip245Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From0.certified 4 (by decide +kernel)⟩

def strip245Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 5 (by decide +kernel)⟩

def strip245Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(7/24), (41/140)⟩, ⟨0, (1/8)⟩, strip245From0.certified 6 (by decide +kernel)⟩

def strip245Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(7/24), (491/1680)⟩, ⟨(1/8), (3/16)⟩, strip245From0.certified 7 (by decide +kernel)⟩

def strip245Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(491/1680), (41/140)⟩, ⟨(1/8), (3/16)⟩, strip245From0.certified 8 (by decide +kernel)⟩

def strip245Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(7/24), (491/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip245From0.certified 9 (by decide +kernel)⟩

def strip245Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(491/1680), (41/140)⟩, ⟨(-13/16), (-3/4)⟩, strip245From0.certified 10 (by decide +kernel)⟩

def strip245Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From0.certified 11 (by decide +kernel)⟩

def strip245Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(7/24), (3503849674708453/12000000000000000)⟩, ⟨(-23/32), (-11/16)⟩, strip245From0.certified 12 (by decide +kernel)⟩

def strip245Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(3503849674708453/12000000000000000), (584616558236151/2000000000000000)⟩, ⟨(-23/32), (-11/16)⟩, strip245From0.certified 13 (by decide +kernel)⟩

def strip245Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(7/24), (491/1680)⟩, ⟨(-11/16), (-5/8)⟩, strip245From0.certified 14 (by decide +kernel)⟩

def strip245Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(491/1680), (41/140)⟩, ⟨(-11/16), (-5/8)⟩, strip245From0.certified 15 (by decide +kernel)⟩

def strip245Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(7/24), (41/140)⟩, ⟨(-5/8), (-1/2)⟩, strip245From16.certified 0 (by decide +kernel)⟩

def strip245Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), (-3/8)⟩, strip245From16.certified 1 (by decide +kernel)⟩

def strip245Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/8), (-5/16)⟩, strip245From16.certified 2 (by decide +kernel)⟩

def strip245Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(7/24), (41/140)⟩, ⟨(-5/16), (-1/4)⟩, strip245From16.certified 3 (by decide +kernel)⟩

def strip245Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/4), 0⟩, strip245From16.certified 4 (by decide +kernel)⟩

def strip245Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From16.certified 5 (by decide +kernel)⟩

def strip245Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(7/24), (41/140)⟩, ⟨0, (1/4)⟩, strip245From16.certified 6 (by decide +kernel)⟩

def strip245Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(7/24), (41/140)⟩, ⟨(1/4), (1/2)⟩, strip245From16.certified 7 (by decide +kernel)⟩

def strip245Box0 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-83287/50000), (-77291/100000)⟩, (16171/100000), (90739/100000), (9197/20000), (721/1000), (16171/100000), (5471/50000), (32709873094799104681460786974847773073235200757115490086594823/25569937788580284136830123277550522711507547068143200000000000), ⟨(2272648357/5000000000), (2330229129/5000000000)⟩, ⟨(-194077793467023/250000000000000), (-175655264160887/500000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell0, strip245Cell1, strip245Cell2, strip245Cell3, strip245Cell4]⟩]⟩

theorem strip245Box0_checked : strip245Box0.check 16 = true := by decide +kernel

def strip245Box1 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-33639/20000), (-77291/100000)⟩, (18627/100000), (89409/100000), (6003/12500), (18517/25000), (18627/100000), (12091/100000), (59395145892972099631726259820326134949004258969572073350756321/46678255284877278496712169379097697594555381953221400000000000), ⟨(2272648357/5000000000), (2338448801/5000000000)⟩, ⟨(-78663079216839/100000000000000), (-175655264160887/500000000000000)⟩⟩,
   [⟨⟨(7/24), (491/1680)⟩, [strip245Cell5, strip245Cell6, strip245Cell7, strip245Cell9, strip245Cell11]⟩,
    ⟨⟨(491/1680), (41/140)⟩, [strip245Cell5, strip245Cell6, strip245Cell8, strip245Cell10, strip245Cell11]⟩]⟩

theorem strip245Box1_checked : strip245Box1.check 16 = true := by decide +kernel

def strip245Box2 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-19323/25000), (36093/100000)⟩, (12177/50000), (42893/50000), (53133/100000), (39147/50000), (12177/50000), (8131/50000), (246995990456721929366667574800368548217583943037211331/194870328917434113676002714848362800960773060078125000), ⟨(2272648357/5000000000), (2357504437/5000000000)⟩, ⟨(-45554058236151/125000000000000), (85089407644641/500000000000000)⟩⟩,
   [⟨⟨(7/24), (3503849674708453/12000000000000000)⟩, [strip245Cell12, strip245Cell14, strip245Cell16, strip245Cell17, strip245Cell18, strip245Cell19, strip245Cell20]⟩,
    ⟨⟨(3503849674708453/12000000000000000), (491/1680)⟩, [strip245Cell13, strip245Cell14, strip245Cell16, strip245Cell17, strip245Cell18, strip245Cell19, strip245Cell20]⟩,
    ⟨⟨(491/1680), (584616558236151/2000000000000000)⟩, [strip245Cell13, strip245Cell15, strip245Cell16, strip245Cell17, strip245Cell18, strip245Cell19, strip245Cell20]⟩,
    ⟨⟨(584616558236151/2000000000000000), (41/140)⟩, [strip245Cell15, strip245Cell16, strip245Cell17, strip245Cell18, strip245Cell19, strip245Cell20]⟩]⟩

theorem strip245Box2_checked : strip245Box2.check 16 = true := by decide +kernel

def strip245Box3 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(9023/25000), (37369/25000)⟩, (19343/100000), (44489/50000), (48667/100000), (37271/50000), (19343/100000), (2517/20000), (789715349839421535528335989770736719010926878880019246168619/620985340786677925170435043322516252162356128603350000000000), ⟨(2272648357/5000000000), (292604957/625000000)⟩, ⟨(20506106125211/125000000000000), (10934354638133/15625000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell21, strip245Cell22, strip245Cell23]⟩]⟩

theorem strip245Box3_checked : strip245Box3.check 16 = true := by decide +kernel

def strip245Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip245Box0, strip245Box0_checked⟩,
   ⟨strip245Box1, strip245Box1_checked⟩,
   ⟨strip245Box2, strip245Box2_checked⟩,
   ⟨strip245Box3, strip245Box3_checked⟩]

end Sharp.Step16.CountPlacement
