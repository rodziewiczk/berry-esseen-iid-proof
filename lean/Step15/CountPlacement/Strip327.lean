module

public import Step15.Cover.Strip327

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip327Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 0 (by decide +kernel)⟩

def strip327Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 1 (by decide +kernel)⟩

def strip327Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(109/280), (41/105)⟩, ⟨(-1/2), 0⟩, strip327From0.certified 2 (by decide +kernel)⟩

def strip327Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 3 (by decide +kernel)⟩

def strip327Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(109/280), (41/105)⟩, ⟨0, (1/2)⟩, strip327From0.certified 4 (by decide +kernel)⟩

def strip327Box0 : CountCover :=
  ⟨⟨⟨(109/280), (41/105)⟩, ⟨(-127049/100000), (-15209/20000)⟩, (1299/20000), (3809/4000), (2117/6250), (48821/100000), (1299/20000), (31/500), (563884889/525000000), ⟨(975176593/2000000000), (2461374287/5000000000)⟩, ⟨(-312715141789063/500000000000000), (-14831460802937/40000000000000)⟩⟩,
   [⟨⟨(109/280), (41/105)⟩, [strip327Cell0]⟩]⟩

theorem strip327Box0_checked : strip327Box0.check 15 = true := by decide +kernel

def strip327Box1 : CountCover :=
  ⟨⟨⟨(109/280), (41/105)⟩, ⟨(-38023/50000), (40899/100000)⟩, (9811/100000), (46379/50000), (8983/25000), (51651/100000), (9811/100000), (4683/50000), (563884889/525000000), ⟨(975176593/2000000000), (4945151179/10000000000)⟩, ⟨(-188029483279117/500000000000000), (202251738069921/1000000000000000)⟩⟩,
   [⟨⟨(109/280), (41/105)⟩, [strip327Cell1, strip327Cell2, strip327Cell3]⟩]⟩

theorem strip327Box1_checked : strip327Box1.check 15 = true := by decide +kernel

def strip327Box2 : CountCover :=
  ⟨⟨⟨(109/280), (41/105)⟩, ⟨(20449/50000), (11511/12500)⟩, (5699/100000), (47859/50000), (32379/100000), (47509/100000), (5699/100000), (5479/100000), (563884889/525000000), ⟨(975176593/2000000000), (4917355677/10000000000)⟩, ⟨(19941386150257/100000000000000), (56603681197947/125000000000000)⟩⟩,
   [⟨⟨(109/280), (41/105)⟩, [strip327Cell4]⟩]⟩

theorem strip327Box2_checked : strip327Box2.check 15 = true := by decide +kernel

def strip327Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip327Box0, strip327Box0_checked⟩,
   ⟨strip327Box1, strip327Box1_checked⟩,
   ⟨strip327Box2, strip327Box2_checked⟩]

end Sharp.Step15.CountPlacement
