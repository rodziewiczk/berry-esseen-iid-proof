module

public import Step15.Cover.Strip331

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip331Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(331/840), (83/210)⟩, ⟨0, (1/2)⟩, strip331From0.certified 0 (by decide +kernel)⟩

def strip331Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(331/840), (83/210)⟩, ⟨(-1/2), 0⟩, strip331From0.certified 1 (by decide +kernel)⟩

def strip331Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(331/840), (83/210)⟩, ⟨(-1/2), 0⟩, strip331From0.certified 2 (by decide +kernel)⟩

def strip331Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(331/840), (83/210)⟩, ⟨0, (1/2)⟩, strip331From0.certified 3 (by decide +kernel)⟩

def strip331Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(331/840), (83/210)⟩, ⟨0, (1/2)⟩, strip331From0.certified 4 (by decide +kernel)⟩

def strip331Box0 : CountCover :=
  ⟨⟨⟨(331/840), (83/210)⟩, ⟨(-120143/100000), (-15209/20000)⟩, (5409/100000), (95943/100000), (261/800), (23453/50000), (5409/100000), (1313/25000), (373658984057/350000000000), ⟨(977290321/2000000000), (19703033/40000000)⟩, ⟨(-2367181493719/4000000000000), (-14863608492089/40000000000000)⟩⟩,
   [⟨⟨(331/840), (83/210)⟩, [strip331Cell0, strip331Cell1]⟩]⟩

theorem strip331Box0_checked : strip331Box0.check 15 = true := by decide +kernel

def strip331Box1 : CountCover :=
  ⟨⟨⟨(331/840), (83/210)⟩, ⟨(-38023/50000), (40899/100000)⟩, (11369/100000), (45913/50000), (4867/12500), (273/500), (11369/100000), (11017/100000), (373658984057/350000000000), ⟨(977290321/2000000000), (1241481667/2500000000)⟩, ⟨(-47204857424341/125000000000000), (50775358698633/250000000000000)⟩⟩,
   [⟨⟨(331/840), (83/210)⟩, [strip331Cell2, strip331Cell3]⟩]⟩

theorem strip331Box1_checked : strip331Box1.check 15 = true := by decide +kernel

def strip331Box2 : CountCover :=
  ⟨⟨⟨(331/840), (83/210)⟩, ⟨(20449/50000), (563/625)⟩, (167/3125), (23987/25000), (16049/50000), (23267/50000), (167/3125), (5213/100000), (373658984057/350000000000), ⟨(977290321/2000000000), (2462659183/5000000000)⟩, ⟨(19984609774129/100000000000000), (1386477120029/3125000000000)⟩⟩,
   [⟨⟨(331/840), (83/210)⟩, [strip331Cell4]⟩]⟩

theorem strip331Box2_checked : strip331Box2.check 15 = true := by decide +kernel

def strip331Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip331Box0, strip331Box0_checked⟩,
   ⟨strip331Box1, strip331Box1_checked⟩,
   ⟨strip331Box2, strip331Box2_checked⟩]

end Sharp.Step15.CountPlacement
