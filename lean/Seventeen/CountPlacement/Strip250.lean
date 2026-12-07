module

public import Seventeen.Cover.Strip250

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip250Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(25/84), (251/840)⟩, ⟨(1/4), (1/2)⟩, strip250From0.certified 0 (by decide +kernel)⟩

def strip250Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 1 (by decide +kernel)⟩

def strip250Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 2 (by decide +kernel)⟩

def strip250Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(25/84), (251/840)⟩, ⟨0, (1/8)⟩, strip250From0.certified 3 (by decide +kernel)⟩

def strip250Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(25/84), (251/840)⟩, ⟨(1/8), (3/16)⟩, strip250From0.certified 4 (by decide +kernel)⟩

def strip250Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(25/84), (251/840)⟩, ⟨(-13/16), (-3/4)⟩, strip250From0.certified 5 (by decide +kernel)⟩

def strip250Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(25/84), (251/840)⟩, ⟨0, (1/2)⟩, strip250From0.certified 6 (by decide +kernel)⟩

def strip250Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 7 (by decide +kernel)⟩

def strip250Box0 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-163259/100000), (-75731/100000)⟩, (15607/100000), (18309/20000), (8653/20000), (68427/100000), (15607/100000), (10457/100000), (1308503131407594537154689466724970779276667240319/1036918801428848943995600574525457293570000000000), ⟨(1143027641/2500000000), (584571131/1250000000)⟩, ⟨(-95436498275929/125000000000000), (-86562626280571/250000000000000)⟩⟩,
   [⟨⟨(25/84), (251/840)⟩, [strip250Cell0, strip250Cell1]⟩]⟩

theorem strip250Box0_checked : strip250Box0.check 17 = true := by decide +kernel

def strip250Box1 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-18933/25000), (35401/100000)⟩, (4699/25000), (22443/25000), (11357/25000), (34981/50000), (4699/25000), (63/500), (6543664748007576399964141268126234653446540651914355336501/5195866664719384996983510479536445562065174022280000000000), ⟨(1143027641/2500000000), (2348291203/5000000000)⟩, ⟨(-44460197346399/125000000000000), (83131856877403/500000000000000)⟩⟩,
   [⟨⟨(25/84), (251/840)⟩, [strip250Cell2, strip250Cell3, strip250Cell4, strip250Cell5]⟩]⟩

theorem strip250Box1_checked : strip250Box1.check 17 = true := by decide +kernel

def strip250Box2 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(177/500), (12651/10000)⟩, (737/6250), (93543/100000), (19609/50000), (64551/100000), (737/6250), (8009/100000), (267262907281633863714130254524447063470427201161787/211225461492772633168123193723236899986360000000000), ⟨(1143027641/2500000000), (581564247/1250000000)⟩, ⟨(202315892457/1250000000000), (7357369288797/12500000000000)⟩⟩,
   [⟨⟨(25/84), (251/840)⟩, [strip250Cell6, strip250Cell7]⟩]⟩

theorem strip250Box2_checked : strip250Box2.check 17 = true := by decide +kernel

def strip250Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip250Box0, strip250Box0_checked⟩,
   ⟨strip250Box1, strip250Box1_checked⟩,
   ⟨strip250Box2, strip250Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
