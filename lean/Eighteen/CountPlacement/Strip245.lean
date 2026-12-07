module

public import Eighteen.Cover.Strip245

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip245Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/4), (-1/2)⟩, strip245From0.certified 0 (by decide +kernel)⟩

def strip245Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), (-3/8)⟩, strip245From0.certified 1 (by decide +kernel)⟩

def strip245Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(7/24), (41/140)⟩, ⟨(-3/8), (-1/4)⟩, strip245From0.certified 2 (by decide +kernel)⟩

def strip245Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/4), 0⟩, strip245From0.certified 3 (by decide +kernel)⟩

def strip245Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 4 (by decide +kernel)⟩

def strip245Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(7/24), (41/140)⟩, ⟨0, (1/8)⟩, strip245From0.certified 5 (by decide +kernel)⟩

def strip245Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(7/24), (41/140)⟩, ⟨(1/8), (3/16)⟩, strip245From0.certified 6 (by decide +kernel)⟩

def strip245Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(7/24), (41/140)⟩, ⟨(3/16), (1/4)⟩, strip245From0.certified 7 (by decide +kernel)⟩

def strip245Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(7/24), (41/140)⟩, ⟨(1/4), (1/2)⟩, strip245From0.certified 8 (by decide +kernel)⟩

def strip245Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(7/24), (41/140)⟩, ⟨0, (1/2)⟩, strip245From0.certified 9 (by decide +kernel)⟩

def strip245Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(7/24), (41/140)⟩, ⟨(-1/2), 0⟩, strip245From0.certified 10 (by decide +kernel)⟩

def strip245Box0 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-183953/100000), (-37869/50000)⟩, (22063/100000), (8883/10000), (4857/10000), (3697/5000), (22063/100000), (569/4000), (135290933360811705836218549372567972952084210883012108854807/106475774451282520842857505477768968817181648524800000000000), ⟨(2272648357/5000000000), (936694313/2000000000)⟩, ⟨(-172307728959289/200000000000000), (-86062920631233/250000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell0, strip245Cell1, strip245Cell2, strip245Cell3]⟩]⟩

theorem strip245Box0_checked : strip245Box0.check 18 = true := by decide +kernel

def strip245Box1 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(-75739/100000), (8119/25000)⟩, (16453/100000), (91639/100000), (10663/25000), (33719/50000), (16453/100000), (269/2500), (28794630083043064996863853847554886492000748332694994632114419/22529590152433014471608417741022126444519906171374600000000000), ⟨(2272648357/5000000000), (4650079487/10000000000)⟩, ⟨(-352192370265893/1000000000000000), (37753995354953/250000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell4, strip245Cell5, strip245Cell6, strip245Cell7, strip245Cell8]⟩]⟩

theorem strip245Box1_checked : strip245Box1.check 18 = true := by decide +kernel

def strip245Box2 : CountCover :=
  ⟨⟨⟨(7/24), (41/140)⟩, ⟨(1299/4000), (63891/50000)⟩, (11519/100000), (47081/50000), (39283/100000), (16189/25000), (11519/100000), (7617/100000), (546362739339197368202210697761916316663402579468751/426252238353190886484008800697508373727150000000000), ⟨(2272648357/5000000000), (4620511673/10000000000)⟩, ⟨(2952170215743/20000000000000), (295209111299643/500000000000000)⟩⟩,
   [⟨⟨(7/24), (41/140)⟩, [strip245Cell9, strip245Cell10]⟩]⟩

theorem strip245Box2_checked : strip245Box2.check 18 = true := by decide +kernel

def strip245Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip245Box0, strip245Box0_checked⟩,
   ⟨strip245Box1, strip245Box1_checked⟩,
   ⟨strip245Box2, strip245Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
