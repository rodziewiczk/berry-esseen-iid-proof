module

public import Step16.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip241

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (241/840), (23/80), (-25/32), (-922980909/1250000000), (18103866991/10000000000), (-953125000/4525966747), 2⟩],
   [⟨5, (241/840), (23/80), (-3/4), (-1764026277/2500000000), (18103866991/10000000000), (-875000000/4525966747), 2⟩],
   (-42001635339546254396623656049045785017/64091690406252038491171875000000000000)⟩

theorem checked19 : input19.check 16 strip241Cell19 strip241Box3.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (23/80), (121/420), (-25/32), (-7389914887/10000000000), (9057513387/5000000000), (-20515625000/95103890553), 2⟩],
   [⟨5, (23/80), (121/420), (-3/4), (-882887893/1250000000), (9057513387/5000000000), (-18875000000/95103890553), 2⟩],
   (-2058623970420861229205353792610632833/3061088122443363830937500000000000000)⟩

theorem checked20 : input20.check 16 strip241Cell20 strip241Box3.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (241/840), (121/420), (-3/4), (-7163332907/10000000000), (9057513387/5000000000), (-18875000000/95103890553), 2⟩],
   [⟨5, (241/840), (121/420), (-1/2), (-564172279/1250000000), (9057513387/5000000000), (-5750000000/95103890553), 2⟩],
   (-563124167160187500000/3235848935599462218913)⟩

theorem checked21 : input21.check 16 strip241Cell21 strip241Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (241/840), (121/420), (-1/2), (-564172279/1250000000), (9057513387/5000000000), (-5750000000/95103890553), 2⟩],
   [⟨5, (241/840), (121/420), (-1/4), (-1841255387/10000000000), (9057513387/5000000000), (14750000000000000000000/190207781148047551945287), 2⟩],
   (224529060000000/652959900609673)⟩

theorem checked22 : input22.check 16 strip241Cell22 strip241Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (241/840), (121/420), (-1/4), (-1841255387/10000000000), (9057513387/5000000000), (14750000000000000000000/190207781148047551945287), 2⟩],
   [⟨5, (241/840), (121/420), 0, (160120891/2000000000), (9057513387/5000000000), (41000000000000000000000/190207781148047551945287), 3⟩],
   (143415395411520146859/408099937881045625000)⟩

theorem checked23 : input23.check 16 strip241Cell23 strip241Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip241Box3.domain 16)
  | 19 => some ⟨strip241Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip241Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip241Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip241Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip241Cell23, input23.certify checked23⟩
  | _ => none

theorem covers3 : strip241Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip241
