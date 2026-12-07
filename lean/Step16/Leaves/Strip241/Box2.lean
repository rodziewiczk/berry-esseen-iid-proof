module

public import Step16.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip241

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (241/840), (23/80), (-25/32), (-922980909/1250000000), (18103866991/10000000000), (-953125000/4525966747), 2⟩],
   [⟨5, (241/840), (23/80), (-3/4), (-1764026277/2500000000), (18103866991/10000000000), (-875000000/4525966747), 2⟩],
   (-420009626838836163174681525902806937/641643384995769574427734375000000000)⟩

theorem checked14 : input14.check 16 strip241Cell14 strip241Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (23/80), (121/420), (-25/32), (-7389914887/10000000000), (9057513387/5000000000), (-20515625000/95103890553), 2⟩],
   [⟨5, (23/80), (121/420), (-3/4), (-882887893/1250000000), (9057513387/5000000000), (-18875000000/95103890553), 2⟩],
   (-20585910432205922323236158610626913/30645538489632534438476562500000000)⟩

theorem checked15 : input15.check 16 strip241Cell15 strip241Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (241/840), (121/420), (-3/4), (-7163332907/10000000000), (9057513387/5000000000), (-18875000000/95103890553), 2⟩],
   [⟨5, (241/840), (121/420), (-1/2), (-564172279/1250000000), (9057513387/5000000000), (-5750000000/95103890553), 2⟩],
   (-360399466982520000000/2073288015471240161071)⟩

theorem checked16 : input16.check 16 strip241Cell16 strip241Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (241/840), (121/420), (-1/2), (-564172279/1250000000), (9057513387/5000000000), (-5750000000/95103890553), 2⟩],
   [⟨5, (241/840), (121/420), (-1/4), (-1841255387/10000000000), (9057513387/5000000000), (14750000000000000000000/190207781148047551945287), 2⟩],
   (224529060000000/652959900609673)⟩

theorem checked17 : input17.check 16 strip241Cell17 strip241Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (241/840), (121/420), (-1/4), (-1841255387/10000000000), (9057513387/5000000000), (14750000000000000000000/190207781148047551945287), 2⟩],
   [⟨5, (241/840), (121/420), 0, (160120891/2000000000), (9057513387/5000000000), (41000000000000000000000/190207781148047551945287), 3⟩],
   (14346949939216566021/40809993788104562500)⟩

theorem checked18 : input18.check 16 strip241Cell18 strip241Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip241Box2.domain 16)
  | 14 => some ⟨strip241Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip241Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip241Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip241Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip241Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip241Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip241
