module

public import Step16.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip238

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input27 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (17/60), (4533943292242953/16000000000000000), (-3/8), (-714099701/2500000000), (4506351893/2500000000), (910567077570470000000/18025407572004506351893), 2⟩],
   [⟨5, (17/60), (4533943292242953/16000000000000000), (-5/16), (-2180901909/10000000000), (4506351893/2500000000), (1535567077570470000000/18025407572004506351893), 2⟩],
   (14013750000/41696319679)⟩

theorem checked27 : input27.check 16 strip238Cell27 strip238Box5.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/60), (239/840), (-5/16), (-2400942903/10000000000), (4511873351/2500000000), (28375000000000000000000/378997361484094749340371), 2⟩],
   [⟨5, (17/60), (239/840), (-1/4), (-863792363/5000000000), (4511873351/2500000000), (41500000000000000000000/378997361484094749340371), 2⟩],
   (19695000000/41696319679)⟩

theorem checked28 : input28.check 16 strip238Cell28 strip238Box5.domain := by decide +kernel

def input29 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/60), (239/840), (-1/4), (-863792363/5000000000), (4511873351/2500000000), (41500000000000000000000/378997361484094749340371), 2⟩],
   [⟨5, (17/60), (239/840), 0, (29063181/312500000), (4511873351/2500000000), (94000000000000000000000/378997361484094749340371), 3⟩],
   (6060000000/5956617097)⟩

theorem checked29 : input29.check 16 strip238Cell29 strip238Box5.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (17/60), (239/840), 0, (29063181/312500000), (4511873351/2500000000), (94000000000000000000000/378997361484094749340371), 3⟩],
   [⟨5, (17/60), (239/840), (1/2), (5923631039/10000000000), (4511873351/2500000000), (199000000000000000000000/378997361484094749340371), 4⟩],
   (79050120806150937/52120399598750000)⟩

theorem checked30 : input30.check 16 strip238Cell30 strip238Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip238Box5.domain 16)
  | 27 => some ⟨strip238Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip238Cell28, input28.certify checked28⟩
  | 29 => some ⟨strip238Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip238Cell30, input30.certify checked30⟩
  | _ => none

theorem covers5 : strip238Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step16.Leaves.Strip238
