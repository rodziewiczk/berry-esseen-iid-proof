module

public import Step16.CountPlacement.Strip344

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip344

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (43/105), (23/56), (-1/2), (-613340281/1250000000), (983926951/500000000), (-9375000000/17218721639), 3⟩],
   [⟨6, (43/105), (459/1120), 0, 0, (19672023801/10000000000), (-15000000/52963141), 2⟩, ⟨6, (459/1120), (689/1680), 0, 0, (2459275373/1250000000), (-5900000000/20657913129), 2⟩, ⟨6, (689/1680), (197/480), 0, 0, (19676374723/10000000000), (-53125000/184466013), 2⟩, ⟨6, (197/480), (23/56), 0, 0, (983926951/500000000), (-5000000000/17218721639), 2⟩],
   (-176418986236887587010179173846110036317/204364961176695690715200000000000000000)⟩

theorem checked0 : input0.check 16 strip344Cell0 strip344Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨1,
   [],
   [⟨6, (43/105), (459/1120), 0, 0, (19672023801/10000000000), (-15000000/52963141), 2⟩, ⟨6, (459/1120), (689/1680), 0, 0, (2459275373/1250000000), (-5900000000/20657913129), 2⟩, ⟨6, (689/1680), (197/480), 0, 0, (19676374723/10000000000), (-53125000/184466013), 2⟩, ⟨6, (197/480), (23/56), 0, 0, (983926951/500000000), (-5000000000/17218721639), 2⟩],
   [⟨6, (43/105), (23/56), (1/2), (156097869/312500000), (983926951/500000000), (-625000000/17218721639), 2⟩],
   (-10458584444000000000/127728100735434806697)⟩

theorem checked1 : input1.check 16 strip344Cell1 strip344Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (43/105), (23/56), (-1/2), (-99168037/200000000), (983926951/500000000), (-625000000/17218721639), 2⟩],
   [⟨7, (43/105), (23/56), 0, (261869687/10000000000), (983926951/500000000), (6000000000000000000000/27549954628006887488657), 3⟩],
   (389565574893791084691/524397858898880000000)⟩

theorem checked2 : input2.check 16 strip344Cell2 strip344Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨7, (1639288300469631/4000000000000000), (23/56), 0, (15362859/500000000), (983926951/500000000), (6000000000000000000000/27549954628006887488657), 3⟩],
   [⟨7, (1639288300469631/4000000000000000), (23/56), (1/2), (327366759/625000000), (983926951/500000000), (13000000000000000000000/27549954628006887488657), 4⟩],
   (403825668824143657600000000000000000000/543775206315097436945238028437759331179)⟩

theorem checked3 : input3.check 16 strip344Cell3 strip344Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip344Box0.domain 16)
  | 0 => some ⟨strip344Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip344Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip344Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip344Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip344Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip344
