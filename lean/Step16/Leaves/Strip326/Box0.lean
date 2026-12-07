module

public import Step16.CountPlacement.Strip326

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip326

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨6, (163/420), (109/280), (-1/2), (-2533308211/5000000000), (19503531863/10000000000), (-150000000/401543303), 3⟩],
   [⟨6, (163/420), (87/224), 0, 0, (3899077599/2000000000), (-625000000/5686154831), 2⟩, ⟨6, (87/224), (653/1680), 0, 0, (2437263783/1250000000), (-2300000000/20473015773), 2⟩, ⟨6, (653/1680), (1307/3360), 0, 0, (9750412443/5000000000), (-11750000000/102379330641), 2⟩, ⟨6, (1307/3360), (109/280), 0, 0, (19503531863/10000000000), (-800000000/6826236151), 2⟩],
   (-593306445144599884076039812214283143/1811336573665764684500000000000000000)⟩

theorem checked0 : input0.check 16 strip326Cell0 strip326Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨6, (163/420), (87/224), 0, 0, (3899077599/2000000000), (-625000000/5686154831), 2⟩, ⟨6, (87/224), (653/1680), 0, 0, (2437263783/1250000000), (-2300000000/20473015773), 2⟩, ⟨6, (653/1680), (1307/3360), 0, 0, (9750412443/5000000000), (-11750000000/102379330641), 2⟩, ⟨6, (1307/3360), (109/280), 0, 0, (19503531863/10000000000), (-800000000/6826236151), 2⟩],
   [⟨6, (163/420), (109/280), (1/2), (2459699837/5000000000), (19503531863/10000000000), (9500000000000000000000/68262361524017065590381), 2⟩],
   (51105495000000/102070867411769)⟩

theorem checked1 : input1.check 16 strip326Cell1 strip326Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (163/420), (109/280), (-1/2), (-4570552139/10000000000), (19503531863/10000000000), (9500000000000000000000/68262361524017065590381), 2⟩],
   [⟨7, (163/420), (109/280), 0, (205314969/2500000000), (19503531863/10000000000), (1000000000000000000000/2528235612000632058903), 3⟩],
   (354152862418660182423/408283469647076000000)⟩

theorem checked2 : input2.check 16 strip326Cell2 strip326Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip326Box0.domain 16)
  | 0 => some ⟨strip326Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip326Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip326Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip326Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip326
