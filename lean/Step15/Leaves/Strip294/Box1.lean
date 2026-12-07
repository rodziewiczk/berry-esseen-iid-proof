module

public import Step15.CountPlacement.Strip294

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip294

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/20), (59/168), (-1/2), (-4937954669/10000000000), (3697477997/2000000000), (-3359375000000000000000/8088233117674498777877), 3⟩],
   [⟨5, (7/20), (589/1680), 0, 0, (18480187383/10000000000), (-2265625000000000000000/16170163958055732330867), 2⟩, ⟨5, (589/1680), (59/168), 0, 0, (3697477997/2000000000), (-1171875000000000000000/8088233117674498777877), 2⟩],
   (-53837013713462560549786662733140189/127536259227070427500000000000000000)⟩

theorem checked1 : input1.check 15 strip294Cell1 strip294Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/20), (589/1680), 0, 0, (18480187383/10000000000), (-2265625000000000000000/16170163958055732330867), 2⟩, ⟨5, (589/1680), (59/168), 0, 0, (3697477997/2000000000), (-1171875000000000000000/8088233117674498777877), 2⟩],
   [⟨5, (7/20), (59/168), (1/8), (1203131081/10000000000), (3697477997/2000000000), (-625000000000000000000/8088233117674498777877), 2⟩],
   (-990097395468750000/4642319835865363561)⟩

theorem checked2 : input2.check 15 strip294Cell2 strip294Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (7/20), (59/168), (1/8), (1203131081/10000000000), (3697477997/2000000000), (-625000000000000000000/8088233117674498777877), 2⟩],
   [⟨5, (7/20), (59/168), (3/16), (183710789/1000000000), (3697477997/2000000000), (-351562500000000000000/8088233117674498777877), 2⟩],
   (-498812135625000000/4642319835865363561)⟩

theorem checked3 : input3.check 15 strip294Cell3 strip294Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(29/32),
   [(-1/4), (11121/8192)],
   [⟨5, (7/20), (59/168), (3/16), (183710789/1000000000), (3697477997/2000000000), (-351562500000000000000/8088233117674498777877), 2⟩],
   [⟨5, (7/20), (59/168), (1/4), (2472016889/10000000000), (3697477997/2000000000), (-78125000000000000000/8088233117674498777877), 2⟩],
   0⟩

theorem checked4 : input4.check 15 strip294Cell4 strip294Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(29/32),
   [0],
   [⟨5, (7/20), (59/168), (1/4), (2472016889/10000000000), (3697477997/2000000000), (-78125000000000000000/8088233117674498777877), 2⟩],
   [⟨5, (7/20), (59/168), (1/2), (2503241007/5000000000), (3697477997/2000000000), (507812500000000000000/4044116559685508682327), 2⟩],
   (4281028876811183/11924240017500000)⟩

theorem checked5 : input5.check 15 strip294Cell5 strip294Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip294Box1.domain 15)
  | 1 => some ⟨strip294Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip294Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip294Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip294Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip294Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip294Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip294
