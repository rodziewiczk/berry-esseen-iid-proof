module

public import Eighteen.CountPlacement.Strip322

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip322

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (23/60), (323/840), 0, (76445109/10000000000), (10319852821/5000000000), (-21500000000000000000000/48159313157560725769803), 3⟩],
   [⟨6, (23/60), (323/840), (1/2), (1302774873/2500000000), (10319852821/5000000000), (-29500000000000000000000/144477939472682177309409), 2⟩],
   (-3105017591469731454999799223198346411/4836029783504978177500000000000000000)⟩

theorem checked0 : input0.check 18 strip322Cell0 strip322Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (23/60), (323/840), (-1/2), (-1277468507/2500000000), (10319852821/5000000000), (-29500000000000000000000/144477939472682177309409), 2⟩],
   [⟨7, (23/60), (43/112), 0, 0, (5158423707/2500000000), (610351562500000000/14105064825945171617), 2⟩, ⟨7, (43/112), (323/840), 0, 0, (10319852821/5000000000), (3125000000000000000/82089738353644724941), 2⟩],
   (44881875000/258596776553)⟩

theorem checked1 : input1.check 18 strip322Cell1 strip322Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (23/60), (43/112), 0, 0, (5158423707/2500000000), (610351562500000000/14105064825945171617), 2⟩, ⟨7, (43/112), (323/840), 0, 0, (10319852821/5000000000), (3125000000000000000/82089738353644724941), 2⟩],
   [⟨7, (23/60), (323/840), (1/2), (4964648947/10000000000), (10319852821/5000000000), (253125000000000000000/902987121890091974351), 3⟩],
   (737400418860080511/899467048880000000)⟩

theorem checked2 : input2.check 18 strip322Cell2 strip322Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip322Box0.domain 18)
  | 0 => some ⟨strip322Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip322Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip322Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip322Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip322
