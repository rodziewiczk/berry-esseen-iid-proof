module

public import Step16.CountPlacement.Strip322

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip322

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [(-1/4), (10247/8192)],
   [⟨5, (23/60), (323/840), 0, (217327827/5000000000), (3891860219/2000000000), (-5500000000/9287393703), 3⟩],
   [⟨5, (23/60), (323/840), (1/2), (5615481523/10000000000), (3891860219/2000000000), (-34250000000/102161330733), 3⟩],
   (-7912233173747328035039123858898671763/8042367472930675089062500000000000000)⟩

theorem checked0 : input0.check 16 strip322Cell0 strip322Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (23/60), (323/840), (-1/2), (-2538114993/5000000000), (3891860219/2000000000), (-34250000000/102161330733), 3⟩],
   [⟨6, (23/60), (1289/3360), 0, 0, (4862697243/2500000000), (-3625000000/51058321041), 2⟩, ⟨6, (1289/3360), (43/112), 0, 0, (3890726809/2000000000), (-2500000000/34043859577), 2⟩, ⟨6, (43/112), (1291/3360), 0, 0, (19456471419/10000000000), (-3875000000/51073237467), 2⟩, ⟨6, (1291/3360), (323/840), 0, 0, (3891860219/2000000000), (-8000000000/102161330733), 2⟩],
   (-7535729257200000000/36029806278729424399)⟩

theorem checked1 : input1.check 16 strip322Cell1 strip322Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (23/60), (1289/3360), 0, 0, (4862697243/2500000000), (-3625000000/51058321041), 2⟩, ⟨6, (1289/3360), (43/112), 0, 0, (3890726809/2000000000), (-2500000000/34043859577), 2⟩, ⟨6, (43/112), (1291/3360), 0, 0, (19456471419/10000000000), (-3875000000/51073237467), 2⟩, ⟨6, (1291/3360), (323/840), 0, 0, (3891860219/2000000000), (-8000000000/102161330733), 2⟩],
   [⟨6, (23/60), (323/840), (1/2), (2466406221/5000000000), (3891860219/2000000000), (36500000000000000000000/204322661508051080665377), 2⟩],
   (164566875000/258596776553)⟩

theorem checked2 : input2.check 16 strip322Cell2 strip322Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (23/60), (323/840), (-1/2), (-17780897/40000000), (3891860219/2000000000), (36500000000000000000000/204322661508051080665377), 2⟩],
   [⟨7, (23/60), (323/840), 0, (197290049/2000000000), (3891860219/2000000000), (89000000000000000000000/204322661508051080665377), 3⟩],
   (19187648275232541699/20687742124240000000)⟩

theorem checked3 : input3.check 16 strip322Cell3 strip322Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip322Box0.domain 16)
  | 0 => some ⟨strip322Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip322Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip322Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip322Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip322Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip322
