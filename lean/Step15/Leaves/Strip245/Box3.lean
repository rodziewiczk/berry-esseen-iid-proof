module

public import Step15.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip245

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (41/140), 0, (169781373/10000000000), (3524983717/2000000000), (-2750000000000000000000/12337443008058796518009), 2⟩],
   [⟨4, (7/24), (41/140), (1/8), (709562383/5000000000), (3524983717/2000000000), (-625000000000000000000/4112481002686265506003), 2⟩],
   (-90703213863281330753960059470193671/188791551913499225000000000000000000)⟩

theorem checked9 : input9.check 15 strip245Cell9 strip245Box3.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (7/24), (491/1680), (1/8), (379054017/2500000000), (3522881353/2000000000), (-1812500000000000000000/12330084734745304531123), 2⟩],
   [⟨4, (7/24), (491/1680), (3/16), (1073570273/5000000000), (3522881353/2000000000), (-1375000000000000000000/12330084734745304531123), 2⟩],
   (-9707579997890625000/26596931307201409693)⟩

theorem checked10 : input10.check 15 strip245Cell10 strip245Box3.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨4, (491/1680), (41/140), (1/8), (756601379/5000000000), (3524983717/2000000000), (-625000000000000000000/4112481002686265506003), 2⟩],
   [⟨4, (491/1680), (41/140), (3/16), (83751/390625), (3524983717/2000000000), (-1437500000000000000000/12337443008058796518009), 2⟩],
   (-98917469088281250000/259332515801291609543)⟩

theorem checked11 : input11.check 15 strip245Cell11 strip245Box3.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨5, (7/24), (41/140), (-13/16), (-3868915639/5000000000), (3524983717/2000000000), (-1437500000000000000000/12337443008058796518009), 2⟩],
   [⟨5, (7/24), (41/140), (-3/4), (-7039349147/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   (-90249656074218750/370031441750458481)⟩

theorem checked12 : input12.check 15 strip245Cell12 strip245Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨4, (7/24), (41/140), (1/4), (2682001361/10000000000), (3524983717/2000000000), (-1000000000000000000000/12337443008058796518009), 2⟩],
   [⟨4, (7/24), (41/140), (1/2), (5223222277/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   (71811000000/270445154483)⟩

theorem checked13 : input13.check 15 strip245Cell13 strip245Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨5, (7/24), (41/140), (-1/2), (-4234105279/10000000000), (3524983717/2000000000), (78125000000000000000/1285150313622194830671), 2⟩],
   [⟨5, (7/24), (41/140), 0, (249039689/2000000000), (3524983717/2000000000), (1328125000000000000000/3855450940866584492013), 3⟩],
   (935574184097124597/2414688879312500000)⟩

theorem checked14 : input14.check 15 strip245Cell14 strip245Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip245Box3.domain 15)
  | 9 => some ⟨strip245Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip245Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip245Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip245Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip245Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip245Cell14, input14.certify checked14⟩
  | _ => none

theorem covers3 : strip245Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip245
