module

public import Step16.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip237

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (79/280), (95/336), (1/8), (1579314789/10000000000), (9006603461/5000000000), (-2093750000/9456933633), 2⟩],
   [⟨4, (79/280), (95/336), (3/16), (441397427/2000000000), (9006603461/5000000000), (-1765625000/9456933633), 2⟩],
   (-372238951301452576833251293127666902599/581221351245542164639843750000000000000)⟩

theorem checked10 : input10.check 16 strip237Cell10 strip237Box3.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨4, (95/336), (17/60), (1/8), (789561911/5000000000), (18024674447/10000000000), (-437500000/1931215119), 2⟩],
   [⟨4, (95/336), (17/60), (3/16), (1103342621/5000000000), (18024674447/10000000000), (-2593750000/13518505833), 2⟩],
   (-295910776160308844663869293607210960143/449753865063199342597656250000000000000)⟩

theorem checked11 : input11.check 16 strip237Cell11 strip237Box3.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (79/280), (95/336), (-13/16), (-7660314271/10000000000), (9006603461/5000000000), (-1765625000/9456933633), 2⟩],
   [⟨5, (79/280), (95/336), (-3/4), (-6990578071/10000000000), (9006603461/5000000000), (-1437500000/9456933633), 2⟩],
   (-386897513798162500000/743963329594293970739)⟩

theorem checked12 : input12.check 16 strip237Cell12 strip237Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (95/336), (17/60), (-13/16), (-1533498997/2000000000), (18024674447/10000000000), (-2593750000/13518505833), 2⟩],
   [⟨5, (95/336), (17/60), (-3/4), (-174993103/250000000), (18024674447/10000000000), (-2125000000/13518505833), 2⟩],
   (-12372249334288500000/23027397891235806341)⟩

theorem checked13 : input13.check 16 strip237Cell13 strip237Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (79/280), (17/60), (-3/4), (-7100931847/10000000000), (18024674447/10000000000), (-2125000000/13518505833), 2⟩],
   [⟨5, (79/280), (17/60), (-1/2), (-2198749653/5000000000), (18024674447/10000000000), (-250000000/13518505833), 2⟩],
   (-750756542300000000/26618042594084106347)⟩

theorem checked14 : input14.check 16 strip237Cell14 strip237Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(47/64),
   [(7/4)],
   [⟨5, (79/280), (17/60), (-1/2), (-2198749653/5000000000), (18024674447/10000000000), (-250000000/13518505833), 2⟩],
   [⟨5, (79/280), (17/60), 0, (48787799/500000000), (18024674447/10000000000), (3500000000000000000000/13518505836003379626459), 3⟩],
   (8889079193351791/25698450424687500)⟩

theorem checked15 : input15.check 16 strip237Cell15 strip237Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip237Box3.domain 16)
  | 10 => some ⟨strip237Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip237Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip237Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip237Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip237Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip237Cell15, input15.certify checked15⟩
  | _ => none

theorem covers3 : strip237Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip237
