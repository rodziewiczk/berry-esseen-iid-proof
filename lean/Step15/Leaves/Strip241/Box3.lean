module

public import Step15.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip241

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (241/840), (121/420), (-1/2), (-4607243753/10000000000), (17539799253/10000000000), (-57500000000000000000000/122778594757087411894157), 3⟩],
   [⟨4, (241/840), (121/420), 0, (98055911/5000000000), (17539799253/10000000000), (-22500000000000000000000/122778594757087411894157), 2⟩],
   (-105156789979359605366706275125647207/178533928788886603771093750000000000)⟩

theorem checked6 : input6.check 15 strip241Cell6 strip241Box3.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (241/840), (121/420), 0, (98055911/5000000000), (17539799253/10000000000), (-22500000000000000000000/122778594757087411894157), 2⟩],
   [⟨4, (241/840), (121/420), (1/4), (2713977561/10000000000), (17539799253/10000000000), (-5000000000000000000000/122778594757087411894157), 2⟩],
   (-23887049875312500000/228523428849774852827)⟩

theorem checked7 : input7.check 15 strip241Cell7 strip241Box3.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨4, (241/840), (121/420), (1/4), (2713977561/10000000000), (17539799253/10000000000), (-5000000000000000000000/122778594757087411894157), 2⟩],
   [⟨4, (241/840), (121/420), (1/2), (524647581/1000000000), (17539799253/10000000000), (195312500000000000000/1918415543503593697101), 2⟩],
   (7871720179274368263/20404996894052281250)⟩

theorem checked8 : input8.check 15 strip241Cell8 strip241Box3.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨5, (54012914447683/187500000000000), (121/420), (-1/2), (-243361159/625000000), (17539799253/10000000000), (195312500000000000000/1918415543503593697101), 2⟩],
   [⟨5, (54012914447683/187500000000000), (121/420), 0, (81402001/500000000), (17539799253/10000000000), (742187500000000000000/1918415543503593697101), 3⟩],
   (99607732265275351562500000000000000/259139416823884917178077601899677093)⟩

theorem checked9 : input9.check 15 strip241Cell9 strip241Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip241Box3.domain 15)
  | 6 => some ⟨strip241Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip241Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip241Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip241Cell9, input9.certify checked9⟩
  | _ => none

theorem covers3 : strip241Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip241
