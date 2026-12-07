module

public import BerryEsseen.Certificates.CompactSlabChecker
public import BerryEsseen.Certificates.PrawitzQuadrature

/-! Compact Prawitz parameter ticks 600 through 1871, with denominator 60000. -/

@[expose] public section
namespace BerryEsseen

private theorem check600 : compactSlabCheck 600 618 32 205 2 7 = true := by
  prawitz_kernel_rfl

private theorem check618 : compactSlabCheck 618 636 32 204 2 7 = true := by
  prawitz_kernel_rfl

private theorem check636 : compactSlabCheck 636 655 32 203 2 7 = true := by
  prawitz_kernel_rfl

private theorem check655 : compactSlabCheck 655 674 32 203 2 7 = true := by
  prawitz_kernel_rfl

private theorem check674 : compactSlabCheck 674 694 32 202 2 7 = true := by
  prawitz_kernel_rfl

private theorem check694 : compactSlabCheck 694 714 32 201 2 7 = true := by
  prawitz_kernel_rfl

private theorem check714 : compactSlabCheck 714 735 32 200 2 7 = true := by
  prawitz_kernel_rfl

private theorem check735 : compactSlabCheck 735 757 32 199 2 7 = true := by
  prawitz_kernel_rfl

private theorem check757 : compactSlabCheck 757 779 32 198 2 7 = true := by
  prawitz_kernel_rfl

private theorem check779 : compactSlabCheck 779 802 32 197 2 7 = true := by
  prawitz_kernel_rfl

private theorem check802 : compactSlabCheck 802 826 32 196 2 7 = true := by
  prawitz_kernel_rfl

private theorem check826 : compactSlabCheck 826 850 32 196 2 7 = true := by
  prawitz_kernel_rfl

private theorem check850 : compactSlabCheck 850 875 32 195 2 7 = true := by
  prawitz_kernel_rfl

private theorem check875 : compactSlabCheck 875 901 32 194 2 7 = true := by
  prawitz_kernel_rfl

private theorem check901 : compactSlabCheck 901 928 32 193 3 9 = true := by
  prawitz_kernel_rfl

private theorem check928 : compactSlabCheck 928 955 32 192 3 9 = true := by
  prawitz_kernel_rfl

private theorem check955 : compactSlabCheck 955 983 32 191 3 9 = true := by
  prawitz_kernel_rfl

private theorem check983 : compactSlabCheck 983 1012 32 190 3 9 = true := by
  prawitz_kernel_rfl

private theorem check1012 : compactSlabCheck 1012 1042 32 190 3 9 = true := by
  prawitz_kernel_rfl

private theorem check1042 : compactSlabCheck 1042 1073 32 189 3 9 = true := by
  prawitz_kernel_rfl

private theorem check1073 : compactSlabCheck 1073 1105 32 188 3 9 = true := by
  prawitz_kernel_rfl

private theorem check1105 : compactSlabCheck 1105 1138 32 187 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1138 : compactSlabCheck 1138 1172 32 186 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1172 : compactSlabCheck 1172 1207 32 185 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1207 : compactSlabCheck 1207 1243 32 184 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1243 : compactSlabCheck 1243 1280 32 184 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1280 : compactSlabCheck 1280 1318 32 183 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1318 : compactSlabCheck 1318 1357 32 182 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1357 : compactSlabCheck 1357 1397 32 181 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1397 : compactSlabCheck 1397 1438 32 180 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1438 : compactSlabCheck 1438 1481 32 179 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1481 : compactSlabCheck 1481 1525 32 179 5 14 = true := by
  prawitz_kernel_rfl

private theorem check1525 : compactSlabCheck 1525 1570 32 178 8 21 = true := by
  prawitz_kernel_rfl

private theorem check1570 : compactSlabCheck 1570 1617 32 177 8 21 = true := by
  prawitz_kernel_rfl

private theorem check1617 : compactSlabCheck 1617 1665 32 176 8 21 = true := by
  prawitz_kernel_rfl

private theorem check1665 : compactSlabCheck 1665 1714 32 175 8 21 = true := by
  prawitz_kernel_rfl

private theorem check1714 : compactSlabCheck 1714 1765 32 175 20 49 = true := by
  prawitz_kernel_rfl

private theorem check1765 : compactSlabCheck 1765 1817 32 174 20 49 = true := by
  prawitz_kernel_rfl

private theorem check1817 : compactSlabCheck 1817 1871 32 173 20 49 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows00 : CompactCapOn 600 1871 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check600) (compactSlabCheck_sound check618)) (CompactCapOn.join (compactSlabCheck_sound check636) (compactSlabCheck_sound check655))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check674) (compactSlabCheck_sound check694)) (CompactCapOn.join (compactSlabCheck_sound check714) (CompactCapOn.join (compactSlabCheck_sound check735) (compactSlabCheck_sound check757))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check779) (compactSlabCheck_sound check802)) (CompactCapOn.join (compactSlabCheck_sound check826) (CompactCapOn.join (compactSlabCheck_sound check850) (compactSlabCheck_sound check875)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check901) (compactSlabCheck_sound check928)) (CompactCapOn.join (compactSlabCheck_sound check955) (CompactCapOn.join (compactSlabCheck_sound check983) (compactSlabCheck_sound check1012)))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check1042) (compactSlabCheck_sound check1073)) (CompactCapOn.join (compactSlabCheck_sound check1105) (CompactCapOn.join (compactSlabCheck_sound check1138) (compactSlabCheck_sound check1172)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check1207) (compactSlabCheck_sound check1243)) (CompactCapOn.join (compactSlabCheck_sound check1280) (CompactCapOn.join (compactSlabCheck_sound check1318) (compactSlabCheck_sound check1357))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check1397) (compactSlabCheck_sound check1438)) (CompactCapOn.join (compactSlabCheck_sound check1481) (CompactCapOn.join (compactSlabCheck_sound check1525) (compactSlabCheck_sound check1570)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check1617) (compactSlabCheck_sound check1665)) (CompactCapOn.join (compactSlabCheck_sound check1714) (CompactCapOn.join (compactSlabCheck_sound check1765) (compactSlabCheck_sound check1817)))))))

end BerryEsseen
